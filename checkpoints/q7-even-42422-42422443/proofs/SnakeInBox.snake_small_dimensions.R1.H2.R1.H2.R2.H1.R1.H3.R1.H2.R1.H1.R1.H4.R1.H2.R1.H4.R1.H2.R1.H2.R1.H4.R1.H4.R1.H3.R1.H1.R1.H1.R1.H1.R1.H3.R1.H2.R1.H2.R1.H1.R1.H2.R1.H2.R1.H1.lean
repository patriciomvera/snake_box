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
private def s40457 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506491) (lf 130852219371546) (lf 57349)) (node (lf 99517413499013) (lf 1144040762276560998) (lf 99517413499013) (lf 99517413499013)) (node (lf 1925339) (lf 1008916278968844328) (lf 1925339) (lf 1925339)) (node (lf 15906726061) (lf 15973376110) (lf 15906726061) (lf 15906726061))) (node (node (lf 110511187370119) (lf 3309935) (lf 1044956070567280732) (lf 110511187370119)) (node (lf 131403384938639) (lf 15302230116) (lf 131403384938639) (lf 131403384938639)) (node (lf 8120967253) (lf 1026930677881012270) (lf 8120967253) (lf 8120967253)) (node (lf 8121131109) (lf 8781343808202534502408) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429642899) (lf 109964250251288) (lf 127558113624156) (lf 14429642899)) (node (lf 12416524441) (lf 138555109113976) (lf 12416524441) (lf 12416524441)) (node (lf 69825364418591) (lf 9298167936022699835476) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224653533) (lf 8117261023746805940236) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 52228882915351) (lf 1008913530592428078) (lf 52228882915351) (lf 52228882915351)) (node (lf 12953575599) (lf 8264979100320919928860) (lf 12953575599) (lf 12953575599)) (node (lf 134706081079461) (lf 1062947927880466446) (lf 134706081079461) (lf 134706081079461)) (node (lf 3383707) (lf 936836692953399310) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1138823) (lf 3293511) (lf 8560280126788628873242) (lf 1138823)) (node (lf 11342766215) (lf 123155503644696) (lf 11342766215) (lf 11342766215)) (node (lf 7449731143) (lf 9371972902526925963304) (lf 7449731143) (lf 7449731143)) (node (lf 13503516619794991923246) (lf 1153030364848906310) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 17985404941) (lf 3375485) (lf 129753378816036) (lf 17985404941)) (node (lf 1482931) (lf 116560312827956) (lf 1482931) (lf 1482931)) (node (lf 16846135515) (lf 7896161325630509187124) (lf 16846135515) (lf 16846135515)) (node (lf 16443547829) (lf 7305757404690416893960) (lf 16443547829) (lf 16443547829))) (node (node (lf 50031738724379) (lf 1035913683047833628) (lf 8560226107782356140102) (lf 50031738724379)) (node (lf 35738222026805) (lf 1026915283241828376) (lf 35738222026805) (lf 35738222026805)) (node (lf 1144037465621446814) (lf 806229004821676040) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 115457138711704186634616894) (lf 7305757406889440149516) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 122606218076303) (lf 878307492936286266) (lf 122606218076303) (lf 122606218076303)) (node (lf 141300197744801) (lf 8486529180390187106332) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407277777063) (lf 1466528) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260687) (lf 114358739402766) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483134469) (lf 3178845) (lf 1062939682751217700) (lf 2483134469)) (node (lf 92919941079177) (lf 126454307012636) (lf 92919941079177) (lf 92919941079177)) (node (lf 6107619411) (lf 1135009372222488634) (lf 6107619411) (lf 6107619411)) (node (lf 16040960209) (lf 1153057309192093790) (lf 16040960209) (lf 16040960209))) (node (node (lf 9961593105864873598982) (lf 10604339230) (lf 108864268189756) (lf 9961593105864873598982)) (node (lf 93696104730989123072213014) (lf 123158187999296) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839366271999406669852) (lf 8486466149786613104704) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1153058410315284664) (lf 8781541966586139164680) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8043618172539944263818) (lf 963877533915988008) (lf 9445804931310846591046) (lf 8043618172539944263818)) (node (lf 139101174472891) (lf 8412670144302153367576) (lf 139101174472891) (lf 139101174472891)) (node (lf 141302345490641) (lf 1153019920025387016) (lf 141302345490641) (lf 141302345490641)) (node (lf 70927023808577) (lf 8781541968785162420236) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 123705863938201) (lf 1144021520621748288) (lf 123705863938201) (lf 123705863938201)) (node (lf 1859779) (lf 954857690277511208) (lf 1859779) (lf 1859779)) (node (lf 15638257893) (lf 936838890433151012) (lf 15638257893) (lf 15638257893)) (node (lf 3522847) (lf 8560226076996030562318) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134560903) (lf 3408231) (lf 15973220462) (lf 10134560903)) (node (lf 103915460010125) (lf 116559507521576) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376054855) (lf 1117015864433901664) (lf 6376054855) (lf 6376054855)) (node (lf 2007267) (lf 8559919828922833928200) (lf 2007267) (lf 2007267))) (node (node (lf 5704491033) (lf 14228676692) (lf 8781650081564498575420) (lf 5704491033)) (node (lf 1515577) (lf 138552693194836) (lf 1515577) (lf 1515577)) (node (lf 139103053652125) (lf 1117010368754810966) (lf 139103053652125) (lf 139103053652125)) (node (lf 16846250171) (lf 9445804897225986129928) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914654638235) (lf 117659287601219) (lf 9445804943405474496604) (lf 103914654638235)) (node (lf 7084401006900703232156) (lf 8412471988117571960860) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15504007331) (lf 1062947927746248716) (lf 15504007331) (lf 15504007331)) (node (lf 141304358772929) (lf 8781713105571002810380) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1351717) (lf 1026938375871692886) (lf 1351717) (lf 1351717)) (node (lf 1044949476249747592) (lf 9150395800859894513704) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1925227) (lf 16577511494) (lf 1925227) (lf 1925227)) (node (lf 3178801) (lf 1153009475872882714) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 155655) (lf 3277117) (lf 8191246166121964421146) (lf 155655)) (node (lf 8412526040113757855906) (lf 1144050657881211000) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14832771277) (lf 7896161319033439420456) (lf 14832771277) (lf 14832771277)) (node (lf 15906676909) (lf 936857586157355078) (lf 15906676909) (lf 15906676909))) (node (node (lf 110512261243017) (lf 3391859) (lf 1071978767843180638) (lf 110512261243017)) (node (lf 130853629116558) (lf 17047060606) (lf 130853629116558) (lf 130853629116558)) (node (lf 1549304248956272724) (lf 9298167915131978907694) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8389566549) (lf 10738532360) (lf 8389566549) (lf 8389566549))) (node (node (lf 1253401) (lf 1026927927625547800) (lf 127558247841886) (lf 1253401)) (node (lf 1531963) (lf 7822122132363240767512) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424395685918) (lf 9150621006130030886998) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 139104664395965) (lf 10738565132) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10551960982613777367054) (lf 1135014320159031342) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12819325087) (lf 8265006121918684200988) (lf 12819325087) (lf 12819325087)) (node (lf 1099005867797004452) (lf 846775146571595802) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3260681) (lf 1071944681774759950) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1204363) (lf 3244363) (lf 8707863086577828479002) (lf 1204363)) (node (lf 11745419399) (lf 86871887822876) (lf 11745419399) (lf 11745419399)) (node (lf 7449731087) (lf 9372080988917983051816) (lf 7449731087) (lf 7449731087)) (node (lf 16040943847) (lf 1062963869255565392) (lf 16040943847) (lf 16040943847))) (node (node (lf 112711552966797) (lf 3539325) (lf 8117459195324550135844) (lf 112711552966797)) (node (lf 1482805) (lf 105565599039546) (lf 1482805) (lf 1482805)) (node (lf 14967070875) (lf 8265006138411358617658) (lf 14967070875) (lf 14967070875)) (node (lf 1040503) (lf 114358336749576) (lf 1040503) (lf 1040503))) (node (node (lf 10404369013426366930962) (lf 1144000075715338268) (lf 8560280150977884684358) (lf 10404369013426366930962)) (node (lf 68723570860085) (lf 7084360455804573614104) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690051153) (lf 846775145363636232) (lf 53332690051153) (lf 53332690051153)) (node (lf 140204578824415) (lf 114358605185036) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 7010483411371519295630) (lf 109964250579008) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 141300197695649) (lf 6862945487022662680606) (lf 141300197695649) (lf 141300197695649)) (node (lf 9076870068535266394310) (lf 114359947681872) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195157) (lf 129751902421006) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074117765) (lf 3342685) (lf 891816091050360892) (lf 11074117765)) (node (lf 128105521160357) (lf 116558836432926) (lf 128105521160357) (lf 128105521160357)) (node (lf 14698602707) (lf 1135012670757371968) (lf 14698602707) (lf 14698602707)) (node (lf 17248919785) (lf 1071986465699643500) (lf 17248919785) (lf 17248919785))) (node (node (lf 95668115988618) (lf 1597612) (lf 127555966140476) (lf 95668115988618)) (node (lf 1515671) (lf 14228717652) (lf 1515671) (lf 1515671)) (node (lf 123709890978005) (lf 9371954901322555981888) (lf 123709890978005) (lf 123709890978005)) (node (lf 8523849851) (lf 8560226073697495678984) (lf 8523849851) (lf 8523849851))) (node (node (lf 1946378253) (lf 1116985074618228776) (lf 8781641085360360095824) (lf 1946378253)) (node (lf 139100906021037) (lf 8265105198911463276568) (lf 139100906021037) (lf 139100906021037)) (node (lf 123709890896033) (lf 98417029251084) (lf 123709890896033) (lf 123709890896033)) (node (lf 70926889394241) (lf 8560226075896518934540) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1008894837821505688) (lf 125357748936804) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12027736546106338197510) (lf 6641611585233067819048) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136904835915977) (lf 1153019921904435236) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260709) (lf 8560280120191559106574) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208351879) (lf 3309929) (lf 999907979665588294) (lf 11208351879)) (node (lf 103365704188044) (lf 126455112319016) (lf 103365704188044) (lf 103365704188044)) (node (lf 122609976533143) (lf 1144050656337707128) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023651) (lf 78074452492296) (lf 2023651) (lf 2023651))) (node (node (lf 10182981046451145162756) (lf 15033983072) (lf 122059079008326) (lf 10182981046451145162756)) (node (lf 4362543145) (lf 126458199326806) (lf 4362543145) (lf 4362543145)) (node (lf 9298167940976811278492) (lf 1035953272043389028) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70926889607277) (lf 7305550241306580729868) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 121508719730843) (lf 126456924831846) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298010295745849426076) (lf 810742501396086812) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 59930430972003) (lf 135800424611854) (lf 59930430972003) (lf 59930430972003)) (node (lf 17249050817) (lf 6936669404126758780942) (lf 17249050817) (lf 17249050817))) (node (node (lf 10773348921001831055364) (lf 1035951072684589152) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 745551) (lf 900822191330246696) (lf 745551) (lf 745551)) (node (lf 16040960235) (lf 16577593424) (lf 16040960235) (lf 16040960235)) (node (lf 3309873) (lf 103364428267546) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548883) (lf 3408193) (lf 9445624763136495632410) (lf 548883)) (node (lf 8412526040113757855876) (lf 92369177608216) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14832738445) (lf 8265105207707556298792) (lf 14832738445) (lf 14832738445)) (node (lf 139104127393965) (lf 1112516664597741638) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 900812294652502150) (lf 3375481) (lf 1153051257717391468) (lf 900812294652502150)) (node (lf 167130062766120) (lf 123156980039726) (lf 167130062766120) (lf 167130062766120)) (node (lf 6376104027) (lf 8264979113515059462196) (lf 6376104027) (lf 6376104027)) (node (lf 16980582645) (lf 1062937482117349384) (lf 16980582645) (lf 16980582645))) (node (node (lf 101715631349897) (lf 94568470110236) (lf 129757942218856) (lf 101715631349897)) (node (lf 138001528627387) (lf 7895963151853741735960) (lf 138001528627387) (lf 138001528627387)) (node (lf 140202833862815) (lf 9150621011627589025888) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445872513900345000124) (lf 999887087602483212) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 122606352326811) (lf 109964250480692) (lf 122606352326811) (lf 122606352326811)) (node (lf 17114325151) (lf 963880281889751068) (lf 17114325151) (lf 17114325151)) (node (lf 61029942616135) (lf 990890334647713818) (lf 61029942616135) (lf 61029942616135)) (node (lf 3195149) (lf 7674584203072756809742) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597587) (lf 3178833) (lf 8781713113267584204826) (lf 1597587)) (node (lf 1384489) (lf 98966515908636) (lf 1384489) (lf 1384489)) (node (lf 22549241934) (lf 1035923583350390830) (lf 22549241934) (lf 22549241934)) (node (lf 16040911023) (lf 1044956071842349148) (lf 16040911023) (lf 16040911023))) (node (node (lf 918828892453707914) (lf 3539327) (lf 8117504231320823922724) (lf 918828892453707914)) (node (lf 134702591025317) (lf 125356808634426) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810525) (lf 9150539925943575281722) (lf 1810525) (lf 1810525)) (node (lf 2023655) (lf 129751499767816) (lf 2023655) (lf 2023655))) (node (node (lf 120407194837147) (lf 878297596123529256) (lf 8560289158177139441734) (lf 120407194837147)) (node (lf 68723839311901) (lf 7822284261949826400280) (lf 68723839311901) (lf 68723839311901)) (node (lf 70925010329681) (lf 891811141637423112) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445881521099733975230) (lf 129751768203276) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8191210140077751713934) (lf 1008913531800387648) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1153027620231119008) (lf 954873082769211422) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9076870067985174806694) (lf 130853897502830) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162395) (lf 8117459183229922230286) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1543577607) (lf 3293535) (lf 1062952876890751036) (lf 1543577607)) (node (lf 1044936279962468516) (lf 138549069316126) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1744981) (lf 123158725492832) (lf 1744981) (lf 1744981)) (node (lf 140753462198504) (lf 5682227753418909384712) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 221203) (lf 12080734260) (lf 7674737350748855124028) (lf 221203)) (node (lf 1466519) (lf 15436677222) (lf 1466519) (lf 1466519)) (node (lf 121510733455517) (lf 963886881912307796) (lf 121510733455517) (lf 121510733455517)) (node (lf 8523833403) (lf 8191345235418162102280) (lf 8523833403) (lf 8523833403))) (node (node (lf 51129237069837) (lf 1144021519011135528) (lf 8781650092559614853200) (lf 51129237069837)) (node (lf 139101174472885) (lf 6420178592157042720796) (lf 139101174472885) (lf 139101174472885)) (node (lf 1013431976714698912) (lf 12013633548) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 141304359002361) (lf 8191345237617185357836) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1008911880453062808) (lf 139651400097918) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1035937878814244998) (lf 8412499016312405999656) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638241449) (lf 1112497972228702268) (lf 15638241449) (lf 15638241449)) (node (lf 3457321) (lf 9445804900524521013262) (lf 3457321) (lf 3457321)))) (node (node (node (lf 7305658333200028598407) (lf 3260781) (lf 1153030366996463686) (lf 7305658333200028598407)) (node (lf 1062952877763625100) (lf 11678351406) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1108007568553853078) (lf 9150395804158429397038) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056403) (lf 720660611901636616) (lf 2056403) (lf 2056403))) (node (node (lf 1237015) (lf 16644595832) (lf 140750776959046) (lf 1237015)) (node (lf 8120639529) (lf 125359358771296) (lf 8120639529) (lf 8120639529)) (node (lf 53332690034775) (lf 8265105231896812109908) (lf 53332690034775) (lf 53332690034775)) (node (lf 70926889361469) (lf 8559928838321111941132) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 121508719730829) (lf 139649520590974) (lf 121508719730829) (lf 121508719730829)) (node (lf 4362592287) (lf 1135001674567352348) (lf 4362592287) (lf 4362592287)) (node (lf 64328745918501) (lf 12013649934) (lf 64328745918501) (lf 64328745918501)) (node (lf 9482770506747171569856) (lf 8117261024846317568014) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 99517145063587) (lf 1135030264486920288) (lf 99517145063587) (lf 99517145063587)) (node (lf 876635) (lf 9297996775047603634216) (lf 876635) (lf 876635)) (node (lf 16846282987) (lf 16577691740) (lf 16846282987) (lf 16846282987)) (node (lf 3424565) (lf 8560136011600552755226) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 8707800036183045177370) (lf 1138821)) (node (lf 6912548903) (lf 105563317338136) (lf 6912548903) (lf 6912548903)) (node (lf 6376005711) (lf 9150593959243499175976) (lf 6376005711) (lf 6376005711)) (node (lf 69826438291535) (lf 1071965574978715718) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1269899) (lf 3473785) (lf 114360215797796) (lf 1269899)) (node (lf 20401618984) (lf 139649654702126) (lf 20401618984) (lf 20401618984)) (node (lf 6376087579) (lf 8265006135112823734324) (lf 6376087579) (lf 6376087579)) (node (lf 16980549861) (lf 90169080578056) (lf 16980549861) (lf 16980549861))) (node (node (lf 828750302635278472) (lf 878307490923020316) (lf 140753327095916) (lf 828750302635278472)) (node (lf 9224227824150620029082) (lf 810742501127651352) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202699579551) (lf 9298276032309361573990) (lf 140202699579551) (lf 140202699579551)) (node (lf 2089087) (lf 7305649320498383061004) (lf 2089087) (lf 2089087))) (node (node (lf 122606352326799) (lf 1116999922052169780) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362575929) (lf 8412724189696705167388) (lf 4362575929) (lf 4362575929)) (node (lf 108203214782563847118569510) (lf 1062947928685772826) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3326221) (lf 8117414147233648443406) (lf 3326221) (lf 3326221)))) (node (node (node (lf 872488965) (lf 3293521) (lf 891802896910827556) (lf 872488965)) (node (lf 7046766629) (lf 116558702215196) (lf 7046766629) (lf 7046766629)) (node (lf 14027432137) (lf 864793394579767354) (lf 14027432137) (lf 14027432137)) (node (lf 140203773452463) (lf 1153042462899437660) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1215997190170861574) (lf 13087473688) (lf 8191345250811324891172) (lf 1215997190170861574)) (node (lf 1098981675520925874) (lf 139650460008506) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 53332555767837) (lf 1008916280579457088) (lf 53332555767837) (lf 53332555767837)) (node (lf 8121032761) (lf 8117459179931387346952) (lf 8121032761) (lf 8121032761))) (node (node (lf 120407194820755) (lf 864783491928686632) (lf 8707908146763358076998) (lf 120407194820755)) (node (lf 11658900736126696718364) (lf 1008916277895102488) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 8657838161) (lf 1044933528968298504) (lf 8657838161) (lf 8657838161)) (node (lf 70927023841401) (lf 8117459182130410602508) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 106113677910169) (lf 1116999922857476160) (lf 106113677910169) (lf 106113677910169)) (node (lf 680003) (lf 810742502201393192) (lf 680003) (lf 680003)) (node (lf 66527500754985) (lf 16577232932) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293467) (lf 8781541969884674048014) (lf 3293467) (lf 3293467)))) (node (node (node (lf 2617368583) (lf 3391845) (lf 14765260892) (lf 2617368583)) (node (lf 163831125229602) (lf 98967321215016) (lf 163831125229602) (lf 163831125229602)) (node (lf 16376307922) (lf 1117009267364134996) (lf 16376307922) (lf 16376307922)) (node (lf 140753327947984) (lf 7305541231908302716936) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 14161240211) (lf 13087801408) (lf 8707755018878469062716) (lf 14161240211)) (node (lf 1368215) (lf 117661971955796) (lf 1368215) (lf 1368215)) (node (lf 123709890928797) (lf 1135023667752697940) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980598971) (lf 8560289124092278980616) (lf 16980598971) (lf 16980598971))) (node (node (lf 6241624093) (lf 102266125246522) (lf 9445795929609149972560) (lf 6241624093)) (node (lf 103915996946589) (lf 6862945485923151052828) (lf 103915996946589) (lf 103915996946589)) (node (lf 1153045214430625952) (lf 1112503466565697548) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 17249067257) (lf 8560289126291302236172) (lf 17249067257) (lf 17249067257))) (node (node (lf 811043) (lf 1117009268907638868) (lf 811043) (lf 811043)) (node (lf 128106595147913) (lf 9371729708147047514152) (lf 128106595147913) (lf 128106595147913)) (node (lf 16712016041) (lf 1071960077420576828) (lf 16712016041) (lf 16712016041)) (node (lf 3244331) (lf 990879889287249946) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1188972292462395396) (lf 3211631) (lf 1062963872007028816) (lf 1188972292462395396)) (node (lf 909359) (lf 1638572) (lf 909359) (lf 909359)) (node (lf 5839167513) (lf 9297996778346138517550) (lf 5839167513) (lf 5839167513)) (node (lf 1728691) (lf 7674539163777948139528) (lf 1728691) (lf 1728691))) (node (node (lf 10671562903) (lf 17047249022) (lf 129756331606096) (lf 10671562903)) (node (lf 16711622837) (lf 139653010145376) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701903) (lf 9298122900026426048596) (lf 69825498701903) (lf 69825498701903)) (node (lf 114852675792889672658288700) (lf 6936669403027247153164) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414157133615939724) (lf 878304193596047406) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8523341883) (lf 7084360458003596869660) (lf 8523341883) (lf 8523341883)) (node (lf 128108474425509) (lf 1112497969141694478) (lf 128108474425509) (lf 128108474425509)) (node (lf 3260675) (lf 9445426598155821203470) (lf 3260675) (lf 3260675))) (node (node (lf 95119098552453) (lf 1135032463510175844) (lf 95119098552453) (lf 95119098552453)) (node (lf 1925325) (lf 9150449844055423057960) (lf 1925325) (lf 1925325)) (node (lf 200119438647402) (lf 15570722920) (lf 200119438647402) (lf 200119438647402)) (node (lf 3424567) (lf 120956614574106) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155653) (lf 3522875) (lf 140747824168986) (lf 155653)) (node (lf 125906229502117) (lf 1135043454868357240) (lf 125906229502117) (lf 125906229502117)) (node (lf 1794187) (lf 1026930677478359080) (lf 1794187) (lf 1794187)) (node (lf 139104127639725) (lf 16577839214) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 92919001325701) (lf 3342703) (lf 1062970469076795484) (lf 92919001325701)) (node (lf 131404458745999) (lf 15436447846) (lf 131404458745999) (lf 131404458745999)) (node (lf 6510256153) (lf 1035937877135769646) (lf 6510256153) (lf 6510256153)) (node (lf 8121131093) (lf 9445426594857286320136) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671546503) (lf 954870333587488792) (lf 129757136912476) (lf 10671546503)) (node (lf 16711622825) (lf 139654620758136) (lf 16711622825) (lf 16711622825)) (node (lf 105785658228184424664186958) (lf 8486511197877514797142) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224522429) (lf 8191048000041778364428) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 34636696870927) (lf 1116988374428614702) (lf 34636696870927) (lf 34636696870927)) (node (lf 12953575583) (lf 9150422815860589019164) (lf 12953575583) (lf 12953575583)) (node (lf 1099008067021611234) (lf 1071955127135223822) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3178761) (lf 990879888481943566) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204359) (lf 3342663) (lf 8707854079378573721626) (lf 1204359)) (node (lf 15503532199) (lf 136349643374616) (lf 15503532199) (lf 15503532199)) (node (lf 5302181903) (lf 9371981909726180720680) (lf 5302181903) (lf 5302181903)) (node (lf 13503584176538449985582) (lf 1044949474772582480) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 147336437276676) (lf 3391869) (lf 130852890460196) (lf 147336437276676)) (node (lf 1532083) (lf 117659824472116) (lf 1532083) (lf 1532083)) (node (lf 14832853147) (lf 9298167918430513791028) (lf 14832853147) (lf 14832853147)) (node (lf 16443416757) (lf 8117414143935113560072) (lf 16443416757) (lf 16443416757))) (node (node (lf 10404224882845128286226) (lf 1116978478823964700) (lf 8707800060372300988486) (lf 10404224882845128286226)) (node (lf 35738222026781) (lf 1116987275789402136) (lf 35738222026781) (lf 35738222026781)) (node (lf 1144036915530088606) (lf 1112473779482869768) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 115457138711701987074490430) (lf 8117414146134136815628) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 122608365592731) (lf 954870335869190202) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557171361) (lf 9150611967044938924060) (lf 106115557171361) (lf 106115557171361)) (node (lf 128108608413863) (lf 2023584) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293455) (lf 120955809267726) (lf 3293455) (lf 3293455)))) (node (node (node (lf 303109) (lf 3195229) (lf 1071946882005975076) (lf 303109)) (node (lf 128104447402149) (lf 136349911810076) (lf 128104447402149) (lf 128104447402149)) (node (lf 14430150867) (lf 109964049088576) (lf 14430150867) (lf 14430150867)) (node (lf 17248936169) (lf 1062977067421630568) (lf 17248936169) (lf 17248936169))) (node (node (lf 96217938911367) (lf 11275427880) (lf 114361826410556) (lf 96217938911367)) (node (lf 1515699) (lf 136352327729216) (lf 1515699) (lf 1515699)) (node (lf 12839492374438441861148) (lf 9298122889031309770816) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1121531563521933496) (lf 9445624753240890982408) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8043618171440365453450) (lf 1008913530189774888) (lf 8191345275000580702288) (lf 8043618171440365453450)) (node (lf 103916399665309) (lf 9150539907251877609496) (lf 103916399665309) (lf 103916399665309)) (node (lf 123710025113761) (lf 806222408020246540) (lf 123710025113761) (lf 123710025113761)) (node (lf 70927023611969) (lf 9445624755439914237964) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 123708011454621) (lf 116561655914580) (lf 123708011454621) (lf 123708011454621)) (node (lf 1630279) (lf 1008900885806055464) (lf 1630279) (lf 1630279)) (node (lf 16712016103) (lf 990890335318802468) (lf 16712016103) (lf 16712016103)) (node (lf 3178789) (lf 8707800029585975410702) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208302727) (lf 3424615) (lf 17181180032) (lf 11208302727)) (node (lf 130304812884133) (lf 117659019165736) (lf 130304812884133) (lf 130304812884133)) (node (lf 47834326425623) (lf 1135030262943416416) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007251) (lf 8781280757807751200776) (lf 2007251) (lf 2007251))) (node (node (lf 5704687641) (lf 14362894422) (lf 8781695117560772362300) (lf 5704687641)) (node (lf 4362543157) (lf 139652204838996) (lf 4362543157) (lf 4362543157)) (node (lf 9298167940976811344076) (lf 1144031966519083094) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16846119099) (lf 5682236762817187397644) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506840682651) (lf 123156846174304) (lf 9445777922907221852254) (lf 121506840682651)) (node (lf 9298023808194401697964) (lf 8486258964412544385052) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15772442787) (lf 1071955127001006092) (lf 15772442787) (lf 15772442787)) (node (lf 17249050873) (lf 9445804899425009385484) (lf 17249050873) (lf 17249050873))) (node (node (lf 55528894308389) (lf 1117010368419266646) (lf 55528894308389) (lf 55528894308389)) (node (lf 127556839325832) (lf 9297969753449839362088) (lf 127556839325832) (lf 127556839325832)) (node (lf 7449976939) (lf 13959299123) (lf 7449976939) (lf 7449976939)) (node (lf 3211569) (lf 90170288537626) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 286727) (lf 3309885) (lf 8560181047596826542106) (lf 286727)) (node (lf 8412490009117514285188) (lf 1144052853146370172) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15906513101) (lf 8265096200508301541416) (lf 15906513101) (lf 15906513101)) (node (lf 16980484301) (lf 990900781685899334) (lf 16980484301) (lf 16980484301))) (node (node (lf 756688309476966532) (lf 3424627) (lf 1153043561135997022) (lf 756688309476966532)) (node (lf 130854635823246) (lf 102266258800686) (lf 130854635823246) (lf 130854635823246)) (node (lf 1549291054145634328) (lf 9150620984139798331438) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8389566517) (lf 891800696276959240) (lf 8389566517) (lf 8389566517))) (node (node (lf 204823) (lf 1116999920173121560) (lf 129757271130206) (lf 204823)) (node (lf 4094124059) (lf 774711505085333528) (lf 4094124059) (lf 4094124059)) (node (lf 140202833862875) (lf 9298194958719975735382) (lf 140202833862875) (lf 140202833862875)) (node (lf 139104127525053) (lf 891800696545394700) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88521357615255) (lf 1144021519413788718) (lf 88521357615255) (lf 88521357615255)) (node (lf 17114325179) (lf 9150449837458353291292) (lf 17114325179) (lf 17114325179)) (node (lf 1099008066820260004) (lf 12013748250) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3293449) (lf 1153009475067576334) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335435) (lf 3260747) (lf 8781650062872800903194) (lf 1335435)) (node (lf 15503581351) (lf 92369446043676) (lf 15503581351) (lf 15503581351)) (node (lf 1712209) (lf 837765199745728558) (lf 1712209) (lf 1712209)) (node (lf 17114718443) (lf 1112518864292118608) (lf 17114718443) (lf 17114718443))) (node (node (lf 774704907278172292) (lf 3359103) (lf 8707755005684329529380) (lf 774704907278172292)) (node (lf 4094074917) (lf 13423296570) (lf 4094074917) (lf 4094074917)) (node (lf 14698569883) (lf 9150449853951027707962) (lf 14698569883) (lf 14698569883)) (node (lf 974951) (lf 120955406614536) (lf 974951) (lf 974951))) (node (node (lf 10404369013426501148690) (lf 878300893987373086) (lf 8707854103567829532742) (lf 10404369013426501148690)) (node (lf 68723570860061) (lf 7084387477402337886232) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010329693) (lf 9127223304) (lf 70925010329693) (lf 70925010329693)) (node (lf 140203773386943) (lf 120955675049996) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8191075032088930599054) (lf 954870336271843392) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 869299194305118368) (lf 7822176178857304195102) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 9076870068535266394278) (lf 127555362619496) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227925) (lf 130851414065166) (lf 3227925) (lf 3227925)))) (node (node (node (lf 90169349832837) (lf 3162463) (lf 990895282852692028) (lf 90169349832837)) (node (lf 128104447385737) (lf 117658348077086) (lf 128104447385737) (lf 128104447385737)) (node (lf 14430134419) (lf 1144019870012129344) (lf 14430134419) (lf 14430134419)) (node (lf 15906709713) (lf 1112519965682810988) (lf 15906709713) (lf 15906709713))) (node (node (lf 783713206178758790) (lf 11678081070) (lf 129754989428796) (lf 783713206178758790)) (node (lf 2023609) (lf 14362935382) (lf 2023609) (lf 2023609)) (node (lf 139103322218715) (lf 9371981922920320254016) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389615707) (lf 8707800026287440527368) (lf 8389615707) (lf 8389615707))) (node (node (lf 4093878299) (lf 1116999921246863400) (lf 9445723872015111913552) (lf 4093878299)) (node (lf 139100906021021) (lf 8486466127796380549144) (lf 139100906021021) (lf 139100906021021)) (node (lf 141302345474209) (lf 806234502648332300) (lf 141302345474209) (lf 141302345474209)) (node (lf 70926620958785) (lf 8707800028486463782924) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 8265006124671624773784) (lf 126457260564582) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 127008023060679) (lf 6862972514117985091624) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608430249) (lf 12617932860) (lf 128108608430249) (lf 128108608430249)) (node (lf 3309861) (lf 8707854072781503954958) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3178861) (lf 1044943975939375174) (lf 13355835527)) (node (lf 129754989961380) (lf 136350717116456) (lf 129754989961380) (lf 129754989961380)) (node (lf 1108007568553951430) (lf 1144052855360962684) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023635) (lf 7674485120582419595272) (lf 2023635) (lf 2023635))) (node (node (lf 10182981059645553180690) (lf 15302418532) (lf 127556637229126) (lf 10182981059645553180690)) (node (lf 4362543129) (lf 136353804124246) (lf 4362543129) (lf 4362543129)) (node (lf 9298154428528259072156) (lf 1117018065336205412) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 68727732019293) (lf 7674485122781442850828) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 103914654638221) (lf 136352529481848) (lf 103914654638221) (lf 103914654638221)) (node (lf 9298023808193998979228) (lf 837764099160358940) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 59930162520101) (lf 806234502782550030) (lf 59930162520101) (lf 59930162520101)) (node (lf 17249018081) (lf 84671925010446) (lf 17249018081) (lf 17249018081))) (node (node (lf 88255274414891845003001860) (lf 1117015862219309152) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 876623) (lf 7822257249148155150376) (lf 876623) (lf 876623)) (node (lf 15906726115) (lf 14764703795) (lf 15906726115) (lf 15906726115)) (node (lf 3326257) (lf 7305757414586021543962) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 548899) (lf 3440961) (lf 8117504225823265783834) (lf 548899)) (node (lf 2751782947) (lf 11543969816) (lf 2751782947) (lf 2751782947)) (node (lf 15906480269) (lf 9150548923247225389096) (lf 15906480269) (lf 15906480269)) (node (lf 9298226494919463764140) (lf 1062958375723958342) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 900812294652502148) (lf 3408249) (lf 103365099356196) (lf 900812294652502148)) (node (lf 167130062766120) (lf 126455514972206) (lf 167130062766120) (lf 167130062766120)) (node (lf 6241869907) (lf 9297996781644673400884) (lf 6241869907) (lf 6241869907)) (node (lf 16712114405) (lf 1071944681372106760) (lf 16712114405) (lf 16712114405))) (node (node (lf 87971199107208) (lf 107213927710748) (lf 130857453863016) (lf 87971199107208)) (node (lf 138001394393243) (lf 8264898033328603856920) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699612375) (lf 9298276029010826690656) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445872513899808129212) (lf 1071944681640542220) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88521357582479) (lf 954870335466537012) (lf 88521357582479) (lf 88521357582479)) (node (lf 1581121) (lf 7896161312436369653788) (lf 1581121) (lf 1581121)) (node (lf 61029808365639) (lf 999897533902471194) (lf 61029808365639) (lf 61029808365639)) (node (lf 3244301) (lf 8117306060842591354894) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597603) (lf 3211601) (lf 9445804907121590779930) (lf 1597603)) (node (lf 2751782921) (lf 102265050841116) (lf 2751782921) (lf 2751782921)) (node (lf 184724396580942) (lf 837768498280611892) (lf 184724396580942) (lf 184724396580942)) (node (lf 17114718383) (lf 1062970470351863900) (lf 17114718383) (lf 17114718383))) (node (node (lf 7527046286980775231620) (lf 3211649) (lf 8191291207615796346916) (lf 7527046286980775231620)) (node (lf 134702859460773) (lf 126456320278586) (lf 134702859460773) (lf 134702859460773)) (node (lf 53332555816989) (lf 9298167921729048674362) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023639) (lf 130851011411976) (lf 2023639) (lf 2023639))) (node (node (lf 102814874558611) (lf 810740296400142376) (lf 8707863110767084290118) (lf 102814874558611)) (node (lf 68723570810909) (lf 9298023787849274884120) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510321745) (lf 1112497968739041288) (lf 6510321745) (lf 6510321745)) (node (lf 9445881518900173848766) (lf 130851279847436) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 88521357631641) (lf 1026927930309902400) (lf 88521357631641) (lf 88521357631641)) (node (lf 1153027620096901280) (lf 9150539910550412492830) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 1908841) (lf 140754065555584) (lf 1908841) (lf 1908841)) (node (lf 3195163) (lf 8191246159524894654478) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 1071960076145508412) (lf 2617319431)) (node (lf 1044928033423917192) (lf 139648580960286) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 761941) (lf 136352865026168) (lf 761941) (lf 761941)) (node (lf 130857723298000) (lf 720652915320127496) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1812127763) (lf 13087703092) (lf 8117459208518689669180) (lf 1812127763)) (node (lf 1564839) (lf 16644636792) (lf 1564839) (lf 1564839)) (node (lf 139103053766813) (lf 1008922878186094676) (lf 139103053766813) (lf 139103053766813)) (node (lf 17114833147) (lf 8560280116893024223240) (lf 17114833147) (lf 17114833147))) (node (node (lf 51131384569883) (lf 95669055479854) (lf 9445732879214366670928) (lf 51131384569883)) (node (lf 106115557073053) (lf 9297870667660967264284) (lf 106115557073053) (lf 106115557073053)) (node (lf 1153045214564941984) (lf 16577036300) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249067261) (lf 8707854071681992327180) (lf 17249067261) (lf 17249067261))) (node (node (lf 1335331) (lf 963886881576763476) (lf 1335331) (lf 1335331)) (node (lf 1035945575395639430) (lf 8486285992607378423848) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136904835899593) (lf 990895284127760444) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522857) (lf 846764701211131930) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1122313) (lf 3309933) (lf 990906277968969808) (lf 1122313)) (node (lf 1433647) (lf 12081004596) (lf 1433647) (lf 1433647)) (node (lf 9076798001593970114710) (lf 9297969756748374245422) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056371) (lf 6051225685288554807304) (lf 2056371) (lf 2056371))) (node (node (lf 2080579607) (lf 16912572540) (lf 120960238452816) (lf 2080579607)) (node (lf 12953526453) (lf 126458870415456) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701915) (lf 8412679184486756958292) (lf 69825498701915) (lf 69825498701915)) (node (lf 68727329366109) (lf 8781289767206029213708) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 846764701413228684) (lf 139651064365182) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 8523358271) (lf 7822203199355556839452) (lf 8523358271) (lf 8523358271)) (node (lf 13134604257418583777378) (lf 9530433550) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3162371) (lf 8559982882616152113166) (lf 3162371) (lf 3162371))) (node (node (lf 99517413499043) (lf 1144037463741677664) (lf 99517413499043) (lf 99517413499043)) (node (lf 1486246157188972610) (lf 9371783751342576058408) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1126030764565946594) (lf 14898937907) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3473717) (lf 8781496940485470027802) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 8781587012478017601562) (lf 1204357)) (node (lf 6912598055) (lf 13423018008) (lf 6912598055) (lf 6912598055)) (node (lf 7449747535) (lf 9298167911833444024360) (lf 7449747535) (lf 7449747535)) (node (lf 69826438291503) (lf 1071965570952183878) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1155085) (lf 3539321) (lf 120957285662756) (lf 1155085)) (node (lf 1466419) (lf 102266661453876) (lf 1466419) (lf 1466419)) (node (lf 8255135771) (lf 9150449850652492824628) (lf 8255135771) (lf 8255135771)) (node (lf 16980549845) (lf 7674584199774221926408) (lf 16980549845) (lf 16980549845))) (node (node (lf 101165808427144) (lf 954848892238331932) (lf 140753461313646) (lf 101165808427144)) (node (lf 1126003273486450842) (lf 954857689203769368) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1144037465621479638) (lf 9372063008604333998182) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 70927023726687) (lf 7674584201973245181964) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 122608365609119) (lf 1135014320561684532) (lf 122608365609119) (lf 122608365609119)) (node (lf 8657575997) (lf 9150593952646429409308) (lf 8657575997) (lf 8657575997)) (node (lf 131407277777123) (lf 1071955127940530202) (lf 131407277777123) (lf 131407277777123)) (node (lf 3162383) (lf 8560136005003482988558) (lf 3162383) (lf 3162383)))) (node (node (node (lf 73733) (lf 3342673) (lf 936838893184614436) (lf 73733)) (node (lf 57727112224777) (lf 117658213859356) (lf 57727112224777) (lf 57727112224777)) (node (lf 15101206733) (lf 963872586382098490) (lf 15101206733) (lf 15101206733)) (node (lf 1144045712696983726) (lf 1044957171353976926) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1216014782356905990) (lf 10470121500) (lf 8707854084876131860516) (lf 1216014782356905990)) (node (lf 1098979476296319140) (lf 13423345728) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 68725987057693) (lf 1117002671636545600) (lf 68725987057693) (lf 68725987057693)) (node (lf 113643749955258445950943288) (lf 8191246156226359771144) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 120409073901723) (lf 878307491728326696) (lf 9445777909713082318918) (lf 120409073901723)) (node (lf 106115557187765) (lf 1117002668952191000) (lf 106115557187765) (lf 106115557187765)) (node (lf 123710025212113) (lf 1112516660436992008) (lf 123710025212113) (lf 123710025212113)) (node (lf 70927023841377) (lf 8191246158425383026700) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 123705863954585) (lf 1135012668542779456) (lf 123705863954585) (lf 123705863954585)) (node (lf 811075) (lf 837764099965665320) (lf 811075) (lf 811075)) (node (lf 66527500738601) (lf 891811143516471332) (lf 66527500738601) (lf 66527500738601)) (node (lf 3326235) (lf 9445624756539425865742) (lf 3326235) (lf 3326235)))) (node (node (node (lf 4764852231) (lf 3424613) (lf 14899478622) (lf 4764852231)) (node (lf 163834346455074) (lf 102265856147496) (lf 163834346455074) (lf 163834346455074)) (node (lf 134155184283858) (lf 1008923975818674262) (lf 134155184283858) (lf 134155184283858)) (node (lf 111830139851395718072385586) (lf 7674476113383164837896) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 945853788618670227) (lf 1638539) (lf 8781541995173441486908) (lf 945853788618670227)) (node (lf 2023591) (lf 123159530176596) (lf 2023591) (lf 2023591)) (node (lf 139103322218701) (lf 1144030867007455316) (lf 139103322218701) (lf 139103322218701)) (node (lf 17114816747) (lf 9445732839631948070920) (lf 17114816747) (lf 17114816747))) (node (node (lf 51131384569869) (lf 107215270019136) (lf 9445732885811436437596) (lf 51131384569869)) (node (lf 139100905971885) (lf 7084306414808068325404) (lf 139100905971885) (lf 139100905971885)) (node (lf 6913040483) (lf 990890333708189708) (lf 6913040483) (lf 6913040483)) (node (lf 141304358969537) (lf 8707863078881247084556) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 11208532131) (lf 1135023667417153620) (lf 11208532131) (lf 11208532131)) (node (lf 128107132035209) (lf 6862999535715749363752) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638012073) (lf 13288128563) (lf 15638012073) (lf 15638012073)) (node (lf 3260715) (lf 999887088542007322) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9740061028098481635332) (lf 3244399) (lf 1071971071261786192) (lf 9740061028098481635332)) (node (lf 7449468967) (lf 14228488276) (lf 7449468967) (lf 7449468967)) (node (lf 8120967255) (lf 8265006131814288850990) (lf 8120967255) (lf 8120967255)) (node (lf 9224480056518695862450) (lf 8191047997842755108872) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10268893319) (lf 878294296514854936) (lf 130855843250256) (lf 10268893319)) (node (lf 12953526441) (lf 126459138850916) (lf 12953526441) (lf 12953526441)) (node (lf 69825498701855) (lf 9371909876321398472788) (lf 69825498701855) (lf 69825498701855)) (node (lf 139105067180253) (lf 84671790792716) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 990895282651873420) (lf 864786795295408174) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523341871) (lf 9150395794262824747036) (lf 8523341871) (lf 8523341871)) (node (lf 130307497681061) (lf 936847138313863182) (lf 130307497681061) (lf 130307497681061)) (node (lf 3318163) (lf 846764700405825550) (lf 3318163) (lf 3318163))) (node (node (lf 125905692598437) (lf 1144039662764933220) (lf 125905692598437) (lf 125905692598437)) (node (lf 1679499) (lf 9298023796645367906344) (lf 1679499) (lf 1679499)) (node (lf 200119438647396) (lf 16577790056) (lf 200119438647396) (lf 200119438647396)) (node (lf 3473719) (lf 122056126218266) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 286725) (lf 3178813) (lf 7674737332057157451802) (lf 286725)) (node (lf 125906229436549) (lf 1135043458626453624) (lf 125906229436549) (lf 125906229436549)) (node (lf 1925259) (lf 1035937876733116456) (lf 1925259) (lf 1925259)) (node (lf 16980484325) (lf 17181335680) (lf 16980484325) (lf 16980484325))) (node (node (lf 110511187370117) (lf 3482023) (lf 1071977668331552860) (lf 110511187370117)) (node (lf 104465350049934) (lf 16644407416) (lf 104465350049934) (lf 104465350049934)) (node (lf 8120868889) (lf 1117002670428586030) (lf 8120868889) (lf 8120868889)) (node (lf 8121131061) (lf 738678308946083848) (lf 8121131061) (lf 8121131061))) (node (node (lf 14429708439) (lf 963877532842246168) (lf 130856648556636) (lf 14429708439)) (node (lf 16711622809) (lf 139654889193596) (lf 16711622809) (lf 16711622809)) (node (lf 105784551419033653416149022) (lf 9150593984532266614870) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139104664527069) (lf 9445426597056309575692) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 52228882915343) (lf 1116999921649516590) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114341567) (lf 9297996768450533867548) (lf 17114341567) (lf 17114341567)) (node (lf 9003074085041039229092) (lf 1153019920428040206) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211529) (lf 1044923084010487822) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335431) (lf 3162443) (lf 9445723842328297963546) (lf 1335431)) (node (lf 11745419427) (lf 138548666662936) (lf 11745419427) (lf 11745419427)) (node (lf 7449862223) (lf 9298275998224501112872) (lf 7449862223) (lf 7449862223)) (node (lf 13503584176538181550126) (lf 1062963868517138483) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 95118293049477) (lf 3416479) (lf 140748495257636) (lf 95118293049477)) (node (lf 1466531) (lf 123157382692916) (lf 1466531) (lf 1466531)) (node (lf 14967070931) (lf 7822284280641524072506) (lf 14967070931) (lf 14967070931)) (node (lf 9298276040562678857908) (lf 8560136001704948105224) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10404368998033204142098) (lf 1116999920441557020) (lf 9445669823322025230406) (lf 10404368998033204142098)) (node (lf 68723839311931) (lf 1135001674298916888) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843297) (lf 98417029218312) (lf 1843297) (lf 1843297)) (node (lf 141304358887647) (lf 8191201122429109239820) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 122606218043535) (lf 1008913531397734458) (lf 122606218043535) (lf 122606218043535)) (node (lf 141300197728441) (lf 9150620974244193681436) (lf 141300197728441) (lf 141300197728441)) (node (lf 131407143526599) (lf 108863664947270) (lf 131407143526599) (lf 131407143526599)) (node (lf 3326223) (lf 122055320911886) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9463472261) (lf 3277149) (lf 1153011675298791460) (lf 9463472261)) (node (lf 128104447402121) (lf 138548935098396) (lf 128104447402121) (lf 128104447402121)) (node (lf 14698586323) (lf 1008911881190768704) (lf 14698586323) (lf 14698586323)) (node (lf 16040927441) (lf 1071984266676387944) (lf 16040927441) (lf 16040927441))) (node (node (lf 86871016292486) (lf 13087604776) (lf 120958896275516) (lf 86871016292486)) (node (lf 1564857) (lf 138551351017536) (lf 1564857) (lf 1564857)) (node (lf 12839492372788973043740) (lf 9150593972437638709312) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1153058410315186360) (lf 8117504215927661133832) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8043618172539877081226) (lf 1026927928699289640) (lf 8560280156475442823248) (lf 8043618172539877081226)) (node (lf 139100906021045) (lf 9298113859841822457880) (lf 139100906021045) (lf 139100906021045)) (node (lf 141302345490593) (lf 806229005090111500) (lf 141302345490593) (lf 141302345490593)) (node (lf 70926889590881) (lf 8117504218126684389388) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 123708011454617) (lf 117661167542358) (lf 123708011454617) (lf 123708011454617)) (node (lf 12027736550504854511682) (lf 1026915284315570216) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638257865) (lf 1062947929356861476) (lf 15638257865) (lf 15638257865)) (node (lf 3195173) (lf 8781587005880947834894) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355786375) (lf 3457383) (lf 936857584882286662) (lf 13355786375)) (node (lf 130303739076749) (lf 123156577386536) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609976631495) (lf 1144037462198173792) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007219) (lf 9445363544462503018504) (lf 2007219) (lf 2007219))) (node (node (lf 5704687645) (lf 15033524320) (lf 114362497499206) (lf 5704687645)) (node (lf 3825639465) (lf 123159664394326) (lf 3825639465) (lf 3825639465)) (node (lf 8265136760400524181660) (lf 1117015866312949856) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 9372081034554964132026) (lf 720654015100207116) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 103914386186381) (lf 123158389948512) (lf 8781713156148537688168) (lf 103914386186381)) (node (lf 9298023808194401697948) (lf 9150341751067296202780) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8634112179769926238370) (lf 1153019920293822476) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304224751809) (lf 720660612304289806) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 10773132748219717271556) (lf 1135024766928781398) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1044949476249747592) (lf 9371756729744811786280) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 893035) (lf 13960110160) (lf 893035) (lf 893035)) (node (lf 3244337) (lf 7674584209669826576410) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548871) (lf 3350935) (lf 8707755000186771390490) (lf 548871)) (node (lf 8412526037914533249156) (lf 1144052856904466556) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027432077) (lf 8412670153098246389800) (lf 14027432077) (lf 14027432077)) (node (lf 16980484269) (lf 1112510067527876678) (lf 16980484269) (lf 16980484269))) (node (node (lf 900803497552822404) (lf 3539315) (lf 1153049058694135912) (lf 900803497552822404)) (node (lf 1071961176664227982) (lf 13423198254) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1549304248956272664) (lf 9298194936729743179822) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 7852564565) (lf 990879888079290376) (lf 7852564565) (lf 7852564565))) (node (node (lf 204809) (lf 1135014318682636312) (lf 130856782774366) (lf 204809)) (node (lf 94905178124558541550665754) (lf 6641584554839210524696) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025195679) (lf 9371981935014948159574) (lf 123710025195679) (lf 123710025195679)) (node (lf 9445872513900345131228) (lf 936836692819181580) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88521357615247) (lf 878304193998700596) (lf 88521357615247) (lf 88521357615247)) (node (lf 12819226783) (lf 9298023790048298139676) (lf 12819226783) (lf 12819226783)) (node (lf 1099008067021611172) (lf 16577151002) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3326217) (lf 6936714440123032567822) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597579) (lf 3293515) (lf 9445732849527552720922) (lf 1597579)) (node (lf 15503515783) (lf 11544002588) (lf 15503515783) (lf 15503515783)) (node (lf 184724396580942) (lf 109962841129006) (lf 184724396580942) (lf 184724396580942)) (node (lf 16040943791) (lf 1071971072536854608) (lf 16040943791) (lf 16040943791))) (node (node (lf 918820095354028164) (lf 3383707) (lf 8781541981979301953572) (lf 918820095354028164)) (node (lf 93091568025198314593337380) (lf 116560715481146) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16846119067) (lf 9371810782835944980538) (lf 16846119067) (lf 16846119067)) (node (lf 2040055) (lf 122054918258696) (lf 2040055) (lf 2040055))) (node (node (lf 87421711769747) (lf 954870333990141982) (lf 8781641079862801956934) (lf 87421711769747)) (node (lf 35738221977629) (lf 900822190256504856) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510338129) (lf 12013600776) (lf 6510338129) (lf 6510338129)) (node (lf 9445881521099734106334) (lf 122055186694156) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8191210140627843104918) (lf 963877535526600768) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1153027620231151800) (lf 8264898036627138740254) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9076843046387410583718) (lf 129754385875052) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277077) (lf 140747018862606) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1105927) (lf 3211615) (lf 999902482107449404) (lf 1105927)) (node (lf 128105521160329) (lf 123155906297886) (lf 128105521160329) (lf 128105521160329)) (node (lf 14698569875) (lf 116561655726164) (lf 14698569875) (lf 14698569875)) (node (lf 17248919761) (lf 1153051258992459884) (lf 17248919761) (lf 17248919761))) (node (node (lf 1204243) (lf 11677491246) (lf 130854501072956) (lf 1204243)) (node (lf 1564851) (lf 15034024032) (lf 1564851) (lf 1564851)) (node (lf 123709890977949) (lf 9372062987713613070400) (lf 123709890977949) (lf 123709890977949)) (node (lf 8389615675) (lf 8781587002582412951560) (lf 8389615675) (lf 8389615675))) (node (node (lf 6241361947) (lf 1134999473396146216) (lf 8560289163674697580624) (lf 6241361947)) (node (lf 106115557138605) (lf 9150548914451132366872) (lf 106115557138605) (lf 106115557138605)) (node (lf 141302345375905) (lf 846775145632071692) (lf 141302345375905) (lf 141302345375905)) (node (lf 14167680482238421270592) (lf 8781587004781436207116) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 1008911880453079196) (lf 136352865214584) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1035945575462789314) (lf 7084333443002902364200) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16712016101) (lf 16577429564) (lf 16712016101) (lf 16712016101)) (node (lf 3326245) (lf 9445723835731228196878) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355901063) (lf 3195245) (lf 1062958374448889926) (lf 13355901063)) (node (lf 129753983254668) (lf 138549740404776) (lf 129753983254668) (lf 129753983254668)) (node (lf 1108007568553951382) (lf 6862999539014284247086) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023603) (lf 8559928836122088685576) (lf 2023603) (lf 2023603))) (node (node (lf 10182981059645553131524) (lf 15436636262) (lf 129755660517446) (lf 10182981059645553131524)) (node (lf 8120705081) (lf 138552827412566) (lf 8120705081) (lf 8120705081)) (node (lf 9298167940976408625308) (lf 1117019164847833190) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70926889492573) (lf 8117206980551277395980) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 121506840682637) (lf 138550008963196) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362592315) (lf 864785696924631068) (lf 4362592315) (lf 4362592315)) (node (lf 64328745951333) (lf 846775145766289422) (lf 64328745951333) (lf 64328745951333)) (node (lf 17249018049) (lf 7305604285601620901902) (lf 17249018049) (lf 17249018049))) (node (node (lf 10773348927599102173188) (lf 1117015865977405536) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 745539) (lf 8264979106917989695528) (lf 745539) (lf 745539)) (node (lf 16846266603) (lf 14765416540) (lf 16846266603) (lf 16846266603)) (node (lf 3375413) (lf 8117414153830718210074) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 9518817198302440767492) (lf 3522881) (lf 8191291202118238208026) (lf 9518817198302440767492)) (node (lf 3154452519) (lf 95667712540696) (lf 3154452519) (lf 3154452519)) (node (lf 1062970472298815628) (lf 8412724196293774934056) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1957999) (lf 1112518863621029958) (lf 1957999) (lf 1957999))) (node (node (lf 1155211) (lf 3424633) (lf 8117414159328276348964) (lf 1155211)) (node (lf 20401471528) (lf 136351119769646) (lf 20401471528) (lf 20401471528)) (node (lf 6241869851) (lf 7822284277342989189172) (lf 6241869851) (lf 6241869851)) (node (lf 16712114389) (lf 1153009474664923144) (lf 16712114389) (lf 16712114389))) (node (node (lf 101165808427158) (lf 878297595318222876) (lf 140753058660456) (lf 101165808427158)) (node (lf 855787295844221082) (lf 8412471985918548705304) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610245099679) (lf 9372063005305799114848) (lf 122610245099679) (lf 122610245099679)) (node (lf 9335178535360133824700) (lf 1153009474933358604) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 122606352326807) (lf 963877534721294388) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362592317) (lf 9150539909450900865052) (lf 4362592317) (lf 4362592317)) (node (lf 108203214782563847118798886) (lf 1112511164086730778) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260685) (lf 103363622961166) (lf 3260685) (lf 3260685)))) (node (node (node (lf 7158066364012550996100) (lf 3244369) (lf 846766900637040676) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 105563585773596) (lf 3825541157) (lf 3825541157)) (node (lf 184724396580942) (lf 864790096044884020) (lf 184724396580942) (lf 184724396580942)) (node (lf 131407411994799) (lf 1071977669606621276) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1171471) (lf 3277185) (lf 8707800041680603316260) (lf 1171471)) (node (lf 846777897163571364) (lf 136351925076026) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 68725718605853) (lf 9298276008120105762874) (lf 68725718605853) (lf 68725718605853)) (node (lf 8121131113) (lf 140746616209416) (lf 8121131113) (lf 8121131113))) (node (node (lf 120407060603027) (lf 878300894658461736) (lf 8781650087062056714310) (lf 120407060603027)) (node (lf 11658630518499585720348) (lf 954873082366558232) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 8657838173) (lf 936847137911209992) (lf 8657838173) (lf 8657838173)) (node (lf 9408965512754617893054) (lf 140746884644876) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 106113677910173) (lf 1035935129564659776) (lf 106113677910173) (lf 106113677910173)) (node (lf 1597507) (lf 8412724190796216795166) (lf 1597507) (lf 1597507)) (node (lf 66527500755045) (lf 846775147242684452) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244315) (lf 8560181040999756775438) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 13288865862) (lf 4764803079)) (node (lf 1044936279962468488) (lf 11544100904) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 134155184283858) (lf 139651399909502) (lf 134155184283858) (lf 134155184283858)) (node (lf 140753462198480) (lf 6936606350433440595976) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 10403111059) (lf 12483387450) (lf 8191246184813662093372) (lf 10403111059)) (node (lf 1564823) (lf 16913072252) (lf 1564823) (lf 1564823)) (node (lf 123709890928845) (lf 1026937276695609428) (lf 123709890928845) (lf 123709890928845)) (node (lf 16980599019) (lf 8781641045777941495816) (lf 16980599019) (lf 16980599019))) (node (node (lf 4093878285) (lf 107214062059566) (lf 8707908152260916215888) (lf 4093878285)) (node (lf 139101174472877) (lf 774711505353768988) (lf 139101174472877) (lf 139101174472877)) (node (lf 9445746397716005126304) (lf 891811141905858572) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 141304359002337) (lf 8781641047976964751372) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 303139) (lf 1008922877850550356) (lf 303139) (lf 303139)) (node (lf 128107132035271) (lf 9150368779262130241576) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835899561) (lf 1112510066856788028) (lf 136904835899561) (lf 136904835899561)) (node (lf 3162411) (lf 10738679834) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740061028098481635332) (lf 3342701) (lf 999913477223727184) (lf 9740061028098481635332)) (node (lf 516143) (lf 12483657786) (lf 516143) (lf 516143)) (node (lf 6510272597) (lf 7084387489496965791790) (lf 6510272597) (lf 6510272597)) (node (lf 1859795) (lf 6936669400828223897608) (lf 1859795) (lf 1859795))) (node (node (lf 2080563219) (lf 16913031292) (lf 122059750096976) (lf 2080563219)) (node (lf 12416622761) (lf 136354475212896) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701911) (lf 8486466160781729382484) (lf 69825498701911) (lf 69825498701911)) (node (lf 68726792364093) (lf 9445372553860781031436) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 990879889489084556) (lf 810743599766863918) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4228341807) (lf 8264925057125391384604) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076773038304280612) (lf 16577052686) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195139) (lf 8707556835206096961550) (lf 3195139) (lf 3195139))) (node (node (lf 125906229436579) (lf 1035953271707844708) (lf 125906229436579) (lf 125906229436579)) (node (lf 1679555) (lf 900825489865179176) (lf 1679555) (lf 1679555)) (node (lf 1941613) (lf 14899634270) (lf 1941613) (lf 1941613)) (node (lf 3522869) (lf 108861986488346) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 9445669799132769419290) (lf 1335429)) (node (lf 11342766243) (lf 116558433779736) (lf 11342766243) (lf 11342766243)) (node (lf 5436465167) (lf 9371954888128416448552) (lf 5436465167) (lf 5436465167)) (node (lf 13503584176538450182222) (lf 1112519963132674118) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 147336437276676) (lf 3187075) (lf 122056797306916) (lf 147336437276676)) (node (lf 434227) (lf 105565196386356) (lf 434227) (lf 434227)) (node (lf 14967087323) (lf 9371810779537410097204) (lf 14967087323) (lf 14967087323)) (node (lf 16980549813) (lf 8117306057544056471560) (lf 16980549813) (lf 16980549813))) (node (node (lf 1269787) (lf 1008892087766876188) (lf 8117504250012521594950) (lf 1269787)) (node (lf 1126004372998078618) (lf 963864888458526744) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1008928926708973726) (lf 806221308240166920) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 69827243663455) (lf 8117306059743079727116) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 87421577519247) (lf 1144021519816441908) (lf 87421577519247) (lf 87421577519247)) (node (lf 11806492703664705601592) (lf 9298167905236374257692) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 128108608643271) (lf 1112519960179884058) (lf 128108608643271) (lf 128108608643271)) (node (lf 3211535) (lf 8781496933888400261134) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483101701) (lf 3227993) (lf 990882088713158692) (lf 2483101701)) (node (lf 7046766601) (lf 123155772080156) (lf 7046766601) (lf 7046766601)) (node (lf 15101206729) (lf 1008908582655885370) (lf 15101206729) (lf 15101206729)) (node (lf 16040960233) (lf 1062971569863491678) (lf 16040960233) (lf 16040960233))) (node (node (lf 1216014783430647814) (lf 10469531676) (lf 9445723847825856102436) (lf 1216014783430647814)) (node (lf 1098981675319574692) (lf 116561118134336) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 68725718556701) (lf 1135017070146060352) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153058410315284712) (lf 8560181037701221892104) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6862900449933387776138) (lf 109964250382376) (lf 8781713137456840015942) (lf 6862900449933387776138)) (node (lf 106115557187757) (lf 7896161310237346398232) (lf 106115557187757) (lf 106115557187757)) (node (lf 141302345490653) (lf 1062947927477813256) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023841345) (lf 8560181039900245147660) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 123708011454623) (lf 1135014321366990912) (lf 123708011454623) (lf 123708011454623)) (node (lf 1630403) (lf 864785697729937448) (lf 1630403) (lf 1630403)) (node (lf 1621353597059760168) (lf 936838887815667748) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3490077) (lf 8117504219226196017166) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4765048839) (lf 3457381) (lf 15570567272) (lf 4765048839)) (node (lf 163834346553390) (lf 105564391079976) (lf 163834346553390) (lf 163834346553390)) (node (lf 16376365269) (lf 1144031964640034902) (lf 16376365269) (lf 16376365269)) (node (lf 2023669) (lf 8117197971152999383048) (lf 2023669) (lf 2023669))) (node (node (lf 3556974611) (lf 1638595) (lf 9445624781828193304636) (lf 3556974611)) (node (lf 2023575) (lf 125358553464916) (lf 2023575) (lf 2023575)) (node (lf 139103322218653) (lf 1008923977697722454) (lf 139103322218653) (lf 139103322218653)) (node (lf 17114816731) (lf 9445777875628221857800) (lf 17114816731) (lf 17114816731))) (node (node (lf 10478164998020038606860) (lf 13423181963) (lf 8781695135152958406748) (lf 10478164998020038606860)) (node (lf 139100905971869) (lf 7822176177757792567324) (lf 139100905971869) (lf 139100905971869)) (node (lf 15504023779) (lf 999897532962947084) (lf 15504023779) (lf 15504023779)) (node (lf 17249067233) (lf 8781650055176219508748) (lf 17249067233) (lf 17249067233))) (node (node (lf 15235063971) (lf 1144030866671910996) (lf 15235063971) (lf 15235063971)) (node (lf 127557309112518) (lf 7084360464600666636328) (lf 127557309112518) (lf 127557309112518)) (node (lf 136904835670185) (lf 13289021510) (lf 136904835670185) (lf 136904835670185)) (node (lf 3309867) (lf 1062937483325308954) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1188972293469052932) (lf 3260783) (lf 1153035864554602576) (lf 1188972293469052932)) (node (lf 7449468943) (lf 14362706006) (lf 7449468943) (lf 7449468943)) (node (lf 6510272537) (lf 8486367060699206123566) (lf 6510272537) (lf 6510272537)) (node (lf 2007157) (lf 8559982879317617229832) (lf 2007157) (lf 2007157))) (node (node (lf 14429659287) (lf 878300893584719896) (lf 140751448047696) (lf 14429659287)) (node (lf 12953526425) (lf 136354877866086) (lf 12953526425) (lf 12953526425)) (node (lf 69825364451415) (lf 8412724220483030745172) (lf 69825364451415) (lf 69825364451415)) (node (lf 139105067180221) (lf 7305604284502109274124) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 990895282853224588) (lf 878307492130979886) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8523341855) (lf 9297969746852769595420) (lf 8523341855) (lf 8523341855)) (node (lf 130307766132901) (lf 990890333842407438) (lf 130307766132901) (lf 130307766132901)) (node (lf 3326211) (lf 10738581518) (lf 3326211) (lf 3326211))) (node (node (lf 99517145063557) (lf 1117019164512288870) (lf 99517145063557) (lf 99517145063557)) (node (lf 1794243) (lf 9371810772940340330536) (lf 1794243) (lf 1794243)) (node (lf 15906726117) (lf 15839158380) (lf 15906726117) (lf 15906726117)) (node (lf 3359035) (lf 127553684439066) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 548869) (lf 3195197) (lf 8117459189826991996954) (lf 548869)) (node (lf 6641602578041397330052) (lf 1144050654123114616) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1053962173263921290) (lf 1117002670025932840) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 15906676941) (lf 17181892736) (lf 15906676941) (lf 15906676941))) (node (node (lf 110512261111941) (lf 3359091) (lf 1153042461624369244) (lf 110512261111941)) (node (lf 130854635823270) (lf 16912842876) (lf 130854635823270) (lf 130854635823270)) (node (lf 8120967193) (lf 8265096203806836424750) (lf 8120967193) (lf 8120967193)) (node (lf 8389566565) (lf 846764700003172360) (lf 8389566565) (lf 8389566565))) (node (node (lf 7895918115861830975622) (lf 1008913529116033048) (lf 140752253354076) (lf 7895918115861830975622)) (node (lf 9150449853405299277976) (lf 6198808653873847435288) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105785658228184424664121374) (lf 9371954913417183887446) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 139104664527037) (lf 846764700271607820) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10551960982613777399830) (lf 1135002772938129454) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819325103) (lf 9371783744745506291740) (lf 12819325103) (lf 12819325103)) (node (lf 1062977070778040484) (lf 98417029365786) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3227913) (lf 1062937482520002574) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597575) (lf 3195211) (lf 8560289133987883630618) (lf 1597575)) (node (lf 15503515811) (lf 139648178307096) (lf 15503515811) (lf 15503515811)) (node (lf 6375989263) (lf 9372062974519473537064) (lf 6375989263) (lf 6375989263)) (node (lf 110621361574202983892762670) (lf 1062963873282097232) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 112711552835717) (lf 3441021) (lf 7674737337554715590692) (lf 112711552835717)) (node (lf 1466515) (lf 138550545711156) (lf 1466515) (lf 1466515)) (node (lf 16846151899) (lf 7896071256936496496698) (lf 16846151899) (lf 16846151899)) (node (lf 991351) (lf 108860778528776) (lf 991351) (lf 991351))) (node (node (lf 10404369013426501156891) (lf 1135014318951071772) (lf 8191345269503022563398) (lf 10404369013426501156891)) (node (lf 33539064504349) (lf 1144008873553674264) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510338141) (lf 806234502379896840) (lf 6510338141) (lf 6510338141)) (node (lf 141304358756543) (lf 108861046964236) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 122608365592719) (lf 1144021520219095098) (lf 122608365592719) (lf 122608365592719)) (node (lf 141300197728417) (lf 9372062967922403770396) (lf 141300197728417) (lf 141300197728417)) (node (lf 131407143297191) (lf 114359947362355) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178773) (lf 127552879132686) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074084997) (lf 3293533) (lf 12617777212) (lf 11074084997)) (node (lf 101716168319113) (lf 139648446742556) (lf 101716168319113) (lf 101716168319113)) (node (lf 14295916691) (lf 1116998272247857216) (lf 14295916691) (lf 14295916691)) (node (lf 17248936145) (lf 1153049059969204328) (lf 17248936145) (lf 17248936145))) (node (node (lf 95667109314694) (lf 1409163) (lf 122058407919676) (lf 95667109314694)) (node (lf 1515687) (lf 139650862661696) (lf 1515687) (lf 1515687)) (node (lf 12839492374438441811996) (lf 9298167925027583557696) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2056315) (lf 8191291192222633558024) (lf 2056315) (lf 2056315))) (node (node (lf 1286173) (lf 1035935127954047016) (lf 8707854109065387671632) (lf 1286173)) (node (lf 103916399599773) (lf 9371900836136794882072) (lf 103916399599773) (lf 103916399599773)) (node (lf 141302345474257) (lf 1112473779751305228) (lf 141302345474257) (lf 141302345474257)) (node (lf 70926889590849) (lf 8191291194421656813580) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 864779649745649816) (lf 123158725681248) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12027664488512300269574) (lf 1144008874627416104) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638257833) (lf 1071955128611618852) (lf 15638257833) (lf 15638257833)) (node (lf 3227941) (lf 9445669792535699652622) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134610055) (lf 3211625) (lf 990900780410830918) (lf 10134610055)) (node (lf 130304812884109) (lf 125355600674856) (lf 130304812884109) (lf 130304812884109)) (node (lf 122609976631447) (lf 1135043457082949752) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056439) (lf 5682236760618164142088) (lf 2056439) (lf 2056439))) (node (node (lf 10182836931263069306884) (lf 15033172035) (lf 120959567364166) (lf 10182836931263069306884)) (node (lf 8120639541) (lf 125358687682646) (lf 8120639541) (lf 8120639541)) (node (lf 9298167940976811344028) (lf 1135030264822464608) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2072701) (lf 78074720927756) (lf 2072701) (lf 2072701))) (node (node (lf 121506572230797) (lf 125357413204068) (lf 9445804952201567518828) (lf 121506572230797)) (node (lf 9298023808194401632412) (lf 9297915703657241051164) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1876069) (lf 98417029267470) (lf 1876069) (lf 1876069)) (node (lf 17249050849) (lf 6051225688587089690638) (lf 17249050849) (lf 17249050849))) (node (node (lf 10773348927599102173218) (lf 1026943873429831776) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 127557309112456) (lf 7084387486198430908456) (lf 127557309112456) (lf 127557309112456)) (node (lf 909419) (lf 13959618640) (lf 909419) (lf 909419)) (node (lf 3260721) (lf 8117306067439661121562) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 286739) (lf 3375425) (lf 8781541976481743814682) (lf 286739)) (node (lf 8412526040113556504708) (lf 85772107743256) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15906611405) (lf 9150539916047970631720) (lf 15906611405) (lf 15906611405)) (node (lf 15906480301) (lf 1044943977214443590) (lf 15906480301) (lf 15906480301))) (node (node (lf 900812293645844612) (lf 3252619) (lf 1071986464424575084) (lf 900812293645844612)) (node (lf 4362461225) (lf 116559910174766) (lf 4362461225) (lf 4362461225)) (node (lf 1794139) (lf 9298276001523035996206) (lf 1794139) (lf 1794139)) (node (lf 7852564533) (lf 1044923083607834632) (lf 7852564533) (lf 7852564533))) (node (node (lf 88520954929289) (lf 1144021517937393688) (lf 140752387571806) (lf 88520954929289)) (node (lf 105016045559963) (lf 7822176175558769311768) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025162911) (lf 9150612004428334268512) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445872513900345131196) (lf 990879888347725836) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 105014166282395) (lf 878307492533633076) (lf 105014166282395) (lf 105014166282395)) (node (lf 17114325167) (lf 9371810766343270563868) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 891811142845382682) (lf 1892455) (lf 1892455)) (node (lf 3178765) (lf 90169483231246) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335443) (lf 3342667) (lf 9445777885523826507802) (lf 1335443)) (node (lf 8486285992611741450374) (lf 95667980976156) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 184724396580942) (lf 954858790057574446) (lf 184724396580942) (lf 184724396580942)) (node (lf 17114718439) (lf 1153035865829670992) (lf 17114718439) (lf 17114718439))) (node (node (lf 918828891447050372) (lf 3441023) (lf 9445624768634053771300) (lf 918828891447050372)) (node (lf 103916265447589) (lf 123157785346106) (lf 103916265447589) (lf 103916265447589)) (node (lf 9224371956933029675162) (lf 8412670162993851039802) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2089207) (lf 127552476479496) (lf 2089207) (lf 2089207))) (node (node (lf 102815008792731) (lf 107213927809064) (lf 9445723866517553774662) (lf 102815008792731)) (node (lf 68723839311925) (lf 7822257240352062128152) (lf 68723839311925) (lf 68723839311925)) (node (lf 8657838175) (lf 16577003528) (lf 8657838175) (lf 8657838175)) (node (lf 9445881521099734106302) (lf 127552744914956) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8191210140627843104910) (lf 1008911878976176192) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1153027620231151776) (lf 9297915704756752678942) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 9076870068535266164902) (lf 135805525033068) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326229) (lf 7674737325460087685134) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1006706695) (lf 3277151) (lf 1044938478381236284) (lf 1006706695)) (node (lf 828755251310133384) (lf 136350046027806) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8043744303020015894674) (lf 117661167353942) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17248886993) (lf 1153052358504087662) (lf 17248886993) (lf 17248886993))) (node (node (lf 188435) (lf 13087653934) (lf 140750105870396) (lf 188435)) (node (lf 1466535) (lf 15302459492) (lf 1466535) (lf 1466535)) (node (lf 139103053766869) (lf 9372081002112122585152) (lf 139103053766869) (lf 139103053766869)) (node (lf 8523833435) (lf 9445669789237164769288) (lf 8523833435) (lf 8523833435))) (node (node (lf 33537051025421) (lf 1135014319756378152) (lf 8707863116264642429008) (lf 33537051025421)) (node (lf 106115557138589) (lf 9150593950447406153752) (lf 106115557138589) (lf 106115557138589)) (node (lf 1153045214564942032) (lf 9395658764) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 14167680481138641207360) (lf 9445669791436188024844) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 1008911880453079192) (lf 138551888470140) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 963880284776317062) (lf 8264925063722461151272) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638241481) (lf 891816092325429308) (lf 15638241481) (lf 15638241481)) (node (lf 3408169) (lf 8781650056275731136526) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13356032135) (lf 3244397) (lf 1071965573703647302) (lf 13356032135)) (node (lf 129754989961356) (lf 139649252048936) (lf 129754989961356) (lf 129754989961356)) (node (lf 1108003719927611542) (lf 7084360467899201519662) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056419) (lf 8781289765007005958152) (lf 2056419) (lf 2056419))) (node (node (lf 10182981059645553180676) (lf 16644137080) (lf 130855172161606) (lf 10182981059645553180676)) (node (lf 3825541145) (lf 139652339056726) (lf 3825541145) (lf 3825541145)) (node (lf 1826911) (lf 1135043458961997944) (lf 1826911) (lf 1826911)) (node (lf 70926889492541) (lf 8190993956846249820172) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 121508719763613) (lf 138551552737404) (lf 121508719763613) (lf 121508719763613)) (node (lf 4362592303) (lf 954857689472204828) (lf 4362592303) (lf 4362592303)) (node (lf 59930430971941) (lf 9529876494) (lf 59930430971941) (lf 59930430971941)) (node (lf 17248821441) (lf 7674539167076483022862) (lf 17248821441) (lf 17248821441))) (node (node (lf 95119098552483) (lf 1135030260728823904) (lf 95119098552483) (lf 95119098552483)) (node (lf 876611) (lf 9150422822457658785832) (lf 876611) (lf 876611)) (node (lf 16040943843) (lf 14764925020) (lf 16040943843) (lf 16040943843)) (node (lf 3391797) (lf 8191201130125690634266) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 8560226083593100328986) (lf 1106053)) (node (lf 2751782919) (lf 98966247473176) (lf 2751782919) (lf 2751782919)) (node (lf 5436465223) (lf 8486511172588747358248) (lf 5436465223) (lf 5436465223)) (node (lf 69826438324327) (lf 1071965570347876403) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1171595) (lf 3449251) (lf 108862657576996) (lf 1171595)) (node (lf 20401618990) (lf 138550143057966) (lf 20401618990) (lf 20401618990)) (node (lf 6376087635) (lf 7896071253637961613364) (lf 6376087635) (lf 6376087635)) (node (lf 16712114357) (lf 6936714436824497684488) (lf 16712114357) (lf 16712114357))) (node (node (lf 101165338640520) (lf 837755301926486044) (lf 130857722298476) (lf 101165338640520)) (node (lf 1126004373065261234) (lf 783720903363379224) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140202699612319) (lf 9372081019704308629600) (lf 140202699612319) (lf 140202699612319)) (node (lf 9445872510601273245884) (lf 90169349013516) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 105014166282383) (lf 1008913530995081268) (lf 105014166282383) (lf 105014166282383)) (node (lf 8657575999) (lf 8265105201110486532124) (lf 8657575999) (lf 8657575999)) (node (lf 108203214755541699262988326) (lf 1044933530176258074) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3293453) (lf 7305757407988951777294) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1089541) (lf 3260753) (lf 11007164452) (lf 1089541)) (node (lf 2751766537) (lf 13423050780) (lf 2751766537) (lf 2751766537)) (node (lf 22549364817) (lf 1135006073687605300) (lf 22549364817) (lf 22549364817)) (node (lf 140203773485231) (lf 1112519964609069148) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 43433863667727) (lf 3309953) (lf 8781587017975575740452) (lf 43433863667727)) (node (lf 9002857885867424759972) (lf 138550948364346) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 68725987057749) (lf 963880284305670208) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658034793) (lf 7674737322161552801800) (lf 8658034793) (lf 8658034793))) (node (node (lf 120409073885339) (lf 837761894164414504) (lf 9445732873716808532038) (lf 120409073885339)) (node (lf 11658900736126696767516) (lf 963880281621315608) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 70925010313297) (lf 990890333439754248) (lf 70925010313297) (lf 70925010313297)) (node (lf 2105473) (lf 7674737324360576057356) (lf 2105473) (lf 2105473))) (node (node (lf 123705863954589) (lf 1116998270033264704) (lf 123705863954589) (lf 123705863954589)) (node (lf 581699) (lf 783720904437121064) (lf 581699) (lf 581699)) (node (lf 57731273498665) (lf 12013830180) (lf 57731273498665) (lf 57731273498665)) (node (lf 3277083) (lf 8707754993589701623822) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1543626759) (lf 3375461) (lf 13959954512) (lf 1543626759)) (node (lf 1044936279962452104) (lf 95668786282536) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14765695186) (lf 1008922876307046484) (lf 14765695186) (lf 14765695186)) (node (lf 140753462165712) (lf 76974940848136) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 14161207443) (lf 12886040640) (lf 8560181066288524214332) (lf 14161207443)) (node (lf 2023615) (lf 17047289982) (lf 2023615) (lf 2023615)) (node (lf 139103322218709) (lf 1117009269243183188) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980599003) (lf 9445723832432693313544) (lf 16980599003) (lf 16980599003))) (node (node (lf 6241361933) (lf 107214464712756) (lf 8781713142954398154832) (lf 6241361933)) (node (lf 139101174472861) (lf 6641584557038233780252) (lf 139101174472861) (lf 139101174472861)) (node (lf 1153045214564843680) (lf 936847138179645452) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141304359002305) (lf 9445723834631716569100) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 319523) (lf 1026937276360065108) (lf 319523) (lf 319523)) (node (lf 114912455614601) (lf 9297942731852075089960) (lf 114912455614601) (lf 114912455614601)) (node (lf 16712016073) (lf 1044938479656304700) (lf 16712016073) (lf 16712016073)) (node (lf 3195179) (lf 891800697484918810) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1188963496369373188) (lf 3162479) (lf 1044949473497514064) (lf 1188963496369373188)) (node (lf 385039) (lf 12886310976) (lf 385039) (lf 385039)) (node (lf 8120885333) (lf 9150422825756193669166) (lf 8120885333) (lf 8120885333)) (node (lf 1859763) (lf 84671522357256) (lf 1859763) (lf 1859763))) (node (node (lf 10268893331) (lf 17046790270) (lf 127557308317776) (lf 10268893331)) (node (lf 12416622745) (lf 138553498501216) (lf 12416622745) (lf 12416622745)) (node (lf 53332690001951) (lf 9150548947436481200212) (lf 53332690001951) (lf 53332690001951)) (node (lf 114852675792889672658419772) (lf 720660612170072076) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 990895282853224602) (lf 837765197531136046) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 4228341791) (lf 6862999529118679597084) (lf 4228341791) (lf 4228341791)) (node (lf 13134604255219359170596) (lf 891811142040076302) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3227907) (lf 8781343811501069385742) (lf 3227907) (lf 3227907))) (node (node (lf 99517413531813) (lf 1117018065000661092) (lf 99517413531813) (lf 99517413531813)) (node (lf 1794253) (lf 8265006128515753967656) (lf 1794253) (lf 1794253)) (node (lf 200118431989860) (lf 16577708126) (lf 200118431989860) (lf 200118431989860)) (node (lf 3359031) (lf 114359544709146) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3260743) (lf 8191345245313766752282) (lf 1597573)) (node (lf 11745435815) (lf 117657945423896) (lf 11745435815) (lf 11745435815)) (node (lf 6375989319) (lf 9298185926231953539112) (lf 6375989319) (lf 6375989319)) (node (lf 13503584176538450182190) (lf 1153030368271532102) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 17985282052) (lf 3219847) (lf 127554355527716) (lf 17985282052)) (node (lf 483379) (lf 13423247412) (lf 483379) (lf 483379)) (node (lf 14832853203) (lf 954873084245606452) (lf 14832853203) (lf 14832853203)) (node (lf 16443547861) (lf 103363220307976) (lf 16443547861) (lf 16443547861))) (node (node (lf 32437673631771) (lf 1008913529384468508) (lf 8191291226307494019142) (lf 32437673631771)) (node (lf 1548349) (lf 1008900884732313624) (lf 1548349) (lf 1548349)) (node (lf 1144037465621479582) (lf 806222407751811080) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 115457138711704186634747966) (lf 103363488743436) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 105014032031887) (lf 864793392365174842) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115691421857) (lf 9371954881531346681884) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407277777095) (lf 98417297850404) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244303) (lf 108861181181966) (lf 3244303) (lf 3244303)))) (node (node (node (lf 106501) (lf 3277145) (lf 999889287967916068) (lf 106501)) (node (lf 89464347826474012186542088) (lf 125354795368476) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 123159329734856) (lf 1026922981165400122) (lf 123159329734856) (lf 123159329734856)) (node (lf 17248936173) (lf 1071978769118249054) (lf 17248936173) (lf 17248936173))) (node (node (lf 1216014783430770703) (lf 13087506460) (lf 9445732855025110859812) (lf 1216014783430770703)) (node (lf 466983) (lf 117660629778496) (lf 466983) (lf 466983)) (node (lf 12839492374438441861204) (lf 9298113881832055013440) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445854497302812360888) (lf 8707754990291166740488) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8043492070650799079562) (lf 954870334661230632) (lf 9445795924111591833670) (lf 8043492070650799079562)) (node (lf 106115557187741) (lf 8265096191712208519192) (lf 106115557187741) (lf 106115557187741)) (node (lf 123710025212065) (lf 1071955126732570632) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023808609) (lf 8707754992490189996044) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 106113677893785) (lf 1144019867797536832) (lf 106113677893785) (lf 106113677893785)) (node (lf 1728707) (lf 109962706878504) (lf 1728707) (lf 1728707)) (node (lf 1621361843598295080) (lf 936847139790258212) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3440927) (lf 8191291195521168441358) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9597689991) (lf 3359079) (lf 15839002732) (lf 9597689991)) (node (lf 163834346553378) (lf 13423149096) (lf 163834346553378) (lf 163834346553378)) (node (lf 1761367) (lf 1026943871886327904) (lf 1761367) (lf 1761367)) (node (lf 2056437) (lf 8190984947447971807240) (lf 2056437) (lf 2056437))) (node (node (lf 3557007385) (lf 14228217940) (lf 8191345264005464424508) (lf 3557007385)) (node (lf 9076653869361316282518) (lf 136353669906516) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103053717661) (lf 1026938376207237206) (lf 139103053717661) (lf 139103053717661)) (node (lf 17114816699) (lf 8781713103371979554824) (lf 17114816699) (lf 17114816699))) (node (node (lf 88521223397517) (lf 13423370412) (lf 8781713149551467921500) (lf 88521223397517)) (node (lf 139100905906333) (lf 8264898035527627112476) (lf 139100905906333) (lf 139100905906333)) (node (lf 15772475619) (lf 1044933529236733964) (lf 15772475619) (lf 15772475619)) (node (lf 17249067201) (lf 9445732841830971326476) (lf 17249067201) (lf 17249067201))) (node (node (lf 1017911383462019235) (lf 1008923977362178134) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 114362699792520) (lf 8264952085320225423400) (lf 114362699792520) (lf 114362699792520)) (node (lf 9150634525732254580904) (lf 13288529990) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3326251) (lf 1071944682580066330) (lf 3326251) (lf 3326251)))) (node (node (node (lf 92919001325703) (lf 3285391) (lf 999920074293493852) (lf 92919001325703)) (node (lf 7449468943) (lf 15033794656) (lf 7449468943) (lf 7449468943)) (node (lf 8120885273) (lf 9298023799943902789678) (lf 8120885273) (lf 8120885273)) (node (lf 8389599349) (lf 8707556831907562078216) (lf 8389599349) (lf 8389599349))) (node (node (lf 10671546515) (lf 878307490654584856) (lf 122060555403356) (lf 10671546515)) (node (lf 16711688377) (lf 138553901154406) (lf 16711688377) (lf 16711688377)) (node (lf 69825364451359) (lf 9150593983432754987092) (lf 69825364451359) (lf 69825364451359)) (node (lf 139105067049149) (lf 7674539165976971395084) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1302559) (lf 954858784151855150) (lf 1302559) (lf 1302559)) (node (lf 12953575611) (lf 7084387479601361141788) (lf 12953575611) (lf 12953575611)) (node (lf 134705812644005) (lf 1044933529370951694) (lf 134705812644005) (lf 134705812644005)) (node (lf 3547567) (lf 891800696679612430) (lf 3547567) (lf 3547567))) (node (node (lf 125906229469349) (lf 1135033563021803622) (lf 125906229469349) (lf 125906229469349)) (node (lf 1925315) (lf 954873083440300072) (lf 1925315) (lf 1925315)) (node (lf 16980484331) (lf 16577822828) (lf 16980484331) (lf 16980484331)) (node (lf 3440955) (lf 129752707727386) (lf 3440955) (lf 3440955)))))))
set_option maxRecDepth 524288 in
private def p40457 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf4431d83e704e60a0416f83a50ee20c0c182808b008e40dc952c23923754a8e0359288a54301ac18a841b07f6418494fc199018948b64358873113a214c3d8879724594a76946809ea5371bd40ad92998bf24a5e8bd80a0a52b17e49328846a5270e841d482dea5230fd41fd928f854e0a9401a528da2f617e2945c23d14bd4a2631891c2a50f14cc83f528582220232941c039047a46e218ac417083210741fd8fa521d201ac0628419082e43a420e8fa500d60fec18a80c6a4eb08c414c4315883249d4208841b221a10747d292790a4a416c140838d1bea37dc0c6926b07520c54381816f03a20c1493fc6330ee10c567fd8df504de431c18a830b14e949e693c927ea50314cc7d1527f881e14cc93ec539220d49ee42987e8a4f3103c31f9277883614cc8825275883214cc87f527383321472938c83b109210bc1f484c0a4df49bc938852d0a66456a938d26f2296149c8a9526f8a5e14e429a9142a4db023c0468301022949ae0c9819705bd49a610c9168a4cf00fc051917b0bed49964298872a4c7100428e52618c56101a928c10108d947b6357838b23d91cc63578730a3c70c0c12a4a0b85420bdc15c4a038c12080c13549bf854649424ddca03141626ec39c89be94171d043a38a0a8f371e6c4dbc89d0f0506be4db81af23c627aa92fc2c9058a06c2904d20911dd497629f84e8a4b7013c92cc09f0f22227c3c28076905f20bc1f95257813e495621792538f32203441d525187120c52360c6ad0d81245e185814f122d472635691c8a49f223c3c346c58d5a0bfc2eb86c4a49b1ab4362524592220cac4ac520b8806147c922851a9157482c455524b8f3a492644f886ca32f1ab48cb5247860a465a922c099012e0e0c08281a8a487176491c5241870a1d7c1d8523f81f20452186c29f023e0c3291ec29f061948ee40788ad915a22aa4dbc1af136d48e635683030d7d48de24c8185024948d616a83b0a467070c1d75231913a1ec4917c0d1024948b604e8003024948ae34a91dca4530494913d1810f1d47262ee91c8a44b0414911c44308dd488640e888f0f3d487e425889d1061205640a881711511fc644b87f08ffb22b43fe521d871a0a12788c099012e02547888ef7030a3b9290dc5c70445486617a825491ef235c477874111ed088e11185aca42f0e0490b51e98d5a0c0c8f45217843e0a122eac6ad0baa1afa90ac6ad23d1484e2ec8886a42319c438849ef8d3227ba8fdc09523f5483e17d9207870a0eb28e6c2c1239a1efa780c1591e011fd61c592068eff1dfc3fa520d85420d44179869d0571482e4568890a41323cc3a388d68fa322143e8520781320a8c36f831ca40b0254137809500560064304820d04d1480e3068712a403204c44ac89711290af615082bca3df026415191eea3ff1b4c38751fd85420bcc15c51fb8c1a09ba8fcc609041927be302870e935f1fbc44941af835e27bc3a389ae835f1d143a589ba835706ac16a81aea3ef053477b51f58cde1c327edc30b1fb547ce34e8710a3e31dfc40a51ef86fe0c52432c88510c9221e356869705f21afa3c0c781110e196a3f7c8a50fdd47b636f87308fef1e043fb82c090bf22b442f51eb845618c42d751e98d221afa8f3c67305bd479635082ba940f0a8c35786df0cf50ade15082b685770a8415d4a039406281c39e89b6a3c71d2450151e184da0d341064b238bca17e2145c6d30e5d0a2614482d305152c6e59184811635477e07e8116845f076c11747ad90fe1eb28eec44308b1476e251813e8e2f063c0c5814305460c5c33382de856b0a8415a47138e2e197c3894b5b96b62f741938be698270a8c36c831a8b1b0a8c18a45878d5a304a1d9c6b1044e15842d5411b8b0e19842c6411382360b2408943af87660b141d751d997fa2fdc39f8bf8a3af0c0412a4869809245e23bdc77b10d1475604a82650826012405751d385f609548e8c2d30759473e17f86c4a39b225c3fc43d1877a0f428e5c6ad23930c0c36251c785f60c040e7445d8d6618ac20384490a261b7423682d50e61115e22b866308b92d3e32f867108a9095e11185ae84a7094c1638256969b0c0c3614b4996922d0c5a68475169d471618286c498270c143614c0fa38a304c60c8475181d47168e28c1108ee302a8e2c47b090230225a4cb3d169211dc59f4b3d88f6120459e51c3812e031a8e0c5430a4146fe34986bca37b041428c839108da19c439851bb808246e604f91b7852a46d63c8889f0fc546ce04b80c5018e023c0468105071a0c048ba5179812a45e28d8c89d0fa946be3ca91ad90fe21128d5c77b0fb946a62f484068f97214c3e551a7894a19ea3ebc89f0fad469602d91a384fa02f28d0c0bd22fb45f43eb519f8952101a8cec2372337015403c51998bce09e412d51978d221b0240cc89d1031465644f8784a32717942fb519185821fb445687f6a31f1f5444e878ea31b016c05e518b8496023a3aac3910da61d528c4c0bd07d6096a8c3c78f230b22743cd5183821e0b7a8c0c89d0f6145fe3d9917d913e1e728bdc87310a61e5a8bcc40d015d1f1e44787c6a2ef15bc2fb47558d5e14443aa8730a2eb1ac411182dea2e70e2c36f8318a2e308ac2d8516f8902121c23d916e8b97088c2e583cb0b5945be5a08cf322db03f4236516b80da0f4a8b4c55b0b2907e60f781f90069) (ReplayFast.packedGroup 6 0x21cc89a88531dfa1e5c0504f19a65216648558f1925ca0e6c995842525fe191c9808ec2a65f0fac89e8f41253644b2996d2e52656109497f826f150e191c389532ba2663cec9708ebaa6533a2c2cc90ab012e0fac0cc85432592031406492e5113e013413987850fc60a5c14a83930736073c08493290bf221cc4298797014239647a1823d0c9e3cf2994cf3f1d7e00e403b52ffa5fe3b02993c0970332031401180c90a860fdc204851f071e05ec0a282a326331b7c18b4e8b9d164122750c14725e53a2e75085991d16051c04b9065262f1034979c0ad239b02c4024826a9faf403c32390109e17025c1f592f322453a2e2cc8ea11d164194965906910d621b4212889d113e41bc3d887e31e1605fc98b8fd70c8e0ebc838839b146a2b140b387129e17025c0648273052e0e6c32390709d430fac78590d91e424b8495f85f91d420014435805f113a470c3ea827304b53c2e7859318a1bb191c89f50ab87d6448c94c8f369e33025c1f592c9113e1f8c14b829904e6032c00b802500be42ac118887110e621fc42988090f2e028472c823725be3c62855c5f921553a2e82490dd1d16052c8e65325818a005c05653238612097286ed0dd20914c863b483aea4630fa4918886aa1bb3a2c0bf83e9259643748e652f38bf24bcc4364e8ba642026c05a80970b3241949658e8b10da032444f82730fc60a5c14a839b047a41c4327906aa6434c648248f0b82aa3c2a98fc871066e4c7643f8808a6370c2c19b5319a5964a5c7854e21901a1e622ccc3eb083a16647108fb71f2e17e4435889d0f62107420c8fb31efe06447b6814b083a10647d981911eda05fc98bc3e925014c560848076a1b7053c0504e218b3205fc20c90db0332063486a92d1201221ac44e87b107d23882989c14b024d436e86d9048a6230fa491750db8832436c834530f80be470a986d0dd0bf14c0e3f18296a5af09cc97c829722831f5444e87e0a26b0fa486ed2a910d5210e44f8842a1b71664965886b113a1ec40bf83e9239a388618580d10255387600b802525bd374620d906e8b33107420d841907d60fa496b85991f723edc7d98fbb1f2e4bb439285f91f6221c443f88451efe151428f84a91eda054c29984c29a6708c4045459988364b5c20c80970b32435486e8dd121b641242a28e1c8b33025c20d92d70832415497285991d763b046998ec30a8a1c9470ec51f0a4212940628aff80ce11ba2ccd055012e106c20c85991c3a44d4968886d113e1f8c0648273052a08f432191308b33106c20c92d72606025c21583eb228244fc71087130bf221b4064889f04e6196431886330fc616cc57f8b05052e0a5410c859906e61c8c982c863112e22ba70ec41b20aa025c2a29305018a0324034806704e63874392851f26171484984c4a5260f1acc2374e1d87d60fa470e913d1c324a4c2fc81cf039a21ac436886f0212051c0af889d113e223c80787b10fc61eac068803b01ce0a5c1908128a60b025c20d92c925fe227c39287850a3e12a49828f3f201a00e404f879710a61f7489cd2f9019601343218079047a44e2982d2e11e4d4c0e97e92ff26024bb489992e11e754c0689f92e11e854bfe89e92e11e814bf604b92cf002e031297dc871235a130a97cc3eb04e64bde185825ca5eb127428f52f3913e1f8c14b827301914bc675d8ec11d864bb624e872525d94bbe24e92ed8a7a147a745cf7f1e164b6c74552eb8a6e10da974c53f082205b424e851f09ca13a439492e78d361c3a96dc09525b54b9604b92daa5af0fac96b85f910da227c971c83325b94b8601c92bea5af10747db90d9012e0e6c855906d018a005c967912b0a6e4b5a855c09721b23cfc964889f0fc60a5c14c82730462032c0118017004a017c75f8039046e027c855879710a6202c96f814702b6053c89591db20194b7e19c82a904de081a96ec539086d4b2604b92c925b7017c06252d7a1b2056496b52d9895204fa96bc3e90986211443f8837086d4b563cc880d107610da969c411083a3edc04b80aca1b7437439290daa5a30fac2fc9132a59f104404b92cd82da02b2965c3eb0bf241b2964c79110da0fac2fc8ebf1e7e4b1e01c809ea58b10dc961c299258349ec41c52bf87d64a7295ec6b30d5e148a95dc525062a13a295cc3f7256f1acc357851aa56b0b3c33b85aaa56702743c78791113a227c3d88785024a4a7e0048078862b14e49598315083210747d6910f20c601ac1fd929ea5670c5420b853921e14ac601c8078a55f0abc1065279a0da4a6c78551cd833206847eb4315a39a0c5420b841b083a14941fb8f9f21de1c9428f819920a91ede43f87b6a4ef06640c88f70a39b0c5493b9279083610741f4852507ee47347d58f950e4a147c7be817f03224ab47b551cd87f601ac95780c481eb049c09480f5239a0622957d277062a49e41f4817f033206847ea9047255b053c955c0a10f1e4aa644e87b125030c2c0935277862a106c20e852507ee49dc2088ee71e661c9428f81991e1149de18a841d0a4a0fdc93b92810e4a147c0cc92a78a664162950c7250a3d49e618a927908361074292842b01364a847d5841507ee1c9428d87031efa0e9c0b787712456139a951c2850c754a86292831524f210ac1fb92a10e4a147c28d8199034a069c32186b300d6026c29283f920ba10546d087032546)) (q (ReplayFast.packedGroup 6 0x138c803c51b1dd31acc9114e598be217bc33d4dd1893a385c04a85991ba21bbc72c8167027e006c9694e598b32385c6e886ef0736025472c900c9ba3374497690709cb34b5c0644e1b809a01da70bc59907d6385c774900f083a106c20c8e1b1e764cbc04b90d1267a43540cc90d325ca12a472c8039013e1e5c3c88853113e1f743c29007253644e48065007812e401c97c80cb009a190c9a09128a1ab0fac99f50d383323afa868c6ef0de244aa807d1230dea447270dce171c353ec604b80c89e773edc37a8fb09dd33cfc37a8f389c370fac93c90669c2f166482a8e171c36439420c8f3b22661bbc89b854b1dd2128c97f900901421e3c44e87b107d203447b6c30b02513ba637383e909d2138c0a3816308a2028480790089c371b9c1f4849d0a7e13a4271814702c6114470d8f3721a2401270dc49d083a106c70d8fb71dd23ee47b686ef01423eec3c78ebf113a05fc99a4e1b88360fa470d86ef1e7e4034868c0a1201f00fc068878f0f26227444787b10f563ae270dc19925ca127427783e91c364bc405080390f1e1e4c44e888f0f621eac80792ed21a24042807c3e9201e43460688eb982520ca40764e179d724154872853f07ee0fec20e841b1c2e3edc89e8199215f03247cbc6330a3d385e20e8f9f0b321bbc20d83f703324b9470d81551c2d3b0600b80251f2d386e7a18ebf1e81385e20d84ef0b321bbc0cc92f107f60fac050879710a621cc3f485f70ace385c14b829904e608c411b80cb002e00947cb8ec125da42ba70bc0a10f22227c3c2878f113a1ec43cc880d107606642cc86ef09de0fec3738399064a0e5470d80cb009a385c97690f09f2f09bc1054e178072385c11980789c3702843cb88530fba0fac139825c9c2f106c20e83f707d2385c70d80f5201e10dc0b192ba9e433eec29e92ed0e4a138c912851a9d73439420c90e89a6709e414b459987d60fa42cc8d331d723e5c86c90d1084e435489a8f21081a41249a490d308a64b6494a84c4a5b302540a3814d015a3fac00d819125b14cce43585f89faf127497691ff0a3d3dfe2048f0b8a9210fa75ccf7f1d724d1c6998f9f269610342148f0b0c8e1c4c543809507d609ac02480ad028e057c7eb85f9201a44fc99b839b25913f5e214886d113e1f8c13b829707364ccc7eb4f0b87d60fa489e912d0bf20564785534b881a4d2604a816d25e5465603c919510d94d1e2cc90e4a68308f403c52a18062101a855c15f0952050205bc0b7052d3afe2a292a09d733dfc699859921563ae4214842721de4d0475f53458e56147a9a1c0470222091c0494ebf84de3afc46388c9150e29dc39b87130812152421f8a7f0d8a2a1439f8a890da649841c2849d0e614d062cc8d3321563ae4213839b1d7d4cfe899929b224d4cf61f58f43227e4a6c8974ebf84de231c4648a871d7e191c89b871304ee12742048a71267718b42034ebf851209dc5384eb99f6e44d47744e5987d6396475f929b1d7142ae79b815521554ce636c8316a5970f0433d50ad808a02b2760cec1046e42b27bfcd330b3241947bf92cb085221b4837889f0fc6191c838839b04ee0a5a99bc2771f6d3aee0af8ebb01594cd63d89310a6670fac89f93319d423a2c2fc4807913e201a996cbf106422f8a995c03b00f526de03d89b70fa94bde17e83aaa5930c2c75083370faa2274402522d8a56130a78cc3e924593a861f592f69d1746c44354d33812e166478c8d3321a210347508d331d163c6486c83eb259205fc0c68feb26534c44968c7bb0bf2203443a52c987d60fa497e90d321bb17e4785c87110fe21149804d339d163c6404b85991a66051c98b8f0b031a052c8024f0b828e025c97e80c5223a008c00b8153015a401475dc3f7027d34ce2cc8f191d160fac785817f033206349648d3325a217e4212900d227a4c443d8889d0fc24a7c86e4d339d163c642cc8f0b02fe06640c692c9081a025c436889f0fc64a7c75d805f008a470c0568273036634cc14a529f881a025c39b839b052e09cc0638017259e02b438981b515893aee435889d0f623aec21293111fad3aee436889f0f0a21ac44e87b107d2402475d9329024a000c94f52c987d60fa4891930d20093c2e2cc8f191d16025c1f583e925b64bf406280c9002e01341398f0b081a02b40af92c90bf2403406892f90fba0c2c42987b902514b261f4886d10e2227c43f87e3108a0a5c1cd92c90a4a1534261912ea59321b444f87e3052e0e4c0e7810925914ca675d9137047a193c89852c987d221b4438889f10fe1e1442292c91d724c0622984c4a59300ec03b4f0ba5fa4b6c1f583e922463c2c75b911d0bf20e4c435886f10e22274447887f0f621eac42284c30a4a07340e7815f02124014068803b02520c840734f199e3243647909135807e4afa78cce8b0b323c640a39301226a4b240c692ff084a4ca499581551df94cae04b83eb029e3cfc2fc886b10da227444f86470c8a1f543f18f431e7a4be41cd80c70532017c11e8e58a6533d040a7900ea5ff3cec0a79008a5933a2c2cc8f19226a051c980809725924cb4064889f0a9209cc3f192ff039944d679b9135029e4b940c69004a603025c0cc92c925ca227c3f191350a8603240e6827325ff0e4c14b5135a2463cdc9708eb69e333a2c1f583e91e3205fc0c691350bf23cfc955900ca26b) (q (ReplayFast.packedGroup 6 0x280e1f5914f2286387480a4395816e105c92e80f5084238a41ca8a028e471c8c8a386f11565280e05b8417012e03d492e80c5002e008c75d80c904e64bf41f582970fc6227c4368a030e4617e2501d34706164062391c6ef0dea1c8c8a54395812e03d492e80c5002e008c75d80c9050602dc20b8421083e0e6c1ca8ab28e47025c06280670a8a1c9498590d2872b0e541cd858d04e60fac3918a030bf12ace04b80c500ce38ac8ac85450e4a434c2908ab1894a11ba501c39b10d621b444e889f0faa1f8c14a823d1d42405c80e4723864a0cbc53a8a9b04d618cc31881f714062ae45598a5b15621aa439185b704324c148b44863912e218a714c097018a005c0118ebb019209cc97e83eb22ae452480d8e1d8dea4cc207ad25d016e107c20b80f502fe06640c690151e8e053c3eec3e9255503d605b925d1d82107c20b92e501ea1fa43ee81551cb51fa60aa81591e891f763ee87e902aa3d1a3f4ce29093a4bb470e87e89c5305547a54e1d87d61bbc2fc92e110ea38743f5c80d0fd538960e681c905fa0eb270ec147012e0a5c13980cb004604fc0a58efe8fd305547a747dda5ca0e6c3ee8e5b1d8e3b3c0ad92ed1d891f76198839b0fd21f7470e92e102b6451a70ecf451e9e054c86984a91dfd1fa67a392e1229d1f769768f4f25c2456207ad25d25ca02dc20b8ec1083e0fac07a8e5b1d8e3b2c3ee929b1d891f7697283eb25da3b3c1ccc6ef253103d607a80b7082e497420f8e1d0732450c7a3914f0dea4b821ccc0b724ba03d470e84171d82025c1cc91471e9602843cb88530fd2202c14b829904e608c411b80cb216a005c01292df0de245521ccc0b724ba03d470e84171d82025c1f58399082e0fac1f486ef0dea3d148a580a121a61e5c3c784a910a6227480993370fba1ec498d4e1d882e3b0420f8e1d1e8e453c97080a10dde1e5c8a988530fd20a6411e86432299387620b8ec125da43e420b809707d64b641ccd2e10bf221b4438889f10fe1f8c4048297053209cc11882370196387478d40f5a4ba4b9405b84171d82025c1f5934f01ea396c762929b1d9503d605b925d012e3b0420b92e5269e107c1f5932f016e497404b8ec1082e4b949a7839507320e6c211841f07d245549a88e251c523d2c8ac803921a60284254878f0f22406444e889f06161ec43c280f50466466a9a8c0b7082e4b847945155882e4d4c37a8f4b22b200e405087910c86227c9a89154a6a7105c7a2914b007202843c88643113e45149a8c78526994d3e1cd841f082e4d3c76392ed1d9d4d3e1cd8393083e105c9a78f47229e454c97080390a96028437383250f1e1e4c44e888f0f621eac9a8901502c6128c27391db03961144066810901d14d461f49070a69f0e6c20b92ed21f93b0621084171e9a05541f584170842455c7a6841f22a206649728ecd0072027c3cb885310e617dc2b38793111e1eac3c7889d0f621fa4970929b2292025c9a78297053209cc118823701963b0485b534f883e108420b91510a7e0fa41c98325065e41c480d816323b6072c066810901cd4ca63739328a5f74bec2fc534d847a466a9a4c41721852226444865aa6374c6c094534787d609cc14b87e30fae097299fc30b1cf14cf61188292a02f190c80b53378616404a99ac02504154cbe8a18f472536453a98dc00f04bd4bfe316930ea5f309cc0bf8fb0a5e3139434d8fd69cb3059c5c689190286139420380d90d36396296cc4170dde43f296bc0cb004e4982969c6ef0bf221cc429879722654aee3739295a6221ec444e8805263549e62b385f6a4bb02dc20b9056a44b21fc3c44e178a92102424e8e1709c5488e22984c0a39b03e4936513f804e101a89ec4c12273210c419513590da227c41950d5a5da069486a40b7816e4302899c1550141448e1d582d5022d43463c2900f913e1ea23c3c88f0f0e01f205bc0b721d9403602680788b3304240e740b78b3202dc37a90e69af30b541d540b7a1da16646bc80b70dde43c432390ef084a43a205bcd7908121664373853b093a13a480780b702da448c8364fb78e4a146c79fc6b3244902de80785990dce35e429d8409093a138c22884e922463edc8368f3f028e02843c7889d0f621e5c42987e902c6403401f80d12622434405b512d8a361acc895c10508dd449e11e92b2a2471bbc878864721de10a47cf50d1864a0cbc86880ed21b3223c3d550d187d21e4c3da80a11dfa41c60688128a01f35e429d849d0b321b9c204900f09c541a610f8286a01f385c82a4fb9847a3cee086807d807601f257fc09715fd385e04b849d0a76066457fd2bd0a3a03142218afe9c1b0a8c18b4d798b321b9c70b8d792246403c3778e0d223e109c7d790651c2b104404a816d1f713836892853d08221274274816d20c935e670b8599083a106c20c8d791e7641c483490d1012a1b9c0cc80c9018a01a40338e0d0dea3854709913d21b244fa706c1991c163834896912f21b34a4c14185450e4a1dc40e7830505bd41c689386f5226541a62cc8d7920da1bd48334d798832107470b80950b321b9c2088d7902da3c847d98fb9a39a4b3a790c49d24b935e620c8d7920d1374602f8045011d35e670b8411083610742cc86e7093a37447db8d791f721bbc7904dd18836385c2cc86e71ba2069483886ef20d941c6208906f20e2435624e853d0e4a) (ReplayFast.packedGroup 6 0x3d7c8b1902d0072449a772d2c91e053b7e70a80970192454c13982830c6609bc71284d31dc23b7c76d4ee187361bbc6248c6b18c60eb439f82ff18cd3b7e7af928322c53aee01c92b28f5303d41cc80970a86066406480c500ce1ea485786331c6f129498391c09567309460d873f18511ea607a83990a862acc04b8199018a005c0118ebb072a019c034804d01924b9405b84210f521c4c22b8e3722be459c3788d018a6a114c6804e37a20a3f1c29a911a8f5303d41cc8543016e10843278e3722be392476f8e4b2062459494980d1007608f40e7810900f61e1444f87a91dab114c0744e3781ea0e642a18273016e10841f58e370dea17e4436889f0fc60a5c07a83990a860e4c76a4e379c6a38dc9498ed5839e045c70bc2c5050d2ace07a8399156635a62a180970332032414186471c4a0e5485784a902f52ace04b83990332032413992e5016e10846b48ab31ec2459c76f839b0072027c8da8296956735a407a8399072a066497280b708422acc70b8fc70a6a3d8c9708ee09c2f3d549708ed49ad303d41cc819925ca150c3278d6907c610fa6b4c1990a860fdc28f875f264e07321cac097033203242a1849d1c2e147c95e90af071e0e52391c6ef0dea456a237d3110dde4b421ccc0b7073211ba18cc2a307120c62237c41f20b50e6607a80b70842108c1cc81470e4614ec6b4846f1ce3103404a92f288df051c7388ee5013212a40d092bd027e050401182a701b20354065846f0506148c39483168e471c8c6b48ef702b23e0a772cf8302b63b9277bc147012e3bdc98b8e709def12a40d08097027e050428f9345054e4c62738ce7102b6054c77b4e719e1e053c7ec4d69828e35a47388f89012a10340d093249ce342140a98fde9ad342140ad8f128e47051c204849d09d2139434d87231fae3edc38786670ce21ca47384ab98e52401a391cf8902aa3c4c39181a102963f7a1ccc3991ad22ae405b84231f0e3e0c7e390910a6a3e2a848c64701e939c6895851a873335a407a8ab91ce20e627e3c3eb07d21bd497d4e718c8e1c4c1d78e712122420c1cd86f11f8d39c629283eb07d239c42fc887110fe2114261908707363f1a7eec30b1551396604a8fdc873303d455c83991ad2191c38983af1cb20e6c8a390830de214d466351478736191c1d78e7115893f7606490af018a18cc2528067260e148272cc647012a0fac1f4908721221bd42fc886b113a1ec43ea8e5902fe06849408fe09cb30324857827309523a847f04e538cde17c42d6863a9ad3394c07a853b093a0e642068095157202dc21183eb1f0e359c6b48fdd075e3e2c1cd86ef0bf221c443f8809066e0c241858e591ec93f7629d849d081a0fac976872502fe146c0828ee909c6139437381670bf248c47b24e5381ea0e6455c8e531fb9405e5638ac10e7e2b0a7eec095093a14ec20690af034a06840bf864721223f741cd91472622031c3d88027113a4984402851b1dd20c2c27186e7066d394e55c8399012a127407a853b081a42bc0d2864707d6418c1cd86ef0bf221b4438889f10fe1f8c40483390552451c0638017004a009c8bc840724c209ac2f8851b1dd2138c4f7927504190e6672983991572405c07a5153812e031406480272675405e8418647075e1c4c848839b0de2405a86ac2a30631394e729817f01ea14ec2048399157202dc2118f8703423f74323909107364aec70e4e5381ea14ec24e840907322ae405b851f1ca6108c7d4501d8dde1bd47e64f15a1aa101a70ec49d1c39394e04b863325ad0e6655c80f5016e108c1f58399203a394c0bf81a102f2191c1d787131ce22e342fc839b1fc23c6478a501d87d63b9494d8f829ca74b9432383eb203a3a3494d8e52a03b0ebc3898e7125c23c541cd901784de3122738c6ef0dea421a1cccab901ea02dc21183eb073239c477292990dde191c7c54e7182fe14ec24e840907d6025c0d081a5203a405c2fc8e7100be031c8a3c6330c5a146c20390dd8d6643561df846e9ce3394c78c8e70a02f14ec24e8409202d40761f583e9203a17e4970886b25523bda80ec6e721aa40721ccc53b093a108c1f592ed0a3e437477283991f15437620483eb25ca437472983991d29437604b83af203a4b8478a839b04de256c930501d8dde418a80bc6e71c393f1e21e8cbc9f87001412d4ec19e3217e2715c2c7050d38a60868055047a4caa70ec17309d12ae605b842120c12ace37786f522c11c8e04a849d257a14ec28f840901922bfc1c784e3072b1d4c14540f5816e4d2492e80b70846107c20b80f51f7e3f0c1ca81911ede052c39147dd88de1ca428d4723882e108c20f8fbf03223dbc0bf83eb07d21f743918fbc8fbb105c211841f1f7e1f740c88f6f02fe0fac208816d26523c823eec1911ede05fc3ee8eea872b02dc2108423082e03d47e2841f1f7e49741ca81551dd6280c0ac8fbc872b02dc211841701ea3f0c2108fc5083e3efc92e83eb07d20e547758a031f7a1bd486e4a03a5da4ba21cac3eb072a4a6c7de439587d64bb41cc8fc681eb497405b841f082e03d450183950332063480a8e1502a6450a501d25d01ea02dc20f841707d60fa41ca817f033206348a790151c2a450c391c6f526190e5692e80f5012e02dc210841f082e0fac97e92e5018a0324011801704e63aec7148a030e460e5476593311cf1)))) (q (q (ReplayFast.packedGroup 6 0xef41e943cd877a0f32065c09701953bde1de916a8e5b1abc396431d85460c7218dc2a306351cd635787348e5f1abc397413f813204fa227c3bf089d02c604a80b08167025405940ab812a02aa361c6ad0d851afe35686be8d7b1ab435e47338d5e1cca06dc2a701b50ae615082b88b5b1ac42d64ef58d6245c22d8c6b10b6116a635885a88b571ac42d545af8d6216ba1e7c3bd079d15961e0856483bf0a940ef45cb8d66172a062c097018902be04a80ae815b02540564ef38d6645b2235c6b308d511ce359847288db1acc23644718d6611c2336c66d25693b8e31185071dc321f4427c87f109d3b060a480d12452028a75cc10d0072496a738c7910f0921ce25088729cb311841f983c7104e227c40d488190a6220271bc5e524cd38a638d86229c3b127429f92728f23227c3c8809e9c2b018403182de9bab025420892cc9ba7178c31140938076024a55cc095082205b48564ab1821a20ec03b878d901a1e323ccc799101a20ec2184249813a1e4444f87850127043403b40918122005c049421184920b7a104c211003a0822063c09700d20a040634873893e19ea422c00f0251093612682de8f131e2403b47b384ba1ea68d587b8872b227c3d9431785f60eaa064d225108902de05b8423062e3e5418b80f5016e108420f80c9028e0e548708e711e4a1ea4439815721bd21ce20481491fde063425191528f53107c82643958192051c18b80f5016e10843d48e71028e280c82988730729280e04b84a903423852439c409093a14ec272864709d21a6c8a9870f034a2ae21cacf07209605447e940c9862e02dc06483948f6308f403e446f8f0a0e6644f8790872b107c86340c9812e0c5c07a80b707320e542a1819901920314857863300ce38da1cac0f5016e0c5c1ca846f20a210f41cc86470e261ec2436cdd31baa0b7a3d8c7d515a911be07a80b7062e11bc1ca83991ce239640d08176872b03d4237840d062e02dc24e853b072a21cc738864522a6059c0bf81a51406146c77484e30dce3ae482883eb0bf221ac436889d113e1ec43c28ab11c52387275cc6b3081a025c987862d1e293a861df84069c3b4c4473a4d698076466a558d3111fe1280e206809724c218cc01380c690e70c5c1cc80b688df0c5c07a80b708de35a41cc446f862e3c1c18b9051016e03d418b846f0732191c1f580a10f2e214c43987d50bf11f7601c934c8fab431437690ce88df0c5c07a83950faa11bc82847d581ea0e5418b8f0688df127404b80f50a7602dc18b83950732102485781a107d638743739298873310848664317816e0c5c1cc841f08463e921ccc0f508de051c73883988e4705640a58f70873311bc0a38317073203d405b842108461c8c3ea815902aa3bb23eac543081212743ea8f2109ca191c0ca87dc90130a8c8b9472382aa3bca237c317016e108c7d480f5016e108c2108399062e3eac2378543081a191c1f5880902fe065439185f910d622743d88a031d724c4493b4a03812a12740b680ad09ca007c77492610a351c8e80e816d0e452026323809508460fac501901d0bf221c443f8809108a2ac41cd833706123ae48558ea09d730fac211901d0bf221c443f88451dee2ac2750c30b1ee12ac61f493011f991eae24e84e488df0c5c05b84231f523a8405b8423084203d41cc83171f5611bc3d547238dce3c8480e446f832205fc1f587231dea11bc771472387d63ae45588543203a12743914eb987d6102480e8ab18bf23c647b547ab8a861eac71282d505ae1cac9a28ab123811eae21187ab1f463bdc7d64ea1816e108c21080f5062e191c7d547dd8d361c3c33386710fb91f562a18409093a4bc479047ab8a860fac1f48409093a058c3918ef51dc61bbc06885f910d622743d88f6c8e470fac1f480a10f2e1e3c3c98853113a223c43987b10f5617e437386ef09c63de422880d1007e3ae218bc39901ea02dc210841f0e46051c3d48ea11d8239c418b818d0faa3d6c0a790288fab063404b87d5018e017c770814b1e053b860a78e7b205a1bbc97047d5831a09cc0aa83eb1ebe3c0c3779330862f051c04b80c9018a0a0c0118e250a921f5409e813f054612b418b4ec1828e025c0aa8f5d081a02b400b814b018a06348154ea18c8e443270ac13f004603123eac7d51ea2054c78147d5829e056c80f47a9812e150c0cc92e5019207240e6838105fa38943af91df23811c8e07a8399016e1ea4391841f22151c8e20f8421221a38541f58ec11ce2057c32387230bf221ac436889d113e1ec43ea87e31d42017c96d8045261e05fc0d982731dc2022c1cd933c9d4319143238e7102be025c75080c902fe4a7c7704ee58dba1cc2770d31120593a861398ee107360a4c772823d1d4239ea772cea1204d3b86750902c9d83107c210910d1c2a025c772805f25ca031c0bf8197031a09bc32387130c663b043778ee1036e2dc2760c3eb22b63d7c81686f51d813c4e37a85f89dcb107c210910d1c2a191c7728ed11dee3b6a772c41f1dca3d447af8ef78a6a3f1a772c3eb25c24a6c377915a9c2b38548854edf807208f404f91b5053138563238e15012e0fac76f805f25ca031c0bf818d04e6443c1cd86ef0bf23b9478c8ffa9dbf152420486450c8e38541f58edf02fe063477b8e5f1db639ec3778ec09def3bdc1cd86ef25c24a547814ef787d2) (q (ReplayFast.packedGroup 6 0x435636c90d4a7a7179441787bb0fbe4f4a9a8c42126a106960d280c4a7cf0e543eb93d3a7a604929f2c5e5238a17da9f1c5e50ff14f8602d84230175209e40e8826a7bf179441253dda5b60e3498753db834e4b6a9ecc27d017d4f5e13b93d58bca096a9c3c143270e04fa446c06511194f1602293c4a7a7003c12d51a38852468a9e8c41127894f3e17386a6a79b0b64143539fa73e3d6a9e4d3c901d14f2e27484e50d361b5433d53c9801201da9e3c6df07161cba8d0d1a122e54f160b380aca787068496d53c1907e207a9dfc06f0b560f323c4c0e90f5a1e229dec0d11da94eee92493b2a62f0e5498b51cda39a02329dcc81d0f694ede113856103bd22361e7888d07a14ed60828470a767178c2fb424d848a09329d8d3ab09814ebe24c93ad884a1fe29d5c7af10914ea6140828305bd4e9e2259306a74b05fc06253a3801203a29d0c27323854e7e0cf840702861b84706539d893a138a9cdc465089d4e660fa80348cb748f4401865aa72f0b140d65395893204928abc42122ad4e4e012820ca72345f405f538f877a46a29c6c06f05bd4e2e0898a0ea30f02ec8c3809ca71317a48cfc099233d4e1e1c48816a70b08ec8cd53838a5612fa9c0c27703aa46229bfc045015903760ea81e501ba1dda9bec41304ca0124059537b813a1eb43ca5379a1b21ed29a6c69726994dde0c28888a4ef011c93b53758d2e0ae29b9c46126c94dc617d8250a6df109c0c280bea6db0664972536b818e4da693592e4a6cf152c2745365884216441e25363832204fa9b0c0d1029248da9afc2070416160415c535d84ee3e1c3ce935b8732459a9acc461078d45ce2f381d522e54d5e2f392c71c4220ba9aac15726094d4e439867b0bda101a9a8c5e710494d3e1188078a64b109c992534d85f21b029a4c25314bd4d1e017820aa67b0be415c533b846e11be963846f25611e4601c87910f394ce696892c6a66f09e49415331895619ea997c86110b215d2750c7050df621cc750867aa6571e3c8b35327870e205a3eed3270fb948be0a4922ea6530154124c03902ae0922993c46f258d4c960c280baa633227c3c75317909a1412988c46115954c36310887910f61f5c40e91992617002c1e448a38f2e1e3c8d5918511454c1602081d501464c068c79198a5f722743ce839901414bce11b810d00f54bc617a92e98d460ae296fc78f014521961c586df0e690b0643282c0a5b309cc14a52d7818a019c16f52d18f264b369278f3aa593110c23652bd808a02ba856c42921594aee24c92b5905e1eec09252b38d46282a8c1c11123054aae2348106a41f124490752a99c42027294fc505109e207a94ac69b0e214a0640c8782a4ef092c0455275888e036a939c065011949a68d5825aa4bb1c9428d525181a2053409252478dc60c62081c0ff020600d2918d185017548a60b684110161489637685faa437075412d520f8a4e13028f5c7730f0601e28efc0650069476e37685f88b330e4c2cc50df84ee437c3ce80bca1bf1f5c2f2827721be20923bec5e503aa1df441751cf84ee46847f751c58ff221aa8dfc017018946ce8d9825aa37b385404551b38fbe20ba414c721105222ba2bcc1dd0af146363389306a2e709fc12d51718f1e02828b6c277017145ae0ed8034a2d312a475f5161a30212548b08124a2cf055c05051658ef222ba8b1d181092a04a48b0c0110ff1457e22984c6a2b3125483851578b220f228aac8811041451e0278076a25700e404e512788c222da870c4991111437e009825a8b37013c05d45798af2166c2b250ad809e468a855c8150df1424603580caa0a346148035031873240a601f809ea03b027c00080bca00f09dc05f4fef8bca3f7e13b825c9faf1b7c1c58e0c9f6f09f47c34f8b830a48dc00480ba9d83178c13e86229ca714fc97a4b3d8b3e0f4245bc05b078d22d603580c4914b013c3c791850179228e05e800b04b5227e8c2889d84ee3e1a44bc04f111f09dc05e471781321c5a446c05f2365222e3338e52911300fc7604885882e10c242dc6ab24d121562438b3c8d771aac8b445978d56165a2cac6ab0b291a9e35386ba8e431aa4390471f8d521c7a1e2c3b707890f261db83c8855b0a7415643c7876e0f1a40bc2a32671200e40b88028fa7205c3e947c1902e1f02414c89710511de644b8778901b225c42d477d901a1df23efc80d0fbd1f3640687cc8f7720343dd47af901a1eba3d2c80d0f49209644f88248eeb227c3ba47c5913e1f123dec8550f792176442885c90ff22944444877914a228a42cc8a510b1214e42988b69017214c405484b90fe22d241fc87f107d1dde4478776907b223c41e481d911e20723fcc89d0ff11dce44e8772905b227443b482b913a212a32dc88d0cb520a6445865a87e720ac1f9482790520fca412c82707e51fee41683f28ff320941f942c18ff60b023bcc7f9058100563bc80148eeb1dd400a477d8efa00523bbc77700291dce3b980148357026404b81aa9f13057c05683f7027d3e1e211918c9ee31ab492346c58eda1b12111c6b104453db6358921a9ec7112c928428b8d5e0a2a2eac3030ba93d8635891ea9ebf1d7c9074f5b8132476a792c6af23793c6635691c49e2b1ab48df4f038d5a473a5a6c6ad1699095e3588256828302640a0413d813204f20a1c0990285051604c814487a7) (ReplayFast.packedGroup 6 0x104aabc41d27ff4ffc218555582fe042429281ceaaa7107402784312aa3503c03c554f8862503c958554d8082027aaa5d1c31f5155262c883dd15a14a060229178a33701548cd928122ad551e13e91b7a36e028219bc6f1066d551624a888887df0fb400883ef2a820c2caa1c7b92356097aaa0c30b02a604a29e2c411278954fe06a818b027d54f60b580aaaa7701ac59e55398482076c103553782a204928d7c4c3235e0282a9ac5810af619eaa2cc04f083a09dca2c84329dc703148e1817f04e63b8a283c8391062220441585070a0605fc22f80cb07a609cc2c78624aa6706dc45a55318b1e1c6431244358a5210d218ac431062a10daa97c3a70cad54b620d8419221954ae17b8116aa530864a93c55b0b2d549620d8432a543026425683132541512e211944aaa47102c385854902de184c27485810af621caa90c8af0e41547e2f2830b07e61fec3db91ab0252003ca40551d8826099c05851cd80be4734972551b80aa118494f83c6824f46048d8812725f20962a8cc5e5293b10cc89a85f6a89720648c2805b116e02ec22f949c8d77512c35d5517881e10042ff84eaaa2b01541e455138a7610faa88c4432a1f041423652a9881a5222936c08d079e03f4936484989864aa4424550d833222d2a85c40d26fd4e36036938ca883059ca205509884a1c6c30e550781f21472a82c4811971540ea0d8432aa0331842428c56a9ff20dc2175255a4aa0272a7ec3bd080d53ee03583cea9f303f498352a1a542050aa7bca43147211dc51d543d809e1074a1e8076a727005c9c9525980724962a7aca43090228f2a79c02f041953c69c9808aa9df176c12954ed884622da9b4c6650cba4da2a75ca0f1462038c51c54e9883a10ba3c3c7870f25539e0c2859aa9cb055405154e388c23342a70c51129bf0e4439954dd9f1e3ea42b78fa6986b10440b880b2986711b442a4b6d986630d45b4832116d9536e01f803b1ca930d66198323064e30d2918c04f246201e2a5ec0d1007e52f40944c378542536ca6e8c3706562da2619cb6b18660cb461c54dda9b60ca41938b70a9b70a8c1508c4118660ccc5b554cd85460a84a6654d982de0d9aa6bd4d7189230dc1908c40a9af535c61c83291869535e192832f1865535607d80f70069534e20e80bca9a335ac0278d26a99f05bc38184e6a99b05bc1d3870306c9532e0fb86a4a99320c421854c78ade3cba7c5d181230a109c7c554c584720aac0f654c380b6516aa60c20d0cc20ae2a5fc5a507a5337e230856f19bd52f63db8795014552ee35886af0c7552e635182ba99bb29fc53e847b150902e602780b896733374a5c8b3908f62ceaa5cc47f08fa339266eccdd166e121c67054b78ade300aa5ac05b0846030277bc5a51ded52ce2968435883210d2a58c41d08614f3e34293ce8eff1dfc45454af8ffa2282a56c04f00f152ae03683d0a06340c43f154a9809e516aa53c14b218517262e486c299ef15bc6db4cf1a6de2d268bf923690ab2d2442a8cf108fa11e467f4cf199ee120c6824855890a215423f8cf0a94b114ca4c54a38bc6106c3fc54a182fe117c2845419a83210caa4fc1a125c952760bf851ca937054424a8124a933055c8b391af0981525e419843089db124420c882489cf139c1fb84eca92b0e341435493881a02b2a48c533085d523e230852719e1523600d80aca51b4a34051548b82c63d6a928c49524a1483e229920ea9130f5c21f54878e362e7aa42c18d0189520e0c692e4a903179412f535b885e4d6c419547f80aa0f1aa3ec2190b6e08faa3dc207041617344434b4d8bba2d32a3cc63128ef08ac2d554758952050236bc035251e089416f46d58daa1b5c203471f86f61c7aa39c5b50d7551c600b8025041d51be14181971f6151b613c825ca8d70f640328b3ca8d310440b684e4a80b01042b79404a8cf1b4491e546580d6470aa31d0590dda417aa30c753071e18cc145545f8e7a51761b9839c99db49843974ceb8cba19ac22c4ce98d3a282a603c12f063130166748c07180a16d46014ce999d616ec2dc8ce899d733b42db8ceaa8b710742189459a83602f2a2bc6d30e6148b6248922ca8ab12742035453883610c2a0ac3b7282951468ab940b1109513e1c88734a89b14dc216543582be50d2999c7f92665498e931851b07221cbaa25c1d70436096aa24c7d10fe5511e0cc81cea88b127428e544382c6510625184e48f9f21643e7543f8a7a4972938ce2124e150f6a07842ea8770c24a1cc4a3028550de37384e8a86b06440e45433a49e024a918d2310f0550c63eb83990bca2094050809f0242001412f542f87e650b68d684bea6c712a49b1542ba41a0822a14c1990189509e33a85f2a84b09cc7d8541d87325074419842ea83b01543c787931032493ca0e542383aa1dd2558c03b15615086068941f821a03a2a0ec07708fa0f1aa0dc7a5107550663fc88308efb034424a877ca82f17942b785f7281a1f363e68874a82b455c2f18826a82720c42165411807a4e14442940f8f1a20eaa06c1d503d1502e40e8834a81317dca03d135110950162fb917b013d500e01c9401910a4ffe929809ea7fb125441252bb81a24aea9fdc1990a3d4fe621893f7a06220ca9fac295017e4fce8c287e0a7e314f427453ef84ee46148d891a327db002c9ea53eb85ee04529f4c27927a5))) (q (ReplayFast.packedGroup 6 0x19ea644d59508121914327911722324abc7d4804f04fa10a4acc839b2196417c2a4816f0512179cab487190e361cf43a1910b1912127428d870923ba13920e5c49d03954abe95790cb0c8a445caca80a91e6200e404f95990f2e1e4c1c991ab249e417c8cc816f0a92002c98a52afa55e193c88c878b07364e8414b52afab2a10246fe8dff002e0094034959f219656641c9905f02de152421f81cd2a96173c2ed92af24d5568e11b8298ab331e2cacc559f8c9e44643c595a6ab2b1e2cacf90cb2b2a568c888864f2232569e1cd9598ab2b02a47989103258e0e644198793249e00e487c843522165654888823d250609cc958955320be01347d495a58332032aacac0a91e624b1c1cc883321f25654a299116ab3f02a4798910322ce1e3c8c2959f1f5242b488b95a32222191432190f92232107429b935aab47440c0548f3122ce1e4c9278fb8ab43129428d559f81523cc48b38793249e567c7dc9110ab3f02a47989167073220ccaca91172b3e3ffcad0802300d2417c0c68161027a3ec41878286ab4303140c6905eab3f02a479891670f1e4604928849502fe03140548f3100d643b41db842126ad5656322864321f2564e96e911881a7034c0798124a99301ac01a478b8fc60e6405492c71e61072e29d851e8153417c0e58fff01523ea40af878b2926012485082372992445c785d0ad04fa3c2aa64d0a1046e552c039864526911e2e3c590f8912f10740278897111d1e2e0548fa9083a013c44780a91f52107444b41cb81523ea40e590f9083a1e2c44bd18529911e2e0548fa9039643e420e8896839702a47d481cb219600ec0279593215a445c3238645223244441cd823d00f21e2c93d9598ab27013ca73d4330f3d516621394e6a2db09dc8acc88f1e174fcc14a41cb81523ea40e5910320be10440b88f0b02fe06148858f210e1214fc24e84e523ba1472785c0a91f52072c881905f082205c4807954b1e1645642cd4f0b8822107478590f8a2b300ec3cf924f01523ea402781cb220610440b8900f25e64282807c0492b29072e0548fa922da564c027888f20be45b41d380a91f52567c02795a1201e05fc0c28109221615140e5500f829a034401d879d0f3e403c1ca924f01ce456403a82a9061208dc1b08261214145b60a6911920be02a47d4959f22da061488585352b46516487c55a38a8628f28b6c0a91f525684027916cab431e741ca9250ab2710a420e91170c8e43e2054c0a920bd56360248261015d02a6ac68147015205b40af816b2a66440c7ff90cb21da1254068830b2a821ee43db91ab101620dca368337222e4464323888521f1563682f9593220656340249493015a02ac87c82612196056418a883310620e540938fff1f13063406280231f11049e24a830b2a82003c0935593a59e0124ac9559b87fe18eaacac261016502a6acd9593009202a405595952196567e0b5905eab3b01a41435595ab260124acd840d21f202a405584112206565482f40a98822440c20690f907ee098405490cb2b3a3ffc1858153146628f4404858d0a520e2428f910aab3b280c885852902b228f2acdd593009202bc0568261028e432c82f92cf02be440c7ff849501a20c2caa087b92356202ca369117066e4464323959521f10cde1cd8336a8db179ca36559985320a5c11e82792222191488b5597809a4e82acac14702be3ffc24a80d1061604a43db8837086a2214885950d21d9564eaa590a1046e01cc0868a1b2b0a297aac8d40f086d554602a9550ab1f01ac45a83cf02fe117c282558da206552c850823700e6115c0868453166a2ffcac2c301022e0b64127557f8a8610faaa5d0a1007a08dcabf954b21f256147d4852d2216417ca86942921da0134aa8d5511109562e3b481d0ab0b00f411b9552aa9755fc03994ef21425614798803d046e027c8dd879304e6493c03c804d009e552aac2d58520bd561e88192511ffd5616086823700e6561cac28fa90a4a562c88c864f07c622d4a86818d22163ffc293910302da074458383a70296432aac3c23700e656147d495872b16446432783e328ca22d41c681931c56045aac5c52f0a6a442c881958983324bf2ac3c6470c8a44641f1852f2a1a442aac2c07d0f16560e93d8277052955fe03994ef2afe4282ac0c2f7056955fe01e823714ca10f487c8437106a493c03c804f00aa3ea4876946504e608dcac0557da8ca22d41c6827300d637f46ff957f07b20f5c88890f90ca6031c31883d3020a0b7cac195852142011cabe808aab0b08e4ac055838462091c850958183aa0a543f1927b0fae20e412d83eb086155fea3288b5071a09cc0358dfd07a222341158045008e3cc4850957f012208c48dd557f9bfa37fcabed18320bd55ee2f381d50c42220c12d450780d620e4283888107e21872ab4d569017955e6a459103027e057c8b38f30aaef0194047557588be0f4a8b1c30b0bce458aab9c453151d55c624a9540a27344e4261556f8b9e046aab6c697141555ae296910aa62b4c540e85335802e4cd2ab4c7a31102188aab3c02507660f429c2c03d270955965358a6514ba1af43a4869114d9558e38d8d1491071f7c44155618b1e1644876955f87ae557603283d0aab710f457a455d8aba16a25cac4b122324444088924d08ae055c29a86b708a633fc0e08b9480f701ec86880e6aab3) (q (ReplayFast.packedGroup 6 0x10a49c89172aad310a4ab45537871e515a913c4952a6e489c05055ad8e0613a2ad5c6d10e41569e35191dcab0f0bd435081ff057555e636884fb0e4155961ea8b3caa831a5caa0405980ae01643bc556181a203b2aa0c2f90d85481e17c8697056d470635191fca24715242724dff870e1632674c099012a05cc0e0817b08060fec17b816f057233a435184e2972b0ef41df94f895d323a447280348eb70bfc3ad9206916f0bf40df91228793008c06243c7852e46d405140bba0be02a605580a91d6237f46ff83c72216150c57486450c8e02ec139863307923dfc21f910307ee103428d851f1e6204140cd8b95012208c410f91bb05be4d0c85043c995d202ec3198273015602a475883c722164db47d4854307ae43b42118f870f3a1e7c1ca881d116e117c28d91c1093a12a40bf9586817702ac57486472232191488883c72216150c05d83f7093a10fc88195410d6e14d45488af514ca0a3c3628ac0817702ac57486472232191488880a91d620f1c885936d1f52150cab083d7087243b4211805b0d6e55e428e851b02fe02ec3cf881d116e0f24ab28f1911e223bc9305565a222446405586b70872569c36286bd23923c5434a86912aca138c2db910308a62b72ad3caf508fa288aabcc0ab01523ac41eb90ed0846117c45b88230f4a2272ab0c0ab15d2191c32280a91d620f1c88585431efe10fc881840d1e622e540489541a23244448e586b70a6a2bd2574c0a91d620f1c885936d1f5202ac2a1911704fa2ba4aa08f7f087e440c1fb85352232193c88895612af201941e8957d2b4e2a32ad4c6950b0d569e115828caafb1c9c0cd851eaaf32a347b08ad0aa8310a405580a91d620f5c1ed90ed2222469402d9221a442455a574c0a91d620f1c885936d1f52445c13e80ab0a862a44aa083d707b63d845749110aa830f1c88580ab0a862b32770c45708a62b6a574d56115e50f1e1e38ae9084a107c88b954121d92ba605580a91d620f1c7bf91030922149c2778ae900ca55f41e783d11f52117c2c79541222e09f4312871b2232193c2a68a9128f208ac33a828d05aa11b2312c6251dc2140aaa0c0a91d620194abe8fa907a202ac32286470c62444488c86b7246e09dc54a550395a648de78c91cb01212ba605583c71efe440c29384ef21da11845748fa900b648dc8d191170c8a191c88891190d6e2b2c56984710592493291bc79f103a449a574c0ab01523ac402f80c52906064c7ff847115ca06dca858a3b02a23cc21e3c4ef015602a475883d7087a0f6c8769111083e1184574912726ca0f1c7d49117009a03140c9864708e244642978ae495d302a475880ab07ae43b4230841f07b6444427788230f4a48dc29791190c8e445cab091a51f52017c062930f03263d842388ae8a46f207c427881b073202a475880ab07ae43b4230841f087a13bc6ff8ae5246e3d8c238846b1ffe04142249578a46f02a475884990a0a05fc0c292e51f5145fe0c2923722fe52d29f9c495061655043d4946ca0a30c0416f4ebfa3923c64045489f86a60eba055d0f9113e02ac7988ebf1f5210c441988310732461413b901c815743e444f80ab0152414475852efa7e60a5a75fd0f9113e02ac0548eb11d7e3cc4828cab920bd3afe82f80a91d624db4972910b02fe06348708ffe913f02a4758841d082e3ea4abe90ec815743e488180ab1e6214cc9ad40aba206417c97780a91d6237f46ff804501563afc88c8659113e3ea402f936b0222564a44fd0f901523ac4977946b21da14dc219889f1061401e1cd86f10e993afe87c92ef292220cc1ca884310623ffc24a905f0a663afc0a392229d7f3ffc0548eb126fe3afc0bf92509d7f0fdc8c28fff01523ac49728ebf1f52442c514c27726dd02ae881905f01523ac402292ef21f237fc0af937f07ee569c7d49051027e05040118309015628a44188819200e442c89390ed08ae3d8c22983d315b218bc2808ae2a00f02a475892ef2b4e3ea48b4865904ee540a514c4350866442c29b9169223102ae0af80ab14520564865900704c21e74850827703aa1f5c12c505181523ac482f95a71f5243e40bf8191221610d48288830ab4f063496d5595808a54f2a81d0f9083a4bbc0548eb128d6190c87691191f0e14dca8152efa1f202a475891170ca6195420d959500ca55f41ec8fa904fa4bbc8819491107222041e8858f2ad7179c3105531852a0ba414b52ef81523ac4abe8fa904fa0f6420d905f15723cc4a98843325de1e3c81452ef81523ac4abe8fa904fa019420d9185105a02fc0bf92ef2ad554c60548eb115723cc4abe8fa9106620c41cc918520394bbe977953107a1567e0b8900eab2b43e488b865321da56547d495998836016c13e80bd230a20c4442559581523ac402f90ed19123cc4022959320be4db455c810f2216440c22b847108c2114c56c5593811a176c0454c89a5123222aa5c1d523314a263eb8399013e1e2e0029198815302a479880390f1643e4944940121d94a260548f310f1643e401c954b013e0e6441992890c86564a944c78b00e60f9caa595951f5201ac94483d0ab2b1e2c44b90f8aa9f1074027823d2a9d552e3c590f9222e02a4798931580724abe04f8399191320cca29478b9912565420480730f1609cc13b8fa920be152421f946507c51e2e6449111047a1e2c14a47098e12) (ReplayFast.packedGroup 6 0xc2ca3657118a961952b87c5e30c415c361359228ae17005ca4257098bca595ab83d3070a455c1629996a70836504ab81d5f708694136a59940b209944d689a842cae03460c126808aaa7b0984a9e56ff892a5a02b7ec6b30d5e1482b7dc0c728de0a8417992d6adf31bd42fd56f784f2179c0ea91b2832f0f4445a85a3032e064cb7ac24d23060242412c82510f15bce0cc92ecade31bb459147578eae0a2ab77c18d29155bb641a94b2add711844e956e98d420ae2b73d2b305721a7427356e5888e1162b71c097077a519445a819724d61b5c11596e19ec60f4ab24c04702225922b6fc21f04a15b761c083acadb70e0414356d98bc6571ab6bc39b20f95b568cc91411a655b4e2f184210ff15b462f1842110495b3e3b783aead9b49ec69956cb8dea5a02b64c3850e655b1e22f947e824f054c09356c58dc20c6ab61c3cf07a6167c1f356c18b4e0f4ab5fc3e718055a5620c9694ad7b0754b5dc2ab03c95ae60ee8564ad6f08c410656b58a6610da98fc39b263d4fc624e93f0ad67167c1e956b18dea5abe2f185f8ad5b1ca437246398c720f4a997c5b70b2b156c997859490ff21fc430885aad571c6431d56a986b20832b53c49529454f3616a93ccad4b19d42c156a3865e26ba3d9c7b30245035606a8034ad430a84152820cad3f10c4960d2c105295a7615082a50cca19dc2c1820cad370b641638114ad331644b3b5697848e090416f56958bc65952b49c00b20995a4607c82dead1f179490d568da8a6163cb45c839110259daa8fc49502a6547ab44c387050d59de2f39676ad0f00bc1034283834e0a0c84843c983420f240a2568584e65192b41c2790c455a062f19332a63f1bbc98f85f8abcf1f2c92795e6acff0a0c0d380ca8423090c108567d81aa05122d0c5a1045d59ee1309638acf3128c0a05495916a5254a32567784f21882b3ac17f212159ce0b281acac3b1044b0e5671905a21aab37c09700be011c947566d80be01ac1f14fd98292055c7ec5399840a4e629a3c01b268d59ae15082a5041d4d3e026934f266959a628a83d2accf3bd41ea85aa834b019c0d25665877a0f8446e56638d621acc03583d2acc306340a05517881e545c309565f82ae05548254edb8a5214dc76d565d9d2a14dc746506f8836105c837508b8a5214dc845565b8d620f4ab2cc3dd011d4d4e2079352acaf1064b2ac4990ff14eb624885e72759455e02a9156aca70a841518368aca30a9c1518142ac9f0684062564d8b221c6c2308d0cac97058c0c683c91eb55926123808aa66312b4998564787325902b22c3f72c8710043095641906610d2b1fc69d057120ee3ef883aac7b0f9c1e8563b83323ec2b1cc2af041158de32f866f0b1158d6b1983d2a5af49ac96b56338d66041416f563186c604bc1b5562f881e1c2c0b78f20ac5b20b44184e29884a38a2b15c54f0399205639e8814a2c7054c8b154c580865312857c097215d2bfe45a8afea03b107480e539184fe4e42913c151244d572e3a395caaa37107ca8d537789324ddaa5ec149297958a620d944c935f0b9c4d755b59e2a56d2abec5452af90fbe00983eea24f108c89352ab80da4aaa910c413244154e60239538ab730dccadc55ab86f256aaa94c5b72a51172634a85c8a99f152ca675627881a02c2a33c37928cd45a60c8916890b716dc42d559f8822567ab12c34f238157161a895c4a9730bdca5c45798bde15e27b1c6b31ec5175634985d4ac4721e431156218bce097ab0fcb03158e1d1c582561d894653f2b0dc4a302c613a2b0cc24b0121585e2488504ac2b1ddc3cf561387ae3dfab08ce150119583e24e853f09c900563d68014ac1b1e5c8145515882e5452b05c1910952058409f522184ce02ba8d2c05b084648848d25609a5ca525498756078afa082ab02c3050d81580e4199601883a5242678c27d19e149b6022806507ae49b2affc831230a20cc3eb82772bfb4fb444755fb8aaa2b32457c8af0e3d57e63e387d8abef4f7c41946f9881e1392265c4cb080d125e24b878111421be2afac40725970efc96555f3a79a06b29d2c04d274957c60b384a3081a0254a49939f8036007c9cf55ef84ca184aaf6c00d00f1578e01e95e2abd700f411b9550abd31a5435e55e780ea002c0f455e5876e124420f87f8abc708eca0b55e1a49e20d4a4855df80aa4132a19d4330f25577602a878f10324132a7fc4c1083246b4a7f55dba81e3cea938c53322ce055c2299270a88300f4aa952478822510209dc13b248d576611b804f007a575e03c93818f0646143c287d72701462613b9188a9cf013ca7391a2abab110c23555d383760232ae3c491275945fe13e917e89ab135422b49afab8e26bc9e75359882602ca8dfd1bf292545ae1de806f22d5413620f93588c6f18dc20348158d922054a2f4fdb81323f6a7e9cfd3030a4132ae8c6cd0df1573e34085bb2b9b0bc4353557986f255e20d8c10503612d3634a8b4cab970bb433f83250d9a0e7440ac8150ded57262ec91caab8f1a1415655c585e60ade34e82b6ab871d9417f91969ecb026404b8f7b06163d92ae0c16f2b5956fe34886bc9bff02646ff55bd8d9a48f2addc38f0e6556e639e95b78d921c82adac02b00324d348e5820cab6709dc46555b1858e1b0a3bec0430ef921168d8918104ba09641f88844ab5f1be443b8892a723))))) (q (q (q (ReplayFast.packedGroup 6 0x1b023ddc7bb0fbe4c6ac1fc3f907ee0e141bf86e4a8630e6404f8007286160f602f82cf059a5fbe14391c2afd701ac1e857e9872a0492aabcdfd1b42555c6a884132fd234b49bf91d53062057c6db8dcb2fd6362abf4c073059e0b0c15091d51b6e093c11b97e914b1575e11b95d6afd360c4bf455579bfa00fcbf795571ae15fbebf7803f013660b402594c928023772c16cda100be4db4a428df51b1643840bf92e4afdf40a41cc88330f1e46043cb91ab1b425fbcc168d8b029260846e5830b2f1210c23c5d45310664ffc3eb878aabaf013caeb583b8e165c7ac1cc23d2aa560de15282a100920994103582184c66082c1ac14b16b160cea29941b215960c60b5951cb05f08dc8dd54c9812e0a9415383bd299160b60b19650b05717a42079454b053514c41987d722e5609e23088e2b04b09440454aa5955e2a941948af6b047057c9bf582185460a84385816f06d1607e8cc8279303b450414a57eb85460a84bf54787821a1e1ac0dc26d14a960664428d76a03b20cc4188399230a4072c0bd45b0002555ac0ac41d2bfe10cac05c279301559d6b3a8888b027098c1b1581184f238fac07c2791c69020e15282a7010601fc01a580d8b5a18ea6ddce0f047236eac05c2771b05602602286770cca0a941508261041e081c1258582b00f01149105805846e36dac01c32d17b56006aff8884afff45f4b474a1584ee2852bfec7b724a1554601d823d2aa12aa615182a1153b2a74554832915895fee14297f984ee295aa61c27729855fde53585b514d15fd61f884c4afe30254bf857f380724ffabf8c04523bd5fbe9388decafdb103c9c757eb85560c2c54d57e98556372a8efc2a5054e0ef48ef43c989520f225bfcb8d06522dfabf3c1692ca15f9634595d0a6b3099c9ac57e390724b72b28c4a32ca155c68c09570afc345ec9d954a3847601f2a25c00d2945458e8c0944b22c55f7e23697dd8ce2509abedc0e9001e4f52becd2c909d55f5e2af85aaafab1a8433d57d38d3e477276ac00f1da95f46932883929215d1e2999746af9f095c2ae83b3041550262f19408ac8313b4b205761a7664994bb05747ae8e10b2be6c1a11f615b9e17b96e6af97068406557c980aa49660869258af8f1e0442b8576ae73103cb9c540f8126503ca2957c588421184aef871b103e213c281562186165882a0ac42128294e7e208809727a2128c0b3939eaf871a7415e530b8d6e1184682487b8bc61084310887910f61f5c40e930b27a95f068ea80baaf7f21ac9d9531789324c5c917549d8bca15bca4e57bda36609cc9874d4782ae459c6a38794af77108438d852f08c21422bdcc14f2f6f010405157b582923fe2bd9c7a920e15ec60bf90e0af5f43847fe57ad8086505abd1d7a32d1d5eae43585f6aac71adcab156edadda4dcabd4c08b058e48fab76c81d2dd95e9eaa28ffc92af255c0f18966af4b19c438740fd81fa11c2bd1c83b296558860ea9620aa8712640a5830b03aa179caa19070af43431c8708fe8af3f00fc0218f169a8f46b490747c99a8e351416f47ad8f5a1f22bcec2ff10a95e6e0a48fec987f0c2c61f56e383265b8a725ce491c960b7abb6c18d2ed9484633192109b5f11841e24dad9b5a36bc16f579981f206b2bcbc45918655e560a2813f02c23832b9cc70b2e715e4e287846ca31f463cb4747098e065ce237fc6ff0e1119a635686b10cba19a4bad51e78cce479abc8c6610be55e3e17e8114af1b05540a48e74af170334b055757aeae081aae1c06507ae0f3a114c6d704520b7aa25c30b2f113b6e29d944a9daf3dc4ae181d09da33b6c76885311dad1c5e38b813eaf130fa41f5931aaf0f1bc4916578588c214bc38d8d06a83b105ca0e4fcf88363f3abc1c6f1098d1eae29d87aaaf031294291577f87b20f3abbec70b081e184abbdc66b08a95de69a686c10d260832bbbc2a1054a081aabbc3d72aed5dd611d940caee7465c360869509d55c76150971c8b4301a42d057718e7226babb7c719202e1d043a18af4aedb05840e3576b895e101abb4c16f2e9d5d9e37796aeaecb5c8cbb1c8812ec320e4a29575f8a6210b26cecd9b1b3a0b7abaec6ed2d5d5d6e2c585deaeb3009400e808caeaf1a845055755a35a131269dc6710e1934e669d8d3905bd5d4e9c6846907a55d4629f971eae9f152420484e8824705fc091436185420a8c1b044bf87e212faa25c49d28955d369a6820cae971bbc94e57498e7a1ce465d574790664924b575745865e29ca451c8a3013d5d0e9988144abfb027c3cb878f23564614afe57418f3e2074893573f87b255dab9ec30b25bf053c42292deae770b1c08b46a98d521aac30e5739894605a4274539d881214ec9ce4f9780d606647cb95a4ae6f05249d792deadc7017cb24804726da0ef4b31966f2dc51e1e11b87872a99462e02f918aae6b0c2c422567980be59249b5481782c659e21a0c37f0682205ab30c16309465982b99c1570dda4a32b98c41f2ca95cbe11e919aae5b0f040ee8034ae5705cc2735729845616bab93c5e3013e1e5c3c783991102528c419861d09e610cab92c6990b155c8e20d970eae430c9414b571f82de139ab8ec2f305bd462e023918aaa7b0124a9e571b80d60f44b85d465045652527c4d70b1f115c663738b22ae2f04340a680e8ae2b14fc24e93449f2f14fc24e8f96ae27) (q (ReplayFast.packedGroup 6 0x3a94b98c2391d2d5c563a09880a6cf103c9b345a186525f92121c2430b415b4e1db9730ac3b0264b0e56678456599aae5c36d2b954d461db9350911b53244464ec188523b02979c53f25e515962bd8564ad530bfcc2c55138812544ab45c19b2e294e9e1ed918a820304049d34e27aaae389a771c4251dc5189621286248a0f1094283407b807601eaa91c2632a454f2601d93c8a79710049e548278bce209c8ab55ff8db6101aae9c62f0a35551e0af9492a7471e4c92790d9274601d2a82d2ef1f6d531eaaf80450b8e55daa1ec45324464eacb8b52238a66488aa17c03b0a660434a1e53d99fae1482979c49d28d14a7e063946f25ad3b86206950b208e608c55c8fe908ae613c7708543036e431c9728a49030a3e52770d047157243149548ee12182149c29a90c7219e4db4323864f1f2a43348d290c89dc312c4770528582fe061428f90c6a3eb178c2128620a35f0edcb695189800200148c4515580be4a149b54f718b225a2c4424ef5abfe514a67ec03d25e515960ee85a50ac9061e3df818699f704345094cf98dda2b5266fc42927b1336e0e4985d0399335e972805f2ba533560ab91ae99a310ec03f4b3982b65eda334d155049b16442f184210c41020e0c2929e80ff19a459c807f0462102422b810f0872093420683f704e6020c1c0838d071e61240e6851f028e11c466a8cd12b92191c1444cd5a36e622a2efc453220d020e334821f0106191c1434083967219a41fd83f50106087c8c184390812115c35686b319a219ac32e810f0222479c03f85df08161c347038cd5309e0a14a4192e501b60c740d981b903f20d9a66ac31f07365b74a824669849a19a42ef804708122ce422b810f08720fdc047805f0512191c91b8cd5071a4d142388cd1159611d45664cd580c661e2669d6a9041519a62ef84392316191414445df9672044421c824d08160fdca1785df0cd2193c3228cd50d82334c77a975a99a719d43378cd299ab198c32f8cd3a9f22ffc28d4669849a177c9b68439285e327c59c8111021e102420682730cd2622c229909b19434a948804669881210e422b840b023602ec650840d19aa5e7c08483f70cd24c1c33186710576334c3238c4d19ae582c1384ca1a13632848804cd59e2e531c66a4cd7a2ce055c3c990d901d203447b58fe31ffa400411c954699a71c345ff851f071a06cc0dc819104da0c741b58b6d30a52ffe319838f0e5d19a61fb851b19a21d6478c45df88122ce422b810f08720934205840d08e202ec2ef811b0cd2114c5ff9109213a32862b78cd497ff114c2938d4719fa2ec6a638f168cd3439c84d910119be43fa2efc409081a2ec4c458bb1081a5e7c21c942f193e093420483f704e6177c9728669028e04fc2298fa31ff24ddc87f466981461e3c8c2845321ce3e1c7d145df8c8a193c59c8bff049a2ce408781110c8a10e4a17840b0cd20e3466981b90c9e11c4204840d0bbe47946508cd704e23372669cef5045619dc16f4bff82224d347b886c10cbe0a240dc81b3071a05fc205840d290609b466b831d16da5e825d8c64f0c8a56ec21c942f08162ce4087824d08e2102422b840d19a217349a68f7117fe2ec40dc8cd719a53366172944899af102c206828904da4b940d9836a99a709c46264cd199a6334423d8cd699431a648fa858a993f006c011808e97ff334c65084f717fe335464f8cdb217e3362650ccf3181233ec6508cf909f642fe0f1873b217d0076012801d011d50be59c8111049a102c204840d07ee09cc118807f043e5b7c3278645310a0a341c0838d071e073428f81470176621c8db8f331e5a3c9c79a84210bc6149c24883b70dda114ca175887a36e3caac42d849050d2ce621c824d0122087cc4198850bb21914146936d25ca064c2388b38b10b10e41269883310a6224164847126da621ac45c4531e55621ec438090b1131acc04896df008e02340308e150cf24c1ac43c21f31060a12c42c4390122621432395c916716216c41843920d20242c41c381071a073ac40c7390e7e331aa82d505197561fe168867908d961f617d96dc849b0934aaf863105110936aaf822b0d620f5c03283cf26da4b94c24819308da19d433c918301220934a3c57a1af423c7ac3dc0bb0ade3c5ac3cc05f0509497e92f91c6b0ef108c8ac58758826608ac39c0552bbe208c3c68092afaf0e8c0e846358c6a08acbeb5871892214b4a5253678e024d9ac37d571108161b631d87250cb161ae184946cabfb09dcafe4c3584ce30d2c34d27b052d619e0b28a02ac9f593c0d083c900d25a247d8548b8322522ac32c6950d85618e0d0851eb0c357fc218585f877a0f7286ec53b093a069404b930f0c6618b428d90dd28a9617617e81168c73144c31c549188365242c2dc05f0195158611385610b594a7e2138461253e53b2c2cc76d0b9a1afab51c7472d4551261569449047d615e2e186bd249a198416385aab0ab173478a487f8d56156c43f5853a18a430478f8fe91f2a61460a892fab09f114c86240fb81f203ec0624ef99e46053477c584da4de2b9457a847715b5612e39c8ac4ae775dbc57c45658bd6159293ac2d92e75497607f812d24e93cfe24e925d1e7e4bb2a0dd1a3283610dac24d1c3071a0312c23c50b080d6116023820b05ea5a5c70a80d4b087054404e58418896040406d531b8d2a) (ReplayFast.packedGroup 6 0x139c3508459077e127c22384e907f64e620fac45707422e8c5da892327d60e9c17b91e503ea08143449587073e06e41a7833b06a212e4524844b17052926150808f193e018c70a813d31a22942225c081149a29244708adf15b62ab408f85cf006a11ec810844b15b129368fb8af515d22abc52684770b9e047c572844b204147de23a848111e22bac01a98410897112ca3a8ef28d1300a401084570d1145be1ed811a9e470e041d84ea3870a1cc2657ccaf1e1139067ec91f71e1d365636e91a697673bec0a68f2a974754ac1d0834d176652e43518ba305ee0a845d58115073e5dec8c14bab808e2eaa658d8151f4d32be0ab905897d70e0c1c0985a976b1a5c1d082f717692ece1d082f717661a5c5dacbb50d812ece1d0834d27d607145d94bb5874e04525d9ca7f150a120453d4bad8946127c06d4ba3924654ac1d0834f06a2139ca5c834d008e2e8c5d5c2411e012e8e1d0834f06a20cec15098d127d606e41cf9183074e205c528d6fd14a1294e0239335011d294635686b309ee36547208a5114a512e625c98c0974305340a48f5694a329445d0811f147a1d145224ba1956e1d145574a51949a1d145284a5394862ad408f8a4e880b0fec202861291bf0fd41ff8612914f292cb21851e8e4709e48dd44bd87f60fd410e43a185ee0e8425e95810482045a344cae911de120446f44bda41a0bdc9ba8723097a630c55a82f707420b4c1d581c53186120455744bd8e460bdc1d082d3075607145d083ad0e6e06e452984bd0d120cac3668bab114e228444a87fd05721a841868ba309022eb4ae78bb497470bdc1d082d3075606e4527430d86ee0c32529c2f707420b4c1d581c515ee294c391d2b315c20bdc1d082d3075606fc0e292b309ce2b6c5d082f707420b4c1d68737075606e4c6192b309761c8c5d98cb106ee047c19586cd247a200c45482b90cfa2eaa391cba109760bdc1d082d3075a1cdc1d581b9038a0b6cc6192b3054219fc5d18beb0b7632bc1958239047a42547518e15008e0ae479186630d4245bc3af8722995f4acc17b96e9195d2fae39b84bb0cfe57344498877155a2eae19595d097472eac5f58377023e0cac36694af2ba12e86ab683a105ee0b4c1d581bf038a4acc5c1d6c114792d8e5b18b8317452d8e5d08b610b6a2d8a5d0c5b90b762e82341ca390d06290ab60d6c1147153d65228a470e72290a5c8c2f1042a08fa32ec46117210e861d092b30cba0ebc0e281bf14724d34a7a56c18902290aa53c7450e762e9a32ec2f70542197416b929302294a1e2d985ad18094a160e296ce9fdb22acad54b9997362e642dd8b5e87430bdc7f683a0a04714b4943501fa08e41640a98fd487430e849f54f518a526052391c1472dce5604a3a8a4b174a3be405981f3006a0ff428f43a1828e19741c196c131a2630c95982f707420ae490696e70cc612e4391813d028251d400d83f7015a3bcc27b90c702aa3d42391c1472dce560477c937d2f7e01240568fb10e4512e60a398cd09711c8e811901f0e463e62811d4a72025407e52592852046407c812853130294a1652583f70296433c86392850a622932810d0210d6e4092529c4811601292e1fb851e89ef634c27b8a5309ea292a27dd0cf218e14c486144f789ee13ec577465d85ee1972b60c2f70702197632e971c974b0bdc5d2492385ee3fb248dc91b1245247603796c09237246c240891c9fdb071408a4f0183b6082a77ccf011df2055cbcd4ef99e023be2791c099012a3c047f681491e45634e57c8ae50a022932922d2450faa432a922c6f10dde440a4b6d24512d9634635783852e39197632e82b89e0305540a58f00b19f1ce460e4ba58572198c06d4b878b7631825c1cba50b6e2d925c0cb8117061cfc5c358cd897a12ec56d58cb88ee238ac64c37f1c19631e03480c4b18b11d447158c385ee0dfc15c865f1c19630625c8a3d096e28e225cca4515c212e457b421d8442087238fc6d1115a09e438f57178076114cb8b57bf8092524ab53d6a72f7d62fe3198286b17b17c420358bb8dda48b2c5cc64d2195518629d849d033258ec0e58aff28c24e72c5bc7d727be62d613c98b380264f52828c05f018e0234047984901f64142c58d3f729610ade0fb82b6843b087401a58af8db61cb2244c4610a5e12228d4c097235162b62a5870109cd62ae45a80c500ce11c2c54c2ff2ee507b601e807483cf07b400281e6af43629cbd08e9cb14f08e411b8ed2b14b15bc88058a3a96a45f412c58a1a7be2132c4fc3bd07c56276864989b86163ff27e9d09306163f8a663cfd320b9328e6518321198d626628793b4b12f19d433784aeaeeb00f4bba576b86163f522b1c03303be19d433785632ed544fe89f91c29fa7625482f4f7b9fa63deac4ac56f206d624e0448854823301cc08c5891a19e0c2c817588f83c6427a918c185246162363dd8874b11350343e69192abeb1bec2ff87052be962060ca819b2d2d55c62a18199034a3ec4c3c9881260d50f60688495007650f23d3d5710f4d621e34d91dcaaff1034abf53c98f26493c86c93c8b10319c42528bff0a3d61e628e8521094e2ffaa57d4af247961762dd81e32d450ade17a82b69fc30c2c7f0585985420bd416f5201a4024f3ac29c36f06da2f2a8f5c3b700aa47aa8cec03d23395d6ebad97e5846e5e8611e909eaeb7))) (q (ReplayFast.packedGroup 6 0x2fcc29695b9247651725f1c54b05460a841b287370ce60b345f78771135e1cd40f08f21082209c249bc2a3126e12ec25a9418976b0b8c39b87530ec62fcc5f7920128b92ebe15182a1175e0c8cc014baf85460a845ab832116b12e8e02d842304fa45625c1c76d0ec62fea54bc31f0e6e0b3416182a305421d7c3b4876f075630a45f88be3184a306c19393cf16ce22440da88ad2af22eba533c2a305422f741948be692470a8c150932d08970a8c1508325065e2f6a223c3fb0ce60b3c16682c30e5e19542fa95571c5a38bc1438279088e2edc6df8263075a299c861444787f60b3c16682792a960a1c5db8bd9236218343f08bd70e7a0a4a1fdc6770cca0b3c161844712460fec22585f50c8218fcaab8b8323aa095435f8e23155236fc54b85ad1c124e143c287c52fee5dd254bc44b12460fec22382c3059e095454b844b0c8217d4aab892307f647546df84471552388c31f82c30cca1afc167825517062e8c03591c30c62382a5d1c03d2bae35ea225c3fb088e199416782c30896389c5c1864704aa1afc7268e43047a1adc5354a6787362f32225c4471bf20fec696892307f6111c16182cf04aa08f433b86650896231404a804909724a3c2b3804d232600ec8ca444b8b0a33dc53343fb92465fc42238ba3016a112c5da85f52aae388c70483fb1a4e016cc3b4bb5afe2011404a8c9f01ea09dc05a82cf059a0a145388d67176a09aa6b3c8cf22b201349474c9f9c4e5fc4c048c9f1b76108c6fc8239300236fa64fc2c3059e094405a82cd2ff5112e5d180b5088e0b3c49182cd058619043238c9f04a20a14bfc97f11b76359c721844b213d359e11c8db6993f199433982cd058660241d6870f1dc2144c7024ba39246111c64f8de5174635c264fd7f1008a02546d09557157235c496d930f00be3e240bf8273251e37746c58ded076a105c24a814d27a5248e4918c9f1ae13526a189496993f248c64f8d491bca09dcaab841d0bca57f4002800104b6352e8be94d29a93355c6a18ab72aad327e6cb86470c82248c2238d7d193e08c46a48d6704ee0a543f187e107321f5c8c28daa993f111c49186410c8e365c6be9031054a0a846a58047041a159c6a48c9f2325352e22389230c82365c8188e3b213e35ac6a58cf71c6138ee22389230c82365c81886650cee16146fc82391f0d35f66be82311c7636dc11c8df89c7355346db4d7da0620b0c33286bf1aa2492c6be8d851c72055c13b91b69afb199416186bf24965834932927b052a5bc413b8d7ca4a700fc95f95fca49719dc33282cf0cf20b442a48f7f2c264c1c2d6858308b237e4c498e0aa06335847218d8104ee4a946e28e3b046240c414a4e3b808e5a726cbc6470c82248c2238d971ac2390c5c1921f1b0138c68c9886b10ea46148d88e211b57462404f4d979ae234b49258d5f258e1e5c3c792650bca46142fc86e72496391c8ed86ef1c62375c20497e71b2e516471d853b093a13a40b78daaa497354490fc277250547e620c93fe9247248c3209020a3ef1f8c86ec7d7243540862fa8e1faaae3792693c5f52aae0a941508231047236fc02391f9040d248e2238d27124660b46a84dfda80e464a491cdf91aa2248c6968d35ad0a4a0a693c447059e0b0c69a8dfd04aa5a746934dfd8cee111c1678d35299216b433285830586191c35f809700be4a3c47688eb11e216d46fc4d358cca111c33b85831bfa0b3c16182a11a6a011c128826d14aa2a045398cf7311d34d600b8e1f1a693e1e67b826d1789387e16182cf088e095433286770b06191c35f91c30c62382c11e8d2c9c1729ac53485b514cd34d62238df89a4f2aa4c0d4c9f90ea38848144bb584625a725d1c40d0c8e5fc416682d125b62e8c9e28ab921ba06b25d1c66505861afc6d0950b0cca19e4168936d036e06cc22d8c329707555c69a86411a792aa6bf282cf059a0b0c1688d390472349a54bc6770cca60dc2c444b980925a82223c645088e190c54b8aa9097235c431e86451c4e2ade20e9860955b10642988433243e141225ccda10c7a191471386431f1212e4556859f00d661fc1e94aad9bba38146c58df5076e105c2f285310932506225ccda10c7a190c33c82d12b1250a4a8681992c76005c31993070ce61994386852330f20fdc056816b246612e2554c6451bc92a9e20e80392bf92a5e6968d511bca381496e8a51a4a64b1a526c03f2801248e6968d511bca500c6ee44478c7a19147138447008e092cb5085cf2316011c12596a10ace51ac49182771ae1292621195fc924737746b88f872496464a25cce050a26372a223c6430c8a18f422380450972017c96d8da12522564c0d9937e897351ac25c4689954e0c8455b451387362aa225cce27059e0b3414284b91b422ae42898d851aee35f420b85e50a6e44d48ed45138ce619946d08ab90e1a144c70f82771c161bb454b4513889660546e485371b8512e670485131b7d111ea35863d0c8a190c22384b91bc9144e2258d7a8973354413684b9012e017c464928e897340a41cc883329626062225c2772ffe2272223ce27006e09b46a88da11c0a179494e97332e961b9c6f68dcb02de594a1fdc2771af50e8629b9056840b144c77241f595ea2bdc39c8af8810354ac4918ba307420d3c19d835105ee4fac0dc839f074e4794ac3820503ea0fec0408a4887f7) (q (ReplayFast.packedGroup 6 0x10f434282cf059a0a3433282c305a2192c7228d7f1a721afc723980b009e179c5488a950e7e55a2342c29b05ca01c41fd8d71059e0b341468d2d01733804027827d0c3202e414b8237215a1e743d183992492220496386851b923714bae8ec11b3e370c3a1854915211a1634285e31d821aa46b2927909711aa639e96ae8d0b39346b0839b0092432c13097768173013c16686730e5e0b3c16182d10fc61f849249185215a02e405e8e4b1c9e05fc1f5842723b638fc0e58e348a270fec16682cf051a602c54642e58536557c172851307f6602c166829b059e0a341ed8a8c8a270fec7228d7f1c1e427caa591ab0f463eda172c29b00e601c41fd8047088e5ddc30485132d3a078416782cd051a19cc33282c305460a8432785cd075a1c3c3548685179a31bc63a8c7d18fe0b94345875e8d0b0a8c15087d305d21fbc6398c79191e323419086850e3d1fbe17482a305421fbc6458c7718e20864192868b28911fbe15182a10e8e5a8c867832518d91f4e5e48bd52d462f5a354c6a9051e248c6ec827d1ad91aa616686730e5e0a8c15086a9199a32746678cad19962ff4178867f0ebf0ca438fc21928911aa63548ac5042a0a8c15086cf193632ac172868b06525122367c67f17221ce43e9889b2b991aa615182a117ba2f9c5fc8bfb06525dc2289c071088e011cbbb86090ace09846b883fb0a26358c6b085e727de5eaa289ce3101750b9e6418c2d190a18242da8c8080e30fec14d823100e20b0c167825505ce557c354407187f60b9c118829b0ce6199416682c30ba2193c32586cf049601c47278d3f0e3e0eb438785131bb11c7e38f8d63258e1e5c93d980b05291c7e02482612cd50a9e206958c80e30fec14d82e70bb2176c327864b00e20f440268231059e0b3414682a68c3309f42149158854f0b34339872f30160a5454a8a9315321f8c30c924922b236046c28739164501c61fd829b05ce1b3c12582cf059a0a3416882a700e2602c46788cb03f229c2367c2cf0586093caaf82310d5338046b88ba31bb90b9e2e3866c853737941fd829b2aae17d432985db059e0b341438e0104f22a3214dc3fb1bca555c2fa86550ca61cdc1738e010d52555c14d871f230a20b436797f128a620cc41c8399249249ec81496af0b42350a38fc83128a51b3e6b88fb71bb91aa620d95571b42017c9b68df5290a362ca59852d093220c48d7882b1bba0f64ac740bf8836178c435882d0d5221d43f5918504fa3b048d180bf052e54c41b9944b09fe016436795208b43106c2f186a9230a09f476091a3017e0a5ca9886c906e6512c27f80592a41111e02396a085cf0fec6f282e7088e168469f8d1f08363bd4aab45a18b42360c027980b28b5168611b9557262a514c4198831249246149d990ad0ace350c25c8d6a8967156c225c86110b215da223c3fb1bca0b9c22398051a59111eaab8e01088e12e40248567299250246ee44479a5a00ec9578d5086eb0e6c14b42e7888e0fec3398665054237946d095570bea194c2d982e706ea0c7c22581e1096609c40b6871512461684533876d0ede06fc1558be117be121c58645a192462e0c54b8bfa89670a8c1508bbb17720c841948bbd17062a5a225ce01028e555c6d085e3089609e46a8831f0bea19cc332816d0e2a248c14987e324923c4c2fb8dc30ace12e2225d55701421e5c932927b0bf2112c14c437586ea09e47004379a35e1e3a1bacdcb06ea368439b82cf059a0e9c14382a305422f345db985317920b8c1af839d17ae204c34587f105590dd6aab85f51b420b3c16681e11b9605ac143826d176d0b9e2d9955706ea1794173437585460a845d78b5b0eda2a5c1ba832906562d5a1bac2a305422f6c1998b5885cf16cc39b82a3054212cc1738be717b62d643af876d0ed21dbc5f98bef17e22fb43648685279e12ecad742e7896616ccaab8da10e6e0fec43688030e3e1684173837506f20a4c3f187d70fde2fe43af8c268fdf486c4d7471f8e6e1b9c3b487530ec617e449c8bfd17f221aca3393cf2cae3fb2173c4b307f6368443688030b66555c2fa873705460a842d0881105ce4f3c4d7889111261fbc38f8bbd17f60d945da471f8e6e0fec1d3875f1bb21c7c6148bb5178d1c7e38f88a1aa9621de8a0829290231cdc1fd8bf9129221dc61283a70ebe22843668dd9184e22b438f923d2b6e0a4c9d787e08b431cdc3b687590ed62ff45fb85a110222282401c5b30e6e1ffc401889511524f3c2d0887797f21da443b45a18e6e1db43b58b8317ee14cc2d048778e6e2fe45b28c250ede168425d8c1890db0a845ee83a710ed12ce1fd82a305420e4c2598bdb10da0d9443bcdd9059e0b341508279050e2f22436c36d0e6e1d9c3a9876317be2f945f082ed073a203c408c8ad0a5a56aa259c3930b66555c39b82e3126e0db41ce8813101e20443f888950ffa22b443b93cf09661b9c3a987630bf22524613886b28ce595cad544b3aaae1cdc1fd82cf059a0b0c16882a305420d946ec841b096621b42d09651129a2d9c6c481212d0112ce2fa84b30d9a2ed491e814d16a912ce4a68b67184a5a043b584b318352ed634582ad03c209aa49bc3930b660fec16782cd05860b4415182a117762d645da8bf106ca2f8c6ec886d083624da5f1c393054636842d98bb517e20b8caab85f50e6e152c5f68be30eb2) (ReplayFast.packedGroup 6 0x21d493280bf105a1fac41c8ec1052e1d0ca9248938f2e46acaa5486da9aa0452430c5e51e2521664408e2889b70f9ca7d4371809202b214ec29d06e246443f744cb89b6132a417c1b9247d209e17f86be90270e147724811897642aca2f4803871a5a423f7c68b065e0ab23e9c6952c091f26253851a8d2f1a5c99e475f825e26fa38fc69705f20aea354d4d501010d2e1a590d4844308840fc467982e2547230bc46107e20fac2968679109e140c30b94b30d0b502c1e24679906e52ca122c24500c60184b7a4245811a023c12291828cef14bcbe2466589ae1152312c5e7084220ba2fdc5e50b1e106c31045858072144ec218793097343641fdc0d12e2d0de624895f686c306f406242e780d658f2172c53f03324bd2146c06b29f617141e940b9914a4b1a038c0b900e20d84a3240b985360a3403883fb05ce0b0c167864b307a0954332864d0d7e0b9405c86770cca0b3c2c492871bf10b9616782cd05c90b9e03883fb059e0b34173829b051a192c1f140b981725a821b0c2cf059a0fec14342a3a3b22acc39e87470e923452146c29b00e20fec33982cd0cf20b441518e4906f20a34327872f1c9a0d8425c81992c76150c98398788973384c33c82d11c7a11cc38d846115dd0d86035950d28ca0f54a428e3d04e63dfcbf594fb1b32126438d8e330b1e117c2958624851b0a341518d6100e20de425c8d3d07f639247218361088e384a25cd2e529064db40bf8d9921c238f2223c0392e5d0de615182cd05a20b3c1618dac86c30a341518d6100e20a6c1fd866d1c86557c69a8d3c854b4c3c1ed807f087d0a8e03882cd07f60b3c143930f051a52548e18fb1002e05fc1b082a306f2111c69b980f258e1e5c932927b2326159c1524447892a054403882cd07f60b3c143930f0bca111c25c8d3e888f0a6c1fd8039258e4a743cb92270dda46ac00791991c32393c3ee864f1c890de6038829b059a0fec1678287261e34746b18d551ab610841db84952d02209c376851285470fec038828d05360b341678287261e52547d8836106f2470c00b86770b6219cc15184471ac635546a2827907922a4c39a8d5d0b222a6438d85139abe193c6b244479a4a0b3ca4a85e5059a0a1c16182d105464b1c3cb878f24ca49ec8c98567054a603c13c8d9d07923864af29810854b0a941508a71052a5adc1364379859e0b3416182d1033206346c98d9b1a421f246c88d8f084a12441db935686c301c416683fb059e0a1c14d9495261e19cc33b85f3051a025c16182d1081244fc24784a306c2366c69087c91b1e0de49634361851a01c416683fb059e0a1c14d8fb10ce619dc2f98097081244fc22384a305a212740d68f7f0a92470c00b9495261e0b0c15282a106c206e4289865104aa1da4a66826f040e30dc5548db529b6505c6eb45138cca19e416885d72f2d0d862f282a50542144ca6683610ca209b42e785db0419144e15182a104de2db46948d4d218e373c96396d30f1d111e16684a305a212740d6817f05460a840b784d3036a09bca6b8d4d218e43846c4428d853601c404b83fb0cee19cc16782cd05a2103414385f323863ec489f8017292604c42238513259e0a32289c07105360b341fd82cf050e3ec48e18017292604c40a3848f02fe52543398679095e066428944b9897234c2289cdb11b4a361c25cc3b708424fa2223c07105360b341fd82cf050e470c00b94931f620b0c20686730cee17cc04b913f0262051c247817f292a60f41688d3d1c92366470982790bce4f9c40d887922ae390c3278e4d1c5238f40cc8dac85cf0a1c98742e5802e5fba146c49d035902e6304977680e30b3c16683fb051a0a6c339866505860b4405c82e50b66602c03882e71c96193439786bf0bf6393a173c29b01720b94173955f097246946ee407187f60a6c03880b905ca0b9caaf84b9301616cc16782cd051a17d42c28429088e025402285131ace5a746dd45138b222a4a223c5f50b6619dc33285831bba111c2c885128b0b17d42d982cf059a0a342c284470ace1a147188d628d0b0114b4e45858bea16cc33b86650b0a371c11c856f17a112e614d80b905ce557c1728071059e0b341fd828d1aee602c1fd8d830b222f4c61882391ad6111c2b386091b0209349dd887885cf02e417285b300e20b3c16683fb051a0a6c3398665058612e43428d811a3e193411e872f0d7e3614c058bd905ce2f5421e873f179d1a1605c82e500e20b3c16683fb051a1a1411e980b14ad1a1625c80b905ca16cc16782cd07f60a3414d86730cca0b0c69f8d3d04fa193439786bf1a8217ee173843d0b832a4454a873f153112e605c82e507f612e46b88d2d047a013c30c8d6330164a0a25cc0b905ca16cc1fd85f500e20b3c166828d0cee19942e08583097117062d983fb155235c42e0856f1b8e534430c45c187f617d42d986650cee1614554980b17a102e66b8829b07f60b3c33b85b10cda192c2e0858f00e202e4bf884470a26392413b8dc5085255ea289c3fb1c0209f421485e30c4221e41cc8e391aa102e669682cd07f60a6c336864f0c9601c4167828d01710b96038829b07f60b3c16682c305a20b94289864f0c9a39146bf8d391c8609f421490ad009e45643ce87a315520e64924927b052e4b1c6af84b90092159cbbb85fb239e09841928dd68a270b941fd829b0a26)))) (q (q (ReplayFast.packedGroup 6 0x53e4062851d21e2400c7d68d17221d3426152816f00e215240a3801f004e022c68481cf02fe0efc22c86a319d6433c1de90f11a1a342c7d64d17a6c24ee48934d0d877a43c41df8027285261240c9846b221e5a5c23090a505562652685c03f00b6108c8c34d0987fe0ff41fa802d077a61f489f8fad25f643c2152c2a51a22342a152c8bf1a12433c01882a52c1634441df83bd08d6055c8ad912f1a1a5baa68ac43d19ad34461fe83bf08ae116434d974e9a1b11448838d0b87fa0fd48914d0982aa22fa683c097094e62f2681c1f3040200d267bc2c92469333e032977e999b4f042454ccb9dfe05347a24b7f96fe2e16190832f1709330604c84a32fd932b633197a4995712540a69222993f114c08685330915327622b844e993705840c89474991f14dcbc14c8d8baa51ea0c5c18b2cf9322e2be8f2e990b443c641cd47220d1d963b2882699031294a9a4c7f894e54d263ec2771f5531e6213849121bd186630c827d000246e225fd249108614dc37684bf23b5200e18088028ea31b4c34887510e1d31de17d924098eb0d443b482f32db90356b2f80d502b23c3a62cc6930b052c6e58d8483090e3162639c9890e8e2612638c7470e8230a23a9c75305150356b2f8f0680c3026403080d498df12a4c314c6d9f86027a635c38307023ec2634c37f0759319e082979298970b8c0f187ee96cf17945b34c4989ba30da623c62d28c930de3b39202869704bc1c4834a856f0d6c15b485b85f60eb23f6c1bf25ed165e34996a8855b0ba42ad821903c61a3c15687ed0fe6217c42e885b0b2e15d414785e30842374cb3885f89003127427447998f3202823dec7bd100130c6aff8cec985b142c4094c25977a3c225fdc2f3069a0eb25fcc6b104560b7a5f9c43d0b9e0f725f8c5e50f2e1e3c8d598b30ff12fbe02094e497cf15842d683c100692f9688198a521352f8e1cd96d484b709dcafe85e5000a000412d917d111d2f86987821f2c112da61948b6897bf4bec7d14baf81a245fa5d3cbaf174d2f761fb843e9007087c4014bdb883a495a5ecc4192ebd2f5e3b8944f03992f562a595ac977b0a945248bbc976b2bd43a38ac094932ee40a48fd5007e05545da8a4897a31cd43b84bb58a963fa404f8399106652cc18a8b551ff52d2e31787709493400c04f881187324b8a35cc4190a62495a35ac8791c510a960ab82a52f6901fe21f807f261d0a960a48bb5054a39da334d1850bc61fe400691a2854b05247ea85a702923f54152803f0d721ad4408803f0d72584c7b5930f04e63fd47fe8ffb0cd24dca408c149007e3f5415286b90d6a584c7fa91a51ff91ae6b09936d1ed629247fa46b582923f542a48155028e1ad47b58fe91b163634800946f018e4dac8c197d68d6b05247ea9613007e027c3c788191fea449c7fd42a582923f540aa8147054a1ad435c8fff2c261904408870b1fe23fac8d28ff29023152420486412c263c84ba784e7093e1284235864d2bd21cb48008b4b102240bc8d29010969740248d29026902314bc38d8d151a0e1adc230900a8d731ad40a48fd50a922ed40a3978d1cfa39fc385962f2e9e5c7c73d84a10c9a190474195e90e5a3a0429795628d6b2ed40a48fd50d72169e204854907b610fa152cbb502923f542d385490d6a0a9435cc64b1cfd1ad63258f748b4f05540a48fd5176a2f5420485490136051c2d383bd2c26348473e8d231cfe399c5e8870b2c5e025c21f806b116a5194a778e732e9e5c7c320864d3092064c11c84a1009657a43968e83175a0a8c1d182288b4f05247fa81491ffa05540a48fd5176a2f547b581491faa2ed40aa85a70175122635b84888b4f1524a3081470e161904326974f2e3e127c25095e908d61cb42d786b52056169c81945af8b5e3d8411691c28d6b164435c8e83205a1ad497246b98d6e346468d873b1a211ad62c884611a1a34246818d0b0e761c7435a86b9090e20445a581b919812f5673a8f692196584c325930f25ca4db4320864d1fd63fc47b095bb276a431c7f9964d219d2f4e13b91ba976b3ae45da4bd18e16548c200974e879b1acc35883cc979f1c2c3818650976b2ed492c4bbd82923fda5dacbb9176a05247ea8bbd1fed2f3601f823d1ce23cea5dec055007e2ef404f8793249e2f347dc8f72979b01348e1827325063ff25dec4090a923fd41ea843e976b05245de8bb49793345468b874719912ef60a48bbd191240025dec10d02923f5401f925b013e0e64a0e88331ed63fd47cb94b31ff52ee60a48bb582ae3fe25d7cbaf18921ce46234baf8e821cf46334ba798d6312c3a38c6897470bcc17d820c824304843fc4b919706098c46f4b898d3611525c1c6fd0e0e4b2a5b6c4910dda4e0a5b3d1f705292d9636a92e696b70b4c162825496b31454a874b55893a5702586c52909225062554c4a9027d2a66294849129fd2a5e9d9886b10ea461471091a30002027a54ac52926b52a4e11b8f0a83db55540f6424f85f6087c1274a91a8b2061424c80d12fd21e72533c4a5080d295e4d78b8b171e1cfc5c449af935e2e9c3a18b9a935f1d043a58b9e929b61240d645a78a5e4c2a037c06f0b4e0f424a4c591127309e4abd487b8b2209e443d4937808e092cb9f4923882e1184296850491536074aa548a590661f5caa547eb89224894376852b285a21c205fc27d10d6) (q (ReplayFast.packedGroup 6 0xec47918383019618f443b48df8c7a0e7c2e88267072641a44a3887790ee3ccc5e98faa90ef552c13c88768e470ccc462861b0ba2099c13182d705b618f46dc82871aa6251c5e98d748ba3174446f461b918a0bec1998033003e186c1d6835706a20d549ac80710c7a18145c1820f1c0636e43918d528c37009c1c083850706032c1e083bd0c7a18347b6896912e6255430d8c7c866712dc6fc8dfb054a244c1998b830c1a43241cd895a8667244c19988df11f6175469248fb854a23d44ad86e58e8e23c2199c9130dca0b241de88fb06060bd41808333140a266c48680e313b611fc77489e486671b9448988fb06060a9419984d913721d144d844d98e8e1d244f64333854a244c372860911f60c0c18084d905ea12dc199893089b3242c3a388fe86670f041df839b0de226e44c791010e720ccc19489c11232268426c86a5140d24c648986e511f60c0c17a84b72192098c133909f04a63cbc5e98fa71262263c4dc82c9077a038c4d5847f1dd226b2498c4b7054a007c01387470e7a41745048d15238618cc32b48fb8dca0a946948887060a24d447d95e901c624fa489c6e505f62312372c931096e37e46fd82a50dca2e0c864839b0c1a24bc4ad896913ae61f47af911312aa186c4b946e5918a1b9432089130c6612dc1de90eb21ee105c4a38fa700b645b24a3c0272385244e25b88c50dca190487b89311bf237ecacd96df043e0954489967920b9244e13983bd21d6105c7d3805b22b11b9625b8df91bf60a9432b894712261b944a5839b2192098c5c88d21174d244e25b9113128e0a94b6f8253261e57247d3827d1312262c39c89848dcb12dc4da83fd00621b94c3e90c9075a474c1c1837f25ca051468f989b12f11b966fc8dfb07fe0ff400f83bf0f12098c5c895231e5e54d488086e506260cfc7fe8151122526d625b905c92970a944e089bd0e7249344dc4947896e41744a584b72226251c32b84b7077a43ac00f802700623d7cb6487892c5e582cad28f2f22023ff4c288fa692970e3c8344947804e252c13e894692970a94926897c92630f041de82230b5a08ac49884b7004e09dc4a3d1c31f4d12de1e083bd0b6612dc698894b0c1a25ac4fa89470b76272c111893c928f252c30684b70b660f041de89f50b76251c4b4862f0b51251e302860d00e20a9450087410e7e26d469e894713d231d421e959b0cad31d617d8033003e31d410796de9a7b0f041de86b10b5a2e0c69cc2c723a128061e083bd1402088c4a849b587820ef44da8223127527d63028071054a0f041de89f50d6216a42d6862f17060b1c16989fb075a1d044d9494b877a16cc1e084b71a62252c69c85a90c8218bc15283dd139934e615283bd13fa27fc2dd874513ea272c5f989e8929734c425b85b3054a23b41e083bd0b520f041de82230c5e252c4a7873912a134c62d983c1077a34c42d682c7249934c625b88ec94931abc36992ca8fdf0b8c3f749d7b0fa3d7cacd44b79a6212dc47585b511e116e663b82fb1e4618ea25bd5c91a6216cc019801f077a34e43068a490b6e16e44fb89c9110e57a410683dd0b6e275c4e489f907fa0fd421e89e709c608e425b909a949316cc00f8027128a16d449e8a49129534e669889670b6e24ba698c5b30c1234c46928d089a6f23d4478874711b134c62d98d310c8224261de8908939b27344e7873913a134c62ea86050c1216cc1528d310cad25f6639897c9a6325bc4b5895f0e8a10f44b24d299a3a253a684cd091189349e2c88f329a4b0f04019801f28f61a4c2c44d23939216d44e64d218066007c44385d5040d347e889827f1f4d346e68d89fe9a3b24ec3a3894a9a3727f43a389b49a3326a44e68747139d0e861d090589a23265c3a1899c9a1b108c12d4d0b877e0ef4478848708f622e4a7c88e29a1316e44784a499e32022cc4f49e184fa5412152c2a520c5271e1fa801f0159265635882d705b61abc951499387ea007c05783530159250600781e492130f7446e42a5854a007c79a8dd5220e115c480c45311c1177e0ea823723d50a962ef82a511fb0ef41ef88dc8bbf0a9487e85df11ba007c01383bd21e2105c47e808b117249dc2ee90a511e20104243925691fb0ef487883fd077e00c4a7c88e324e21184883910f291614fc28e8a49036622fa2efc8dd30be0a9668585df054a00cc00f83bd11fa270c68483e3269a47242e98993127e08344e389d691fb0ef41528eb51a1624041f18941021a00cc00f89070902242c9a691c90ba623f410688fb138e24224a0c2a5077a342c48083e3077e53e44a0847508ee175c4f649418066007c4ef848113c64d348e485d3132a08344a089e1138f078c8524901938e11d424189c5172a2402685c543077e0ef423590f1304e443a3c4c16b2925177e22882a5077a177c79a84571a22051c0b190f11d6a400c02a803901a204343c445df803e375422b42a5854a152422b83bf077a0a942a1846b0a9243c4883910f08c2114c4e942a5854a0fd421f83db0bbe342c79a8d091572115a684c9d51a122762685c01f004e3afa684c3bf077a121c23d890329f2274a2efc451054a0ff479a94690bbd0a96152910708a60a9422b88e0854b0a940a383fd07ea152468484e30dce01c41fe83f5005a381cafa803f223217949464d09854a058c2a483fd077e009c1de8d090366) (ReplayFast.packedGroup 6 0x17762ea88dc8bb3078c849816f206d162e1b082a50e9257244a185d51279118e1b08333117e00b4152858b078213742319725096f279c3a589f688c70f041df86ad096e279c3a1846313f5162e1b082a50b1627e43a3874913ee279c4e485d5877a175c21e83dc8b170a94016811b06ae0ab21b0c35711b10cce45f836106ae0ccc4de802d0e260d7c4ad433386ae00b4152858b0666046c4d98be50dda02ea199c2a5005a162c30d924506ae0ccc25b89b30bb2175449d45d98bba26a2199c2a5005a162c30d924506ae0ccc1ab82a50dce34742ea82ad136517560f1895b06b2263a2c5c2a5005a491437383570066007c2c585d506660ab466945d5854a00b41ab89b90e8a26c44d4843d0cb1162e152802d248a0f042c58c59054a00b49228033003e5724669458b8066007c2e685d919a515fe2ee820c86c322fc152802d0afe49141b083590d56162ca3182610baa00cc00f802701761bb47958bdf1c6e470c2b3820d06061764921821f26d20952355c6e50549186e85086ed213517561de90ed0dda439a2c5c02d096e0a9405d86ed213657242c58be50bae26440f1893c8b1725142c585d71391162e00f802722023c6411d808b1d550d86152802d06c2162c25b85d501761764376909b314a259a2eac02d054a02ec376909b005a12dc497934d12ad0d86152802d248a1b9c1ab8033003e175466982ad06c11756019801f0b161754909820e8b170a943a3896a8aff22fc47a802d0e260d7c46444b787821a4c2c5446380e21bfc3a843978d2a11621abc357072e0d5c1d783fd0062232444f861a872f264c1d7435786ae00b41fa801f072e0bfc2eb85c308c6264c056875b2dba48ccacd843f0ca9118e231802d072e09bc01983570b9a007c2ec91e088c70d5c1cb85d712bd0e5e1cb88c887030e041424397805a0e5c2318713003e37541374463872e0d5c01683f5003e12dc23181c3015a09ba231c2a507ea00cc00f8463070a0eb421f85cf174609aa25bc39700e20d5c01682a50066007c1df8655096e118c35783851ebe0eb45fd82c905fa09bc6ea826b041a15fc965845b0e5230ca25bc0bb07ea007c01383bd250a070c056959311ea1bbc8608f1f2186500c74f4397854a0d341a98397038a22fc46980df11710e5e018835307fa0cf40a1835507ea13a4363899302410d5e01682a507fa00c41cb89931e061aac32c835711920cf41aa81432e9e12da363c927124a1d1448f435786a60d5c0e1896b12de1d144b246ab872e1aac1a988c88d570e5c464899307fa00c430dc33d0286309445f45738a2247b225bc121117d0e5e0168651072e18ccb6e82ff096e09bc46444b7875e0a941fa801f015a3754919871308c50e5e1e083bd1a7216b40168651072e0ffc31d875b096e342447644b7805a0e5c00f802707fe19441e083bd1a7216b431d8385075a0bf404580bb054a00cc8648eaf0dde231447a97e50da627bc5d1439787820ef411189d70ca10d861e08033003e046c2c182b3040d04865dc8bb281e31a6c22c402d81e2190401681210462007c01383bd2cb25992078c02d096e444c07883611f4e09f44674361804e470c078c4b7005a37e46fd8397024208c41c08289050e0b1c69c83b101e23abcbf28263119103c600f92e5037246f2016c02d0c7a15ca016c02d0c3618f41cb80f1128e0e047158f2281e30a94078836108c7118c35589f30e7227c2355c73f0e8a2832231ca0514121cec4f64361804e0d82078c02728525b22016c64b0c7a01c41cb80f1024208c415283fd07ea00b4306860508c657144ab8db92132428cafa909b2c525b3441c461b8bae23722b9c28910ee233a231c033003e581a22ad0c306163fda1cbc0f111b10ba608f8fe8855b173c2e68d1881e31ccc22a82a501e2186c48a85d7139e1cf44e840f18e321ccc09082a50736115425b89010b861734078874913fe27e4156934d133503c622a88f50e66048422a89010b9a170c1528397051e0ba425b85f5077e0ef4489898113d2279c5ff86ab04321a1c2ad86c70dbe15cc4d28857053e217c3fb87812a5203c4231930713bd244e39981210c7a0a3ca708027018a0a244674901854a1b9447a4733854a04841478455072612dc82e8901122625f41c786330e66195c2a184d989b228143a589f09227221c78c88d32bd2238407188b8920312dc152839b2192048422a861b122a221c480873d133a57a478c89dd01c6243a480c96f13361824131988f13f123ee1cd90c88c371d0447d897288ab186c489870b0e0e0efc22a890092271c2c6f68df11705186e15283ff07ea0f04016861b122637347508457309e2382489c39b0549199674f82372125186e1cd8dca8243186c09043338bb626a2127c69b0cc904860908333054a093c489491594121cf4502491382420ccc1528d290bae24f230dc61b0c1a24ba47dc7470e821834506428b87220a2a46fc5db1a3121de13c8c7c8e4709dc7d1461b876a0cca2e8c39b208d0ed62ed88dc849f176c2ec8d1882430ccc15288c505f6186c09083ad070a176c2ec89cc82430ccc462861b0ba20e4c1fe83b500620ef41318353067a050c39188771b6e425c7f1824f0c7a428c13c85e708420a4c4bc891502421f82127c2fb0702087c7918285049e4dac83448778666231430d85d104ce0bec1c9802711be))) (q (ReplayFast.packedGroup 6 0xf742d985c5090e2364016873711ea19fcae688990fa20bc4044801f004e1a4c045807311d623b4464873330ba51f445f88d303c20d64ac0473386621cdc33f86a7113647c43ae945d11f11a4e01688fd0c9e627c46e4487811223121fec693003e009c047808b0ba6161a044c3bd077e00b43a88089087a151c2a0846b005a1dac47889c508ee115c4e143f585920b6412a4089805a1d441fa843f0112121c39983fc890f121c5a68757120a1d5448147578eae1d5423e89d48eaf277c24189d2890f1d843ab89df090e278a3b0c907121611ec48243fd87fa0efc1de846b076b4c1c082851e81130fd43a8843f076a02223acc07307c51d5e23f847d13d91d5623c8475120d1d461da89088e671d6438fc033003e009c0188d0b15d10226044989e8667054c19946e58802498a15dc2d1057501fe03f91cc8dbf0e3cc5f46d3865a2e12363c16f17a91aae1df8a668a7b14f45aa4625876e189234cc6af1b29186e20995ee80ff335c03f45d9829a50f20fdc73703f517561af8c488b9b0bf4417458b81ee2e9226cc4090f55090e140824287ff1a443b243978ec230b21b0c44916b10d5e1c2875685430a84c2240dd8f8e03721a2c03f2e6d049e8c08126866746c48b142e9807e5cca15dc2c92ea5088e1fc93ca83f710ac93740f18a7a3cfa072c3b72da103860c28fd481670dfc179833b075900b60fd8147016603c4070802d0666039422b822281cb0a94016836103f6038439e899b01ca037c48640e5816600b4070899b03f61f4c072402d805a02cc34886ad03f6051c1fe83f50782007c1df80312ee602b416192cb0dfe1b640a182ad977a3c7c0a58efa805b02cc34881fb028e00b41ff83f5003e1c4c38692a105d103c60708357057603c44c789bd016607ec0a3802d054a0f041df8333248a0d94503869505590aee05981fb028e00b41fe83f50d221b4c524870d05865dca078c0b303f6051c01683fd07ea03c43e984eb057607ec07080b301e21f4c4cd80e581ca276a078c0e103f603c40fd814701660ccc01682bb857602ea199c3fd07ea0efc1cb84ea85770a9437681fb06621f54199905881e3243406f899a81c34d34059c2a501660d5c69b40b383f6051c01682a507fa00c407080f105421a741a28143149202cc3a0858b09b2048415d84d7121e12144ee44d9828e271a059c2a10d3a29240fd814706ae00b415283f5003e270439f89b109b202cc1ad87131416135c47f8485135513661ab82a505421a7452489c10e7e26c401881fb028e0ff4016834502860efc1de8121184a0aec26b853f11fe26ac2358479135912de2f2933288c71abc3698071259503c61ab80f1131e118c22b89ab090a11dc47f8b951359118e152835703f601c423189c10e7e26c426b82ac88c71b4c35792cb0d360ab607289aa81e30a941df874101e207ec0a3802d07ea007c156871304460ccc0568cae866707ec0a383fd00620ccc0a1960b23d90cce0a383f5003e0ba60568120855b07ec0a383fd07ea1394156814707fa00c41118755027e202419982e9131a03944d142e986460ba2199c92b01ca24b2156c3c1077e088c35780710dfd088e4ee80e5133903860fd8357054a26e419982ad09ae276411182a503f60d5c4dc833309ae27640a3802d07fa00c41a281430576038448542bb8d3a0a840a383f507820efc17b8a0b05761bfc8078d8d0292354a1a2c69d0db20d1438742ad877e2e24016871303f6051c1ff83f5003e118c95082ad06b602cc090446393b200b40fd870d0d3a088a199c58b0d5e1b4c03892cb0d361a74156c9d9044703944cc41fb86ae00b415283fd078200cc00f83bf117e0ccc1b084630b9a17540fd822309ba137c2c586af0da601c437f89ef0d56083a111c033003e237c156820c83f71734231836106ae00b415283c10446160c32f8699096e24545ff8c73051e34a40fd896a896f00b415282230782160c34c861a844717542e6846306c20ccc45f8357005a0a941e08033003e0ef4106820f044617643a384b709b2346c4fc85b50cb2152482e44b78e960f041de822309ba0d7c25b89e90b6a23ea2ecc5d508c600cc00f820f06c20ccc45f802d054a0ff42ec84dd09be0d7c355c5d128d209ba2ecc3c1077a118c00f85d50066083411185cd13fa27dc2ad89990d1e07841b0802d054a136450287ef0cb21fcc21e885d1a4615da2eac3610baa1736231802d0066007cae4974d07821a4c2e6858288c7118c38f846306c2175619988bf005a0a94478874711ea0a9426e835d0d3a47fc2c5446386c20ccc45f802d054a118c2ea896b0bb205c413645d58baa0a9430dc3610e8e23d22eac2a506c2118c45f833309ba162c35784df005a0f041df80710dfe17543a5896b0bb309c40b685d08bab27544f6848508ee241c5ca89de8b17162c4f9874113d9162e3a587431411118e1b08333117e00b4152858b09ba1a4423185d50ea2490c4a1874312a11756356833307820efc37f82c3232d118e2c58691117e0ccc26e84630ace0d8401682a50baa19cc6db870f06be255a2eac6910d5a0f041df86ff25961d4436c8d1103c6424c19089a50e86269a2c5c4630b16266c4e785d52392253a2eac33303c617542eb909e8bab0ff41fa85b32bd21754271458b88c60d8419988bf005a0a943a4858b01761bbc2ee85d9132d) (q (ReplayFast.packedGroup 6 0xc2c3e88a9b086a10bcac096fb1d5a1494a234733a9861cca49ac15f26c51cce20b8e690e663e3a498c7571f290bb621583c307c2094c52f823d05d924be7c794111cd124b608d94b692575764850492787ee1cac0cd8522924b129c203491fa6da43fa48cd0cd2a3e400248ac6f5219d244e92291068897112c442476f82a61dba487c6431f59112e41985e52492464c59186f31062206441987d708965452486c4a70be2101a484c83300162422485c27927be13f46e949098fae23e2483c41322052416acc8ee68ae315c444e48fda78a240447e49038c923aba480c045012a4f6c02f930f050e41a4163822510da022a47fceb51d3e07545f148fda5b64c3c9ee95f291f70b1c114478188220254452465b85ba0b5c0d496fc862f2fac18b456bab2233f214fc4110e1605c440042758fae105c1db81d529020a7c13a856b1ae515c613b90dd0f3915ae98782730f025a3a249c5f3080d09d63eb924903aa17948c98b232d1e4f7ca4093fd0ad615c437582750926196a47cc27927a923d615580ea91e3469c20348ed85561bc419c48eba44205da474c04520a1238e29992568247048c82a48e181a205fc91348df8daa12ba00fc01f1a05018600f806091bb007c68348d9803e30c2469c01f16c9088600f82208997007c2654103803e040a114c01f04511aa600f86a890db007c436421d803e0872467c01f2351232600f9388918b007cc2342a1803e0a8245fc01f305522e600f966e9157007c9a94637803e18da454c01f251d1b5600f86d4914b007ca2a489b803e33b236bc01f0dad226600f919e912b007c930445d803e1172203c01f080d07e600f81f8806b007c01a48638bca217eb478e8b22ed21762b78dfc9097145c1e04845893e1284a9a96448ea3422c84341238246211420b803f0ea121160918f088f53105c3d4484184f2179c98645618ac218ea3fdcb4926491fbe13b812a82474154a61812281071264041449bae822272095c30b093206149b7879d072a1f5c3f7812a8307179c13e9713235646c43eb87a30ff61f8443c8cdf23464dbc24d82972a62188c0c180590736548241dc833105f210c655412382463df2412c89d230a20c4b0048078a6644f4b0047f38de214dc89c94e887df4fcc24a83ef001e46ca3f7c00f04b11f9e92891810fab21046554757afa2218225dd3df292d048e091875725b64c3c0bf8273097610449e2937f1faa051c0b887bd20be411c2f2976b01a21eca3dec01f278a4f7402f804525b6031c04a91d5305606b416480fb0c7a609225dc757261e09cc96d817f008a1ef4910905f20aa41642f283b7082e2c3482d949f1faa12549e987f9283221ac25d85f88f7b41540918757076e105c3de949f0fa6417c82c904720b61794430849123891f4e00f92db082646a4098937e8f7b1d5c7ea9059082e411c3de84130ed2417a3dec17726fd1d5e3ab8e888f571b8c18d477f892214a4261476987de547a091c77f20de1d5c82a90611d12017c022887b20ba1da420893d126fe3f540a3817101a2411cbb581232e251da682c805f0bc60edc3d58fd5293e1da23d5c01f04f201142f180952d4e547c24a8567208e5bdc8d9903703a649dc125967b10d91dfe83787570f561dfc3de841126fe05c49e28fd50fa64182091c7db018a1edc09147d38f02552cb8990348fa30c2c0ea883310621f14403884503ca0cd614783348f5741bc3ab90550efe1eac3ded1d520bd1eae83087ab0bce0edca298b0d10661f5c9a8954b092a40fca4f8fd48f5740f43d4d54b0f0320ec218477f9d263a448ea8431114a3a123b7c5e7092a0c2c3dd86248edb052c5484769961a416a35dc49d287d156e19294808897156c22586ba8ecb1bbc591476187360a623aed0710f525c4a3abc71f20a91d5601c8f088ea34ffc7844733abc2467238fc0551562221237cc6f50bf23f1c89a46f784fe352c8b946a782fe06849288fd48d274bac1cd92c28cff077410745fb84f208dc45445dd90961f9a2c3c41f076e179c13c88251c51121ec398e5a857f32ec65c847b196d093e44a8863049e0afca3944638e7a1d0458040ef88a62a62075c0ef000603aa1fec4a30df10c9e194832714890c3600f93c7305647b2116c1490ffa56f20aec11f02ba1ef41864227803e089c11680348783007c77295ff0e610ef61db84911cb10bb611c8e98854b01aca3282730bf60f4a016c32f0059078e9d68f2a811358b4b9140338cfe0bb435388ab2b7100c61648d78805b1a2c3f7877f0ded009e24896f6803f00b42ee8027003e2372013c0330059007e1de802d087a0f7400f802707be564c5ca8088805b00b415280310ec61c7a044c8f131962382016c02d03c6236404488e883c700c434881e2877f0d7c90141e383c623a2127c6810b6a1a9a0f1c02d11b200c43a1846311f102263a588f0805b00c43b4802c806700c41df824e806323d40168089003e009c349808b011e01cc5ca803300621dac3b683fd0bae55042c3867d090e63144a189e7132e26c410c85b703c60f02243c089003e009c349808b011e00c42eb95a911c10f061978cd8806300c447840338112007c0138693011e00b447683c1077a17142d4864707b900c624380890d2600cc018801f004e2ba40458b9508f6238a243c089003e009c349802d011e0ef43b7843d17e6) (ReplayFast.packedGroup 6 0x4db402f83b3049649dc08480fd12e603bc79994b30f0a078420b8831106a206441e8461209a14b4245848d14c62b9c1e2805d0d1a0bc42c985750f9e08fa217c5e72d050ece13a936d0766103c077842b078624ac7ac42758766103c04b80ef082e0f0c7318279085e397cb17849d05ca395420382750e32178472886230abb220cb89442f81de398413c852d0c2e10dc324883910b239921d9c0b501de0ecc4b983b301de105c1db83c31cc6397472f819928a620cc41c88431102179c13c935127fa188c2478e510e32148c9fd81010a8a582c55484531cca259c72a43b381de0ecc2178f32876703bc4af8f5484af0f0c091878501de10ac2d983b30aba16a49b682572a923d722d4c0ef082e398c72f85911c3a514c22f86848abb0ecc2d983c3024610ac32b84ef081e0f0c49143b38786048c0778417076615749b68f711eb9157607784171cc6397c2c8945328a220e402688812b4a09ccab543b381de0eccb768f54876710d4418881901de349c20b8dae84af017cb2480470aba5f3c2d483b304ae098ca604227844e2f9a4bec44908d525e60778f3292e73b9c9b68f2c92df03bc773496b861625624b4c0ef1e6109d6b17816304e9248e29684611245259e0a38c8e92cb1284203495f81de10bc795495bb0e63cb24abc45731162b224aac01b270d250e0bf916092630cbc54f47fb81a21fea497d49b02fe1482122c05f048924ae230852d0cae248e2a5870115ca5754235849f09c510be30b842e848b6124122442f882e14cc2178831076e571a48fd24910861bd478981592fe9238e02088e28f0b29343c2490780824ffa3c2d4c301de105c1e181231dce1e1472b843129064db497288311df63cb40bf882b0932248a47fd6c71c392176251816326cd21060ad97868fbf4c64aa6478581de57ac78b429f82ce1f7a077c0ef08220a7c0b383710f092096419924916451e16077829f278a1e1240ec7a304ee61a23efc41106e109d6a45853f032251d408093d881df09d41e180ef024504a6316840681df04a47c480ef156e3e8a077c0ef04eb5f0413a40ef8786048c13a953d01de3e2420b8ab712611f462488529227210d23dccfd702811ea611c97ac84eb0a7c1e181231f1209d4a618fa28ebb114c51c4275a9860a7c1e1875d0f721ea409185b31f12057cc3a811b29ba28fc7d48159110a3e5413a88328f530a7c1e187a9125d1ee614f83c31f1e1ea67c481228ebb530c14f83c302463e243ae878530ea3ea414f83c30246057cc3a8f89082e3e9c2188833249209d47ca87a92d623eaa13ac31f04e91ea67ca86f502b2291432187128f0b1d7414f83c302463e24a61895a8ebb0a7c1e181231f12530c7c74757abb2426a399c7df0c490a7e1e1829f0245177e2c88840853f0a7c0948ab90bbe255402492cf156e3daa2efc71f082e0a7c094816d157210441db84311066492441885e51646595c3738f211d590a7e14f8fff053e04a455c80950bbe39dc02a823d0076466c03c9001249e18fc45f883520062f647fd45df8bbe04a40b6937d053e60c43c28fe28bbf04a40b6937d053e2ae47398e7d0f5218f4740429f817610ac0948ab9053e16cc1e183e102da4df4129928b053e04a40b6842b157216cc1e183e10b664df41299831146e297c0a59730853f04a40b68411012a0a7c024959f26fa4b3c8658fa9113a45f43e8429f81a204a455c829f0e664b3c01b8eb10bbe4282399c29f02522ae4758866592563ea214fc12902da2ae421583c3053e5624c1886650c7a1ccc3c290a3213a424c7e9849902961d72399ceb31d32192447f466587c2427c1298a3714be052c11b8ea4866b3ab4b178e9e853f03440948ab9066a0a7c7c780430bbe1ea4737429f866a03440948ab9076e016c13b889d0f3a1e7c3eb924f103a53b44a78e99214600ec03c85e72e26506cab486650a4a13d414f909c866b04a404a83351f1e034455c80430bbe39a219ac8bf066a427c44e9185213a20c43248bd921490cd602d80d1076e010c49e41298786048c0778ff90e6604a420b83b709762adc24c891f1f4504a602280d12206241c1bc91d526fe431484d814705560c2c02181d50eae3e8c9b690ff093204a43dc87cb2356202c0f2833504b11d5e02183b700b615c41f889428e6703bc38f8eaa85db3a642b78eb081df03bc1e1812312ae475420b8fff0eae54f47f440ef81de0bb44ab8fff10ba3f8a176c0ef05da221441987c50786255c7f182390246010c02283792d7a3fa2176c5b305d90de60b5935881df0f0c0918417076e20944ab80ef12aa3ffc7b5936d08620de47fd40ef92ae20941e1812308261ccc9bf81471ed64db40778ffa92b757ac7344957882e252a399c3c308561ccc757825307c25f9452f49559cee57ac7f14951858a0ad2417c82f2c05253e0219422929720ec2184947808a104c91081770159251699a96589287052c06881d506161ddc3da9070927f0f8452f47fb80b61fea49ec89d03aa585249dcab9259e39a23e8c2771ffe0c2c0958fdf2216178445247338786048c20b83b70e663e243e8893b0bce514c2fd883327fa3f8a49dd8311f121e1431e90a28f0b00ec0ea919d046e47ac3c280d10f8a5aec7f447d1b0623e2474c8e771d3e056402182ab092a1f44b7b8eb28fa33a64c188e9f1f1239dc697946f0b1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x201e4038f6b0e3e3e52403c453100d259e246841326fe051c0228379157261d4066896b214e430c802911d05560344021845312cd25ae246804506f22ae4c3a80cd12d34304873871f1fe912362468fa1091a25a4a3590991e52250487b4963a35a457a485d169241e43d2246c48d1216258cb178ee71f1e3e94483c419120d258e4858969091a33044c2863f1f1e3e547b58fad10225ee2485c969091a3304a358963121658bc20e89972ab225ac7f1490bac5e242a4b5d4b310624614514490b9e5a3c5c797852d0472242c21b496392d21234660946b12d625bc45f853f2d161634134863f12b2258c7e98539128244524b7c41d132e18fcaac90931fc625bc8524997920e42724b5cf171e5e3c7c77d8239132e3cb445f968b12d5265e20e8185132709dc9fa4991a5ba443a246c985091a3e8c7c7898f8a66263696a954c9313121456d448d930a10744c4848d2c0125be0a7896e931714cc96a4989920e426a4c2c96928d618fc7738f171e5e3cd496e82391215260693d92d892d303344b490e492f34ddc802496992d203347938f9f212e0104aa68399106625e4a5990e892f3103c2f488991fea09dcb9e962f218125be20e85311f16504a4b5c2690b1a25aa1efc2ab02aa0f7a4b4c0cd21ca3c9c84b8041013e0e644198f9f2c02439a4afd4b3226d250611c8bd2927b08e421a890bab0620e244ec17b1df222ea38fc0d10e3d223e20c841d1f65094602f9849059203ec12891bc900b0c2c19bc153066e5cd440247bd8d0e20523d0cff721c243d23bac39b11d91c7ec378caa8d0b010c15594c50f5a03b210ec21d04a1177613196388aeb1b548f94487881e128c46743df928203b20b9c17311750f1624c888e819b03348ea83df078617a42ee840f114a18f41e243df87be017478683df00ba3d1c1ef805d090e0f7c02e8d571ab20334b3c849b1dd5033606685dc88e7103c15e86a30e0a13aa066c3c300ba0334239457187c22fa2239c63d1215033606683df00ba1c7c55c8f8104b32ae43de40cd881e0f7c02e84731192033424d8774819b103c464805d21ea017412c85712076059c066457180ba3c3212cc4a30846103c02e982302c64d9c78d8f4f08c214bc0ea889d0ae209dc3ce87a107e21f5c427850504b205fc184881688e717a420783df08e615d404a88a500ba1a143bacec72bb242ca342c95f00ba3fda2bac05d1e36576472d447387be017438f8ab9008a30d4861847304ee04ac7ea447380ba0f7c38f85e9081e02544528ab920e90336021805b076e11cc9f0879d03aa09dc3ba98a3019a50ea239c05b076e05fc7ad80cd12790f7e1e185dd12d211cc1ef84a302c654fc9b384710c7a128c02e840f07860f7487a90f721fa118435b8c4f19c21834af484ea87bf0f7c2ba868492bf016c4af447387be25a42ee840f00ba17a4b17889921863e847fb814f25f50f7e1ef85dd12d2103c467849f26da0f0c972819308e618f402e83c307ba4c4487a496980ba415a1efc05d07be3aa2447c30b29790f7e2ee840f00ba0f0c2f483df30e643d446d88a48f3f066c9a240dd846e223c9c0879f01ba01d23e9c52b1e9d158e3e98563128d259e3d380ec8ac701141bc84130ac6233a2eec63d0bb9257eba0932490b3107c23085272c2d177602e90f300ba43dc42c85dd26ba1c7a2eec05d23aa426411c895f2186177431f90fc92bf01744af804506f2415a40ec39b1039257e02e888507860f841298267177d207640e888e91c3520c97288e11fed216642c805d21ed216602e8fa10c7e17d442c805d07860f743ee8ea920ae4db4937854f1599018e16c82c700c6036c36b45dd87361bc429a86b70ec217743a7485990b23ea442c86410d09216642c80ba92574de492848ffadae430a42cc8590c8223fa492ca6d14b20ca452d4923846e297a47fc8ff0826233c02e83c323aa158c485c3e1110a4d222b1c09700be4c3c96d804526fe0a04098817726da064c2b18035120b113406d48ff882601741e18267257a0f848ea8253177e2216bf28ea890b3190438f47cf804604f23c2c457311628e238fc05d1e511a3646788dd19011a1602e8fa08cd71a642904617ae6a1e3a2d4d8852385164eb3c86672cf2233c9b6866b290612ba2bacbbd25f5123613b901c80bb2214419839920520172225c6491e69105e546828f15750f161ee88da876754d4178c2632ef903be440969880bb530c02e83c50786048c4428831103225bcaef82f080bb01741e181230f0a03bc1d943c5a98603bc79580ef078a1e141e1812300ba0ecc20b85b30c2a0784225441781de01741e181230f0a105c1d9c3b31dcd0f160778f31078a18f402e43c58856555c1e183dd078a03bc20bd5511e5d0f16077805d0786048c3c28e571dce354c0239154876735446a996791cad01760778f33076601741e1812301de24141e2842b016a1e1407783c3082e395c9b6805f12e649dc07e84610a5a5c44572441781de3cc4a298831103220e44408833078a105c1db947f08be38744858f2c878b03bc4b483b728a620cc41892490fae3cacb8296b11df63c7ca3693ad0612326c79643b380ba10ac329405d92f20174077890485e303bc20b8831103223fc7964275803653ca02ec71f00b9095e2f68924847f17acb5c405d816a17d41e181230f0a03bc12b8c8b04ea) (q (ReplayFast.packedGroup 6 0x60c482e823b177d0376260809d019a3a9c066825901c6130404a88bf0ae2037419b90d72262402c3f78fb481bb03342608259012a038c45f8571111e027406e833784761fcc06690c1127a0cda06ec167094600f412990d71f6a013c11b8473055624cc06e4571813a033412c80e30982094c2098487119e1eac2b8823b0d2616f4860469381c6121c26080cd1fe915c612c8413119e038c24387ab013a0334260825321ae402c18582370ae116f61858570898318f412c84c10b7a60c481b45bd8982096407185e92c3a0254209938f013a1eac3498e731d2e0c2c2de8e848d27130412c809508264e3c2f480e32c3a1eac04e82532fca3f4c52d44c1813a096426089b104b2038c04e84c1012a104c9c785e92c3a1eac3498095117e08e474f863f1d5a24f475a46939d4a39f41858e8f0b7b05b40a58a328b4b3e9449e8fac8983027412982370f41038e07180cd0982425a26dc6e31c191306260809d01c63a62260c63d1346038c84f8f8f007660e2071c0e304b226b434941eb8e0e19ea071c0e3013a3aac04e82591352038c20988c903d639dc4178e6883d7027412c8693135217d4aab80e304ce18f420985e9012a101c252890d0c7e598cc1882e72cba163c2d2867b0e0e59142b3843710721dec75782390b79038e31e80e313360964209869304ce18fc4d480e3013a629c88085e9012a101c252890d0bea555cb31983105ce163c2d2867b0e0e59142b385bd0ef620e421b83a1220d038e01e8259082617a404a89a9080e123c46486930c7e099c26d89670476554c7d68f6b0a6e15ac975814d001620cc41a88430f8a493c26084c329461b9c07196450ace07aa4b3cfa7222a013c4b344db813a09644d484130bd2025426d84069353027412c8693135226c6c188e88935b60c409149ababb610da4d4c2590d2626a4c18905893530964349983104b21a4c31f863d013a155431f908b04ce094cbf28bc292470e6c96247f3911e3eccbf2804f22d91a4e0668693013a3a9c31e8693013a094c1f089228d27027412c89ab135a18f44d48e9f0826232404a938f091e3aac31f87f304721a4c75a47f39cda39f476e81530fe526b604e825913560254209938f0c7a0f9ca7d8515116926ae31e89a9013a3a7c04e83e71d5618fc768854f1d6a3144378860d19cd26a604e863d04a65f943d049a78e920c94867499393262fda4d2c7393121268e04e863d1343519431882e689b70b9c31890910a2a136a4cec06b28ca22d43189668933757647d149998722515a12cc63d04b1265e998938e864329cc53a832114ed264e60d873d1839263618582690b1a2eea12cc259013a2214471c2530f430f9c52f425984b23c5c31e8259013a3a6412c87a111c6427caa78f8e91c700e404b88bf23f2427212cc09d04b203344718ea6927b0e6c29892c491c70964471863d04b2027449e8e6912823aba49ec7a119820964207809d012e233c45f848f120e39ec76c92a504e659d212cc93d04b218f44c684190f42330449e803d13265f9477392311df5264e49e898d2fca18fc79a8bd9107249ecb428294931b263449e87a1013a094cbf288c3117e5764777498d927a1e8404b88bf1e59261645f896b87ce236a49ec63d2fca4ce23d0c7a121361e849388f168f4302744c98eab130a1e84027933a8f4326144c9896b0f42263431f85391f991e864c2893d0f4125ae3d08985132625ac31f927c92d725ac31e8fc892d75194139896a932749c44c2498f8a320f4a4c5c151092a3aea4b5c04103aa4b1c92b896b0f2d26164718237013a261452f863d07cd261604e863d04a525be22f850292d70fac93449678a6e15aa4a6c1592f0d238e04e8e568f431e8406690e68f43263c12c43378c7e43c212cc0cd1e4d027604e8259066d094602f80c704a21d8219bc09d066e3ca482b8563a9064db4972817f0f410cde04e8259066e0274471894d012e51ac02f8562929b253481b936d25ca42740bf8f1721363f8c20c852902a249540019226929b520c81b48e3819a0cdc84b483b88324fe22b1d2e511c6470a19bc09d066e096612c85628ec3253406243379076010419b809d012e1d849b688bf1faa41644c598428ec320ec3b0809d12ce24f4a35805f012e4b948e1910111c75fb41b088e292cf20ec3b0809d2a9a0e64419893d28d610d4884493dad0a4a9241dc09d10764db4784483b8ec20cdc04e883b1e1251ac02f809725ca470c0c98f2b2fda127c23688e3a97e51e41e9483b9e123bec05a8973102320ec21a476182460cdc04e80cd1e4e4b940bf936d091b3fd487090e8866f02742439483024651ac19b81a11f6209cc82e92a51e110cdea4190591e12416cb23954c813b027419b9056813b0cdc7be848d013a0254a3583370ec2330445f841d206e417482d823901c2264a3b0c09d091a0cdca35905d083a1d847ea894b20b11d8620988c920b240dc49e905a813b0cdc81b88e3091a1d84660833700822ef404e88110c7e418a471c3371e111d863b083371ef9201e9db83d28ec30cdc81b9059066e3c2420e88e2891b123406690e4891b048c19bc48d082601149bf814706f22ae4c3a80950bd2259ca3594fd091e18fc3b090c31f42115487e90f31fee09dc19b47618ec21c7e84d90930e3e3f8a3b0c8071ff2431488091070e4608e43b097350fc1) (ReplayFast.packedGroup 6 0x433c27d8bb50fa106e62f4860f03ee226434483c108c6433a06ec63f00da472c8e989d9013a40842fa81b108c63f5c06e8ef9138106c68678259025e28d452281f7065e28c206ed1cb16b6474c04e80dd028251d41fb9645078207dc2318689219d04be8678259145903765ad809d0bd2259c09796450286006c017820f05ea0372097cb5b23a6183c0fb938f0d1204e442590cf0442478c231406d93b218fc04e89d700da3c642ba812f116e06e49428e2505aa0e141bf80810ae609d409e412f813a18fc0368f1913ae04bc0bd81c1036606c4b229347028a3f5c453846314fe26c452a41b1825e05ec04c860f271e04dc2f48899013a01b431f89d70382051c44e89c503620e5c3a5874515890e5e5578ac1064a2bda097c06d013a18fc4eb812f2c8a08249a38697145a3be409f8143037606447eb893304b226e2097c06d0c7e17d4307812f1df23c6445d89c10f564e3a097c60f013a18fc4eb85e9113258ac3078099271e17a404e896700da18fc4eb9021031e04ec09c884b025e0bdc9c6801e825f027431f89d700da06ec78c89da80db0274097806d03931834a15406d825e0e4c04e863f13ae17a40e4814702f606d49198099072e183c036938f11321a5c09b889d154a24944d881fb21ee130476f8ec70a563b124d8d115047a3b4487e489d89f626c21cbd64504124d1c059814480db027431f812f039205ec04c92330bd2183c9c78899026e12ac4098397026a47040368c32872f18fc4e941c9825e027431f89d713be07244ea889d13c60824307938f0f560e5c781857293c71a5c17980b3075a0e142b949d593aa12a42a749df813a18fc4eb8383037a0eb417982ff04124e4c902860f271e04ec10289db8ae606444e9c9a524de2a924d2d0cf09f607d2193ca3d146628c419384fa8ae73be44d2412f813a04bc99a83e707a218c453b8a55051e29c2097c09d0c7e275c2b9812f039e05ec2f4860f13a506c60d890fc936326c4861412f813a18fc0bd80990aea275c2f481b7025e04c40c894fd0c1e082434b89b9138a276c4eeca770e8e2a1a4edca8114aa16ec88a49b9a19e13ec4dc4573813a18fc2b9857513b3026444e4573813a18fc4eb81d1038e276c34b89d92c8a4d1c5168ef9028615cc4ee49d9813a18fc4eb860f13b23be404c8191031e4e3c77289dd88c6096486749db813a18fc4eb81d1038e08244ec8ef90322153a4ecc60f0c7e22ec9c7850d0a9d275e1d780d502fa28d45158a3f1176275c2ba8a45065e28c434b8a430e8e16ec84645758c1a182c2ba820893af3a1c11e904e93ab04fc0a080b304e9274e44c854e806300c4bc740dd87ce01bc06e47d1a186431c3e890c493a30064015820a939f10dc86149bd88ae05ec31f89a3013a273409a9645268e05147eb88a724de26a44de9114826b02642f4860f003e04d4a7e49cd813201c42b285e904121a94307933129f9272ec20803493932e3c5c687391715271e86190cf0a7226c22cacb7f16ee2df41928b788437086c2ca49c5956a2c041928ac288c7587c231984b1585270e4d18071038e148c05989b30cf514065818a4f0a022baa4d2ca2b147e28cc5218a45148e16ec4d249c19466290c52295cb146926f65e18b8718bd26e66318c610e8e31124dacab3319e30624cdc06513351b3e5af8b9d17362e7c5cc86cf16e9266e3178f2507a51d7e1c883c08a47119425283d30c5e148a2e5d8830c7e02742b285e90ebe3d7c0da863b114e172c27b926f154a431a3afc1cf0ebe0e444cd49b3894e5ab24d8c43710660e640508f1e840b18bc10283d2931f18bc4c7499b8d12266a4d6cad515a61ce456b45bd948a529c51e4337a19e0cdc2de49a997925c54689873d1989268e359965a933b1a94998499b9266433a4b3d663132924f60389465018e18c4b1a4933aede587a3cdc79b2185223e4478933065232fc5998479198524ce5948c9508f2325a447cca5165611e4653482fa99259e23f9c7f3194632ca3f9c7f3065e0ca465447f399220c9464c47d3818e4b5a3d0d0c7219e14c4b9d479ba18e433c2988acc8d132a743448325065e2a6a3bdc2df0d270f9c03745bd94620c9c51943378b7a0cdc7ab45bd82b6053c812457196fe2dec5bc8b7d2b962dda260cf450fa63d1a239d331027d0e365b88b6916d50cde0a98f0484b305540ac8f5683633cd48879871220d038e1c994d681bb58cc052d38d079d027606e80cd21ca18f412c8337012a104c9c784a10bd2587404e826702e21c2cbbe80a5063a0294162837f23ca0daa052c36906ce0bcc8f2409d81ba027412c8337110a094c2f4961d012a22fc209938f2186038c73c8ec7014a39ac0c287ab267e2ea413b8bcb243a0e340d8891c814b0374861809d01c6096419b85e92c3a39e44428253012a22fc209938f0f564cfc05243a184ee11ca052cbbb306a05b40358095014a031c06287610206041477b81de866f18f406e809d1d52038c19b80dd04b260c481d433781ba0cdc12c80dd01c660c431f8267013a221412983a104b20254209899d271d0e862aa8bc3074243f2071c0dd2132096404a8413271e038c3d580dd013a2214129845514b5038e06e80e3066d11ce0278427295a1e6c05e4337abb23e82071c25901ba3e2482b40dd8c7a130406690970982096404e80cd01ba094c1f08ea704ce))) (q (ReplayFast.packedGroup 6 0x4cc12c82b920e9038682d80e11ef904f63388b4f1865037604e80a50b02181c03082630c7e17d41e686bf044203741cf813d1c3e01944d185e901020d9cb4b94fd032a00a4955413d873e113a06ec09d04c656542b28581008e037403289a30bea06bc09e8e1f0c0a17a403289a306ce53f401481ff04c60dac1b181c1036e4aac29181fc827b098c31f85e92eee0d9ca7e80290056081c22b939b2a6a1bf44d98729068626ec09e8910835f027413195950aca160402380dd00ca268c2f481af03fe09040388605072e0d9c1b195350f3e281c3e4846923cd06be131863f0bd25ddc1b394fd0056081c22b8605072e06bca9a813d13660d0c48d444f808e01944d182632eee020404543cd9e2a0d0612382af07460444183432188d2035c64e41fdaa6a0c44b4b41f188d2541a040c10f010254e48c141a3a202351c88440a5813a018413185650bd208840d183410c7e0c9c052861300e21c1c37e81fd035207c20fec44f08ca129448e94fd04aa27420f8c5e9013a098c30986fd0e0e01c4464856505960abc33d9471094a148ca7e83210a2223da052c63f034607f42ac809d0aca01841318341204208840d181f10c1618fc2f483e700de0f3412a80a504124cd4234850f0566045c4e1867b08bb0d0c4d941f184c6119448e825503e107f604e806104c60d0416385dd23ae18fc193845703f90d061108607204202741f383cd11b60d9c9c741a38442027403082630aca17a40d183410c2601c438386fd072e113e4b3867a872f1194252851d29fa146c010898e86830d0411081a31192027403082632042113c32d809d0bd20cda1a0c09d00c2098c0d182210bd240841cb8967013a0d9c3cf8340889f598c3464397813a17a41658337866e0d9e2528c7e866f231ca7e41a38442018404e83f70c0e18fc19b81a303520ec41c1934483530bec2ee41a3866e181c04e80610826408411092b907ee098c30581a906824d140d1838902ea0d9a0d4c2c9058a0abca38963d0c6218bca328a4b2c6206a219bc0610c0e408411092b907ee182c3cf834107460cda1a0d38d068214744c7851a868311a43bd4337813a098c18f85f505c2177415791c728e2263c1f38ad715aa2b3c3de8aba864f221c8e58208814b249c1f380a4844318fc2a7809d00c2098c31f8220864317a404e82630c2618fca7e801900560254107813d06ba22ea17bd0172ede5cec3a58b02857314ac83942a195aa2b343a48aba835f00640158c8d035d0966845853120fd07c61fb934709aa113a0d8c8872472082209fc9dd150904f65d08137977a3c1209acb5b07ea09548ba821f0c75018604e91d500c104ce3a890fc81bb01944d1809923be0372030c09d00c216042b285e900e2181c4b380dd02f63be40308609145904be46a88d1065223ca07bc01b2d0d037604c899681670eb40e3406d818a612449e406180da01944d1809d008e18fc2fa89d9025e1a5c06e963f0572198c35180f7016605f40bd813503e200d403082a1026604b409b813d037e48cc4538c32827b118c86789c514ee2a1cae58a74826f18bc39596e0826b027403680470c7e04bc4ec80f7016605f403280dd2c7e1a5c04581bf036607044de40b3826a04dc0f8806501ba58fcb22869713b2268c150813d036202cc1c18140827b266c3dc413580ca0374b1f96451756011c0459347026a04de77c8a2c826b1c5c91f813e81ef027403280dd008e17a430781f703e6007c9c7808b0d52162c07b8139026a2264b158114825f01b404e863f0bd204dc10491cb025e05f40bd8457027a182c44c854f044349bc53f413d813a011c107802f0412091c03285e90c261a9409e81b9037e0eb4c1f92333192172c04641b988c606e209ec07100ca268c2b2899b1fae5d0a097c09d008e083c0178209048e27642f482210c161b541029295025e61f41d683410c760e0c09e8ef9146e0f2ca7b412f825e0bdc464825885ef153c937973a84430274023820f005e2eac10485e90c26591404e824704420ebc7af83ad307e632438b8ef929ea0cda110c09d0362266c7eb813d06423be44e3413793b201c403680651346027431f85650c1e18349c7813702fa05ecb24933108ae493435241378c7e01b44ec860f040a4e3c306807100ca268c04e8565026e07e422691cb0362216c16a8457133a036a0d8c46303610816032862f08ba0f4a09bc60d0c1e0274036804700e201944d1863f0aca022c106802b08ae3c649c789cd0d4a3be43d585730d32153c19340dd808e091c17b808a80db18fc06e89d90c161b548f9938f0c1a1b9c03691d30bd208140a3817b026e226419087d0840b01b45ad89d901ba182c9c7863f0c1a027436a91f328e208148e591d3025e088412ccef9146a290c3a08a46844318fc03691d301ba18344ec860b0daa47cc0978b5b271e0274a3882050e22198c8e585e91132088412c81c723ae3bcc48e425981aa155452b422182760c84861854f0f4107f65098a85090a29ea0a2c7e92185037631f806d2396474c4ec809d0bd203740bd8145026e3f5c09994fd08c6183c0dc82f503fa12f412a41b9a19e29dcba28a86828b03740bd817d0c7e01b48e58b5b23a60fd44ec809d204217a44b381b92c8a08840a2801b005e083c34998588443051c0db812d0322088434482f503e207f49c680348443) (q (ReplayFast.packedGroup 6 0x2a7c18f83630d1647b440a8ad680c32b5455d8931218100a6443882700520d8c8604029910e209ca6b401f8c7a17d470f8061003e22fc052809d01ba1bec3828029093a01944d1840f0aca17a433d939b09ae0e5a06ec5f51c3e18fc030801f117e027406e88f3026e56d446b88ef0e8e418a06ec061013a007c05280651982592431f968b2c5e0eb406e401f80e2029403289a3013a011c030840f0aca17a400f812f0e0a1c2c750802b0c0a18348fe820e825f007c097863f026f029403289a3013a071c030412f8c7e0274052804700ca268c0308ab9003e330420785e9026e5fb4014817323de592478183ad05aa0e141c1812f250a48cc04597d9035607dc0ff41ab92da25c486390cf0a021ce4479412f80ca59241d683851e0647bc27484e3134a58940974173808e103c13182f102de0e7c27584e9010206f404597d3020e5a5a09bc01f014a01944d1809d008e018420785650bd2128424f88732a6a0bc43098f03026e4a1426494cb011504de04e8061014a007c03289a30942127ca9a80471e0617a41789649075a0b5423683832dba204c41784f7221e17040fa853904ee3efa00fc0a5026e027400f802b0356011c302860d041e082c17a963e826f18fc00f8403012a06ac04e8061081e17a40b981370c2607c40fb8203219e235c479832f11a1080e04e95b5012a018466089bb1fae07fe097820283e30274030840f014a06ac00f8095080605cc09b802b00ca011c106808b19d24acc27541b9ab4e138a0b9c17300c104de00f81ab0c1202742c086bd005602940328061198204dc0ff81b929ae482486741b9901206e209bd649008e4d7a00fc09d014a01944d18061081e17a42b28ea129fa18fc10288730356330420784a100ca268c24f95350c261eac30d85f503e2080c09b86a3003e162cc20822121fa0a1421b883307323cd4050814f20050886110852510a908864d484cd07360ab44e441378d4a134426485710fe608840a58136844314e45de852f1e8d07c625080651346127ca9a87ab0c36221c92695e91e320b242368221219e223c87e81f1050b14b48874221893e4934164846d1e3257a444382030736223a101c4fb139e20cc1cc8f1f055a02820f8c7f3099a165436983230662324a0d5c0a500ca268c04e80610aca17a413182f10b0206aa0f5cba3075e5a2c1d640a580c2261405240dd917e58bc29f968b11ca163446a88d711e618fc4d340a580e218fc04e806101ba02942f481c705963c8ca5d41c78bd20ebc178858104c615940d5c873118e5fb2052c0710c7e03740308cc1081e02742b285e9038e02940f58ea1012e06ac60988c111aa3d947ea8f7b030a3f6a0f5c09d00c233040e380a501ba15942f481eb0c3605cc43987ab0aae0f9c3cd86890d465caa036c06b00d905ce660840f2fda233c0d588c11faa3c447bd814f02e507ae04e8cc1014a103c2b2858110e65fb446781ab118223cc46b8f7b065e234410188c6838f0374030809d0aca17a4178870b0b02071c35686af08c636ca06ec061013a17a406e82f10c7e07c40f582c3059a0eb20f5c06101ba18fc0f8809d0bd20bc48e981eb0cc60f9c14283ad05aa11b41e78017004200949c986a90d462b245658479143507ae06e85e900c20274178863f03e2474c0f580a50aca21cc8fe92052fd907c604e80dd03d6018466085e905e2029431f81f1059a0a3c3828c1304410a3e0f882c500c2037431f924d013a2d6c16681eb0bd20bc466085f5051e197c18d83e705610a3e04e8061014a159443982212fda37fc46588c3051e235a0f8c071013a03740f58061198217a417880a5081e18fc2b282b303ee0fd48e581f10806127c4398ee51d4211b4352813507ce1324a7d925e83e333042c685f503e10ace04e80dd03d6018466085e905e21634052863f0bea088438283e7050a4934158caab15762b54ae58ad2850b198c16482b108da4e4c1e74221813a01842b285f510e61af40f8d7ed11de235446b95cb0c1a23ca0f5c09d00c217a4052840f0aca184c03888c71d41029616b80a481bb02742c080610aca037416b82cd038f21cc4b597ec81bb02742c080610aca17d405280dd1c3e21ca06ec3e700c2236cbf640a58bd20b6cb3182852975018604e856500c2098c052804700ca268c06e863f2cd6071c110855903e206a41d8838507060c44453852303d507c604e863f0ab2011c131966b00ca268c2b281f10e560c44159867b08ca5682159c26305661c1c1b18389114d07c604e863f0ab207c4123804704c659ac5d580651346159416f846905760cdc38386fd0cf612941904337ac8a574a0f8c09d008e098cb3580650aca177410482b30116045491f84690cd607c20a1c1a90c7e3c8c0d4863f04c607842f48209268e221c906833b069e186cb228143248239043674259826657ea0e3c09d014a011c030826301ba59ac5d5863f00ca268c2b285e90442115c193834104b20cdc8c182df038e0654955802f041e48341a789c2866f1cac0cd83110cf61194bc043118bd21bf418889b2838f011c131966b175601944d185650bd2460c16f8195255600bc06b820f0cf6071c37e845c85732bd44c48a2084b30acc38386a483fb540458f40dd814a018430380dd013a098c03289a30bd201c419b40dd81ba027403082630c7e06be2aa8a7f0267) (ReplayFast.packedGroup 6 0x294421b413f910e48548f486910bba0824388861111b9037630680dc820f236c3a58741159a231456b40818bea033400f802900421834066801f010217d401480210e16062a040c5f5019a007c01480210c1a05cc2fa80cd003e00a4010809d027e02042aa860b0b2502060b981070bea033400f8029004243c404085f5019a007c014802123d20bda09fc5f5019a007c014802121e2041c8f4854f027d05ce066801f02e6062e87890c1073629da0b9c1af0bea033400f8029004205cc1ae90f10a9e17d4066801f0052008408391e905ee26640e641738a9e007c04e80cd0bea00a4010810702e6011c016820f03ba00ac2fa80cd003e00a401086fd0e0e182c08391e90bea033400f80290bd22654203867b088a1124c264173a3d20f845ad945715a62aec56b874121e104fe1f08c5118a61d2c6214107813a007c2fa80cd00520084306802d03e203761f08a788103515c1c88061871e3ec2016c5f5019a007c0148605004100a6aab8e08804318fc06e80cd003e02742f4808100520184309826302e643c409f801f013a02040168061008e5964010802527261aa40484081805218244638106805300b40308029013a181c040813780be4db4b3f83af03520ec2040c01f07ba027400f802900c200b402386070c1e3c0c0668413081e02041d790f10352294c1d8924106fe0e0c102834f29ea51d472040818c0e00b404e801f00520184023860f17563c0c0668a53048e43c44d686af0e56460cb08402d80c200a400f809d019a17a478183e5035600b430d861304c6474c1d781372c76236c0c588c503fd00b60d58029010200b20d5c09d003e0f940308f03019a181c0d5860f21e2080c4d641ab8c0e104c00f83e500c23c0c04e81e1019a17d430a8ad3159e07fc34086330c5e2a3410d8ad08103007c04e80cd0101062e56a8acd15a61d1487841739a72209c3ad82ff0cc25b74c06402d803e0f8401640618c7e037403040d781ae19ea083c09d0052007c06685e9080e37841b340d7848e0904b4b98811c2a460c23380d7020d050e0919064826f3d8460290ea825f0664b8340819bc21a32030c01f005203342f48abb15aa236c53c860f21e2101c150873d0a162b5a016c09d003e00a40f080cd0bea15ec2c0860723aa00b434c88db112900a631f809d23aa00a404e8081025e121c030805f04c6007c06690f12386612431981330ec259e4b2486ad075a118a099c05f018a612404b804705920b7407d810303de46f2097c09d0102098c066801f005204dc09983af081e01848608143025e0f747818ad50e8a2b4a0a1c1c507ba3c0c048813f9ebe26b2097c12f110e0bfc6348aa4826f44947a18fbb04ee40744af41338102033404e801f04c643041cd83dd15750206014840f019a007c87880810bd2184c2cb801f07ba04da097c8e5025e07d2040c5e9019a007c014840f013a184c87885810af63c5423186af10e6482444a4029813a475404e802904c6007c06690f103f643041cd90e70de22b1457b83af038629148738159218100a604e8061008e007c06680291bc206aa014c0290bd20184039801f013a033430a817323da18cc317813f0102155409983af0b72050a040d1ed027e3a8c32f81b10ce20e14357964503c217d487881f101023d7cb4b818b08b60854110834f051e28fc5178a4314821a0c10dc5b5043508861b481c3057104fe1108887027d07c6023894482e7033400f809d17561014023828503e20814443817321e10a3e5de8f39029a3bf2142c0cd003e0274878832708c50886a6b9813218107ee0fd90e4842b07ec79b911f12f23eba102c5e9041e485c2b041f18bd24d1c99a8227070218ea014c609005106ae1ee9050805306ac01488130c0e231c44a4029819a027400f858123da00a409fc13f21e106ae066801f1e2a43c41ee89ac82e72a1454387391511037600f83dc80c3007c04e81e10bd217d430a8061081e0f840b980dd0c2606ac3178633159e2b54102868703ee07c2102c3e1159e236c54f868f07822d6c0f841ab819a007c1f090f1135a221c781809d003e0f840d54173a3aa027206ec09d0b0215ec00f806107c2103c0f080cd0bd217d406e88db005a1abc4398406805b07fc4438827005903762c0857b081e233c6f0887280c3007c1f28060814b448429b912880c305cc04e8061003e033406e80a5070a3a8c3378a7904c6216c69c928721d5029606e8173013a17a4030861b003e03340ff80a50bd2081417d82f304110816635813507621f4c3588c051c2107fe4d691251e863b0c89d954f1f7503760b985f501ba07fa101c0c70c66470ca389219266907fe04e81730bd2018430d801f019a29e4052c263135a02920e3cea7047a43aa052d125225e3d0c89b80a5219d05ce00f83e5110e0274030801f019a071c8f6817304c61d6c34490c0838f0274030801f03c217d430a81c705fe209c33e8661064e098c8e98d392dba16b40f8cacf127e2a3410a932f15a1071e04e8887035707842fa802d95aa2a7c56b8abb0d921cf40164173910e06c4104865f16b61cc2052c15b08321e62030c0cd003e43c403083e10c0e029409bc8db135a04be4098894814b018400f83e10bea029406ed1ed05610296066801f21e2118c030c609013a160435f82e1104e221c00f83e1019a17d40308ad51576)))) (q (q (ReplayFast.packedGroup 6 0x1324a9e87a921311326329857121e643e4861815910c221ac43891b1235a242c26444db8ece562a0f3c2ab047215bc0f341d3a4ca21820e3c1d321e63ca426d936d21ea15cc00c81c721f515ce29190f889b73ca47d084db1f423ca487981d321f21bb492941eb8e3607aa2b8c6590032195a0e9d0fd21e63ca40e986490c8643e487d88e11e52379c6f18fa122ce08663cb82190f1d074e79490f311c2074a201c239282d074e7948fa109b63e8487b8f2921e643f432990f90ae2011c8b38d470f2e43d48d585450e4a45a46868ff721ca1254444806502fe147c2908403308200d40e993d68ae33e847948565928242622b0c39b03f5156678c934d23963c54a78442d8df23f1c1f891390859155629c98148a6f520cb848efa85d3055c376916705d21e541f897548a4714d417483f12949144668690e48a174074a29450780ba43ba280cab71dcd0da67cf841d06d10e7e1d1839f05bd13ee87990c3090f121c87d44f7879e559c4e544eb8ade531411c86850f861f1440c886729da11dc2df431188460c4226dc01909af000487d44d5832205860b081cc8997151424e81912916040428e43e5a1f60f9487244c988aa3fba198c331052d13060328289116a52540d9821f01150fbe2f3827907dd12f618597b2897701744b44027804e431c4b48491076e5bdc38f402792d20edc3b7871f004e3fea252d0fb21e6121e7fb846781a24fca22ec42526e603bc41041e38a5a3b9c21b827d283620c4006918526de3bec42e81e2832f017c1ec9663032d116e20e8fce800309f421485e72512228c3ce8000889f3eac8869377200111160ab815521891016068814b19e10fd624c8502864f017419390e887cb3edc7d043cd90461e94a5a439784f2468218dd4b310660e642f2831b013d097e2f28419296620cc25d87d70026097a1c8d46504e62d9a1c1d0971f3e2a4c87743819fea5a548774219a4f622048c2821886ff598c6f0436984b63e7a000c00123450d9e88287332e250d762f28367076e439c11f835d10c644021b3c1d52f790d7613994650e450d4611e831b2bd90d3e7ca86f510c221c48d681590efd0d0ec0a8f9e8683124420c83b72e050cee18482a902d60d9219bc05d1e4d0cbe20c805d064f2a548734323adc622d2187c30f0cd10c8603594952e165b848b5431b800e5902188c3b72a3d0c3e76084ff19bd07a611c856f03d10c36a5982372bb50bd69da98aa85e34fdc21942e3abbe208c3c68d6885c308f4968912a85bb4ec41fd42cb92560fea101c23d0405063e43283648283063c187814085872fac3f642c18f76208a15cc3fb2756483a159c04f18f10ac6aee92c68543109c12d429d8ade4272147cf13218d0a1655b8fa483cf5be43e681e684b30174874423f808a0f6444642278f2e220493d878f1be63e942d0910c8433178c13e8429152e18648d18ec11f6e337ca988621043254a402b837d05810886076821ba756131210ac23d040b09dc101c295259a1f92099d2db257a4f749e28133035907fe8d5927b0bca494c13b97211fbd07f69328b2283f709e4944930283eb62bc39686dd080d0726035871b083214c441881c90a0e20ac139858f212252841e941f1829e028c3cb91ab2e2507ae13c81aa83bb210c45941c980d614c4212871b107220c428388811056163c71483d307e225ba0e3c5e704f24a2435a41c597de46d41ba41ab8bce06acaa541b1912655320d7c5e704fe45cc0d5c8830c4506a658d81fc828305840a0418b89c6070c275413f89b6163404c8406803318f400c4137a60e215209ac1990d4d00ce3a08032820f22e4b3c40dd8fea0c3206bc355264103362bd823e814b1064b93409d80e257d2040c2e3053900b600c986c80571cdc92240298bca31b2010d50d2ae1007e0e08090803318fc04e91d50bea033400f8029004202943858081013a035c45f8019005600b40f540d78bea033400f80290042029437d80811d4643c41ee801f0bea033401480210c1a17d4066801f005200841ff85e912ba314c62a84cb0e7e3142052c0810bea033400f80290042027406b80a50c0a04dc06e40d7810217d4066801f0052008404e80a501ba011c30281070482183409a8351040a1abc06b8c76826b1834c3e8f5f111647cc10240d7808e1c1c37e8351073e19fc06b41078c0a011c306860b03150376066801f014a17d40148021010202742f483e111b618140e38a5f05f6474c1fa8b5b026a1c1c37e91750c16226cb5c8698814b17d4066801f0052008404080dd0462183405290f1218207ec53f923321ce248c516815b1e6d02962fa80cd003e00a4010809d01020294023802d0c1a0d4410783dd2eb209640e2926f15990376016809d019a007c2fa80290042072404040a587fe17d401483e115a6181456781c7127e0bec1fa8b5b22ea2b442da80a4810302748ea80810bea033400f80290042037445f83dd0c1a257206ec081005a17d4066801f0052008404e80dd008e041c04b936d00be04fcb3f906b035206946f0969683531834305857504124d1c464835d044e39045b14107803e0f742fa80cd003e00a4010809d005a020406e80470c1a182c0c591e90bd22aec569810721e1062e2f4820904161a744ca802b03ba095c47840dd8bea033400f802901ba0082052d1211d7a44ec79e80a502e7) (q (ReplayFast.packedGroup 6 0x9c2b8854b00ae016c329840f00b21c0443b961b302e3e547b5814f2e6a45c202dc02d004e15c42a58019017662c402d8f6b01d63e540b783a7039a05fc6a483e9111103ae86d814f06161e5c3c7879923564604bc4405ba2d220ec7d2402d804e2ae47948fa109ae03ac7d0802715723ca42b8854b003202ec077816f299e0e9c381805b039a096c21390f50a7a1aec39283f907961dc401686952b624872077c0190176009c55c8f290ae2430c0ff825b0f2e109c86d90f522d23fda075c0eb1f42439421190f707ca43ec07787a281d73e848728423004e2ae40758f2880b3006402c40898832116a02cc40f0e02152c03882632c5e54bc36394d910ca128424f96450ee21ab4a9a4057804e2ae403881e300ca015c78b805928ca065c139818f1e5e520cc248f1f0472218c77d898d01760064834405995723ca4773841d00b23cbca3583d91e6624e42c7955c80b33b9c13b81d50472218cc0f80bb00323cca02bc1e3004e2ae4038805728ca065c45a8273031e520c4df826914ea3f4c952989c80af078c02b805901123e3c0d88faa8113078c013805700b221dc20e8089021e1924000901d2146446c21981c50a624334b17910c821f000485192a5222502260f180271572015c02c8653017609b432a8227021d016600c946b01761794c588fa7280a3e3a02bc1e32132378c6f381bb1f4251ac5e9827721f608d42f39173085202240d79391260a1f5c1cb864906fa21e402b805921fa05247148186848b110c27142278a960f640b794cf074e1c0c667955d088653641b585c30b3a1a8c503877083c7009c55c81c703c64db4113805d212e241c87442278ac6078e0f1805d04333e7c20e825b000202ec00c90ee83c73e8487287df2131063e2b88703074e533c0b7854b00e24db40e88ceb022256a4a5c936b031e1dc20e3c3371e5106ee7d0856521ed060e15e9207056a0bcc32f8bd081cf0aac0aa80e6821f1cdc1ec8065157201c4bcf809f17b6043c24e957d1346333caae84690b86171c2d182df2526460c18382bd0d462c6a087c78f230a1e5c4409265083a030433496af1d82337c27f8226818314b4886408981760864aa6405b80ca0f3caae922b1695009e044818326da3e240138df11ff243fc24c805b21360c8ca9e810721ce0d9c862405b8112060c013804500b6043c00c841326fe03040f1410f80b6060c9b6802721fe10640448f891ff212641ae9102804f02240c18f8900be011404a8071004e4754191953d2c9202ec07a81bb26d6194cac9918b0496043c98785cf038e612436b41c78b1609d20ddcd8d0ed23732013c08903063e249b6804500b606ec00c8413244254b49bf80c1004e141a0ddc08903063e249b6805f008a025402d80710176096432986552a5a08fcac981c7261e0d3c1d3984925ca582412281bb00c6175c33887350ee21b9cba3823f26da43bc1a0910c869f54b44b483b7004e246212ccf8926da017c022809500e251bc06392db261e064c31881c722aa5c041ee83d31ec611b40efc0350cea077a0e3cdf7102236320c1c089008a016c0e3801930ea48840c18fa31f563dac7ca841b07dd060e22b8289083a21dc54788cd08a637bc6f59105218a060c7fc41c78112096402d837901763e8c29984152a7a24dc7ca85710ca61bd41a7842d1f4a054c0e3441581120964022848707b21052243c3791f1e02ec3d48fa6882b5cfc2e3955c86f3016c197cab701750c9e2b78adc84b30224022805b04b261d491084ba84b3016c05d805d21ce14cc1a141e380ba439a0e3d1691ed5022602d80710112071c795805d21ce0c8ca328197213609cc65041c781124db402d8071038e51940cb88b52906078c00c952d24e2252c77d41e380be025c20a86530c6218b41e9836129f9071e044936d016a016c0e381e312e63c9c24882590032192479985871e6909661db80bb016a25cca4185370faa3bea0f1c05d30e243a20e3c05b066e016c04481c726da54b419341c7a6da017c05a80970032105405d91c30c5a101c24781c71aa625cc7938f2f020e10641db987b27c9071e1978258811302247958fa3038e000488241c780b602247d1841d1e5603ae00c825b0175022602d805d01d63b9c793841d038e3ccc04481e30c920f6479a944d10722204aae858f2ced078e02d80eb1dce071c0448f3304fa15c40f185331e5a151422b988b0512321a044cf3304fa107402e8f271e62194c1ec955d0a66163c0448432838f016c0758ee700322adc79840eba4e2016e0e3804500b63e2407590c32a7a0de487c930f21e63fdc84c81d504e64f5497287db02fe5ff2075c1c700b63e2402f804500e203acac981111bd243cc9b5848681d7071c02d8f8921e603ac00c84a481d743dc6f4865321f2041c0f3909881831304a32405b838e011402d801930ea488427d405b838e43cc7d090f90992115c229805b2a7a05ac84c85e503aa09dc90d91b110d6476c2fc90fd0c8643ec144842912fe2dcc25a91b280b743cc87c90c30dea247c3ce80eb213224dc87280f5076e016c2f2886104ee547c25b80c110d63fdc248817f2362057c87a932328e903ae0ac86f500860aac0758f132d620fc487d84c50c86211c87e880b0ee903ae437887121b246b407680eb241e131c068810921ea1494a1a8ff6899343e47d081c721ee) (ReplayFast.packedGroup 6 0x12ca03cc0e31e1201ac0f680e31e665acc22f859f0182353c0948f2d0c863d8c20c94b30a5a3cd44198839106220d4924927b10a6493c11a8f1f0bca546459191db0d0e1ba479596ef02de3bec24c9655155a097c003800d0772057403c887f124104a607181ed1e6601acb59859f035603046a8805d06fe5194234864304e64ea479a92dd0a721794419883924921f5c93d88531646476c12e8297046a1b9c795830907263c7c0b782af06c9038e0f680c1258e1e5c93d80e328ca09cc14b84bb116a51940358097258e0e64419831520c25acc28a812881c74b1c1cc883301c65fcc20c952d0c862642071c1ed01825194963879724f609cc14b8199073220cc03580970bea5fcc21b831525c21b9c3a480e30846190c7298533220d038e2928199223614cc882849d288a0b9429e961b03722024866826f01c507b60f693151e1107b60f693151e5a06ac0f085b30a5a0304bb0945310664924b57868700d613b4b4283ca89db017411984b327425d92259c4b32a4d07b698a80c10bc6106c035946504e65d94a29858f107220d41e98881107a117c311871905ca327c79541ab80ba06ac2768f27212e43bc01c92c7046e1e5c3c7879324f6461492795a30726141c09184fb03da3e7a283d0e90c861ae487844fba58e1e4c927982f04e608dc01c900d2b4913b606084ed09f63c5c5538f8e89f708dc3c394411dcd07b601e841d009e166c0f68bda89db06ac2768f1721464b1c1cc883325ba190c85244ed81820e4611b839089774b1c1cc8833086210dc20c952d25c2190c3a4910e886b10ac21a864324de10da21ad105086a44320d5c41b0975030602e81ab01823a9a0d5c05d018243b402e80c10856006487784ed23aa06aa276c0c100ba13ae2fd90968357030402e842b1e4e006498a90ee818303040d58eb089af18d420344b7847212da0d5c4d723aa06ac060842b003239a475998291d31135e0d580c108560064264ce691cae000475941ab818206ac75844b783aa607a0d5c4b70182475421580191d6609e42608ead08363a64aa581ab23621c6c3f08eb5052a08e448144c1aa1a3a2225bc0c11d6210ac00c8e5719123aca225c23d1e15108e31c863687974b0421b43518a6626aa060c0bb0796475406041c9a0ba416c1a884ec818303042118f311f5209dc0e44423818210ac00c842310ee0a2422598331dcd112e20d88cd11964d5c538848f0c02183c203442390ee3eac79981c9809e1e44a6940c1817610ac00c80c103923ccc10ccd352225072620d80c108565a3417340c1885600640e48f330072027c1cc8833043254b40608432843310ac00c96b520c2108c88241c98432106c3c58f2d0a5a10dc0e4844a8433106c10c878b1e11086620d806b0856108c3c584311e5620e441a8881107a0864b3b43cb87961994260842b003212da260c5fb046e10ac00c94411f550f2e26080bb0856006421583ca8983130405d44c78f5a0792260c4c10856006426390a3213a14b421b81c90c924292263c4c1046e10ac00c85fb018226aa260c42b0032543425ed0370bf6418225dc5fb0f163c5a25bcf8f3066428a25ac07101e108d6377839b0bf20a5c3a685e1046902fe05f96ae894b09e4b7b81ab09fe4e42243c2732d3d108e21182e488e7509c22c445b87a617141e7442da79a1d82211c40f012e095c00c9465071e1cbc143822b0c920b9a20ac4110946059c9e8895509d10fce2408a2281e310440b68f2125e614fc24e8095256e234c1f280f087df01ac45a8761020a201c08143e58822025445285ef02da4bcc29f8f210446234c23286ba87970f9cb8d4397812e1274b1d863705c90df60b7960e86f30174753436babc63e3a1b3d0610dee40da1aec23b00f50d3e00c80ba86830724a594337929e206a197c46119990a96bb182a486472ef445d4317821a286a189c191102d0c1ebf092c6858750cc16142f384fe4572161cbbd225501ee068814b055601ea15ec387027d09d603588b528ca5254c24819d025a23ea097d60b025d074e248841900d610ac45a958f02fe0f9c0e9859f2ae909a6b8583d284b34f340359663012e0a1c163822b07a63d8c114423584e65aaa004c3b7092a178c1f987b701ca21e440d8591282a4d9430e800908be1c644974227834222d2095c6e1025508662c783d308be327a09fce0d0dc204fa0ffc6ed1229078e2298b6c825f06640628023034a12a41e497951fae19c409741d3883214a4b0b41c7916a05fc92887b7106e10d20e2c14d1ed506ee0bf8472835f3ea49be8f8e832f074c42340f7955251d406c80f7268e0c4cbea418faed6411a0c3d42f1f1d04ae3718406821f017c18b82c30115041e9e1894681d705bc24e8f210a7e4adc37f406385b6018a02dc14b2e26126425e405981a213aa02bc6f50f2e1e5493291ad2fea3c4a016c0472d2e022a013c0271572015c0168323038e015c016832326da016402e883b21d1016602b802d1bd2041c87d85e7064643941db936d21ea520c1a28ff6805b015c0138ab9005a016402e893704323c9a02cc02715723ca47d084d71f42009c55c8f29005a0064a358511017500b60138ab900ae15c42a5802d00b63b9c0758f330ca609f420780590e020a2478f961b1df604ac1858f2d093a55f42c68c2b12ee03be300840681d70064197405b805a))) (q (ReplayFast.packedGroup 6 0x54f47fa90c101ea1da2052d0eb0bea425c129892c8113048c002c0e3014e04a40b68411000a022403c80c10bea3e9c6b8823d014a567c0788f951f4a169420c854b086220cc41c883124921f5c93d8b2305321b9c19284e92902123c00993e2825301e4094803b30724172094c0051ef9029e05380e3956e0302053c0051f4601e40538fa6814b01e47d3836b0181001606080a5047a04a40c7815d00924b3c8238187106620e441a92490fae49ec9278b2305320c94a40800501c5061e094815d00924b3c03c84110112025421584310832416c452862905cd0576052823d00f203042158253030e072420c815c83930304af1909c831f04a4052823d00f210acacf88e2830f17d408d950d312a5afa094c0a5047a03040c381292a1a519413982952d3e1f8c1f5841924920a3c87f4187814a08f403c842b025254f44714129814a08f403c80c120b21794b5a8833107220d41ca927b249e0a540e48273026a4242071c00b2681029e11e8350814b01e406080a522021044053816d28ca0dc413997e516ce427a053c07920b90296035808908565b0c22f96b5030e20d2044c42b018217d4329807980f202942d9805d0182029c04490e904f6190c87885310685022605380a50182038c044859f0c862adc09480c11f5a14b4a5988331072492493d8853031e567c11a8f94831f3eb4b788fa282530a14060408981c6029c05285b3018202240948ab703c201740608fab06d252ca094cfa530664432071c0a7014a093c1868237007a554c7d240a7814a017406080a70c86038c87490f1083214b4a598833249204a40c7959f0eca43020c7c05d212e08dc2b595972d3d04a6060805d21d252cc419884321e2078c87340e3814a029c321806b2d66038c0c781292b3e030482d9063208e52cc3778824831f104404a92fd28ca0d8431694fc825340dc186905a81c70294053859f0182190c30a8129086a20cc41c8831249249ec429882b01c6063c121953d03a6431411a910684874164b789062831f43fcb78910e81c710ac06085f5014a029c321854f025254ec2cf85b300ba2bccab785d70bb62bc457a8a650d0208dc07140a7814a0174053818f21d2090c02492cf0245090e060805d296620c429690970ad6048c0068f890701063e052952d014e063c0f08049259e41842d9805d050603020c7c0a52a5a063c0538411012a03042fa84bd25fa0a940c9836108da5f7420340a780ba029c12190ef04be439a121c0a70092029404a8320814f029402e80c1014e43a4877909721ce14b4a5984910ad6512c418418fa14608dc0aec48728c9029e03580a5012a16cc06085f502ba22d4a32970b309252540c983d3059e11b41b082590ce219d42f99275080e029c67d40a5814a01e20c3c83d193d02960c382bb2b3e029406085f5031e12d419d418fab3e012404a849d0822101c121887705124f44b62818f15150aee0528095030e127420884070bc203042fa82bb067605b425a8f210d8e1b9c060824f007a08dc2fc955324ca5f8c7d6433b81820c5655b8f7c857702540c3849d0822101c06085f5097a090e29f92f302da200434d86d508e502960c380a50b66090c0f082bb060f025424e8411188e101a15dd50d00ba0304830841b05070da4a294243818202941c883b8830f030455b8243030e03047d185e52d6a20cc92491db121d061e0c381e1048616cc43b94a91f460c1c7d541878486061c1278237007a554c11b803d01823e8c2f281d50a665ad49628833072649243e287d71e262c8c0f294811f2a1b9c19d424f81822adc7c741878486061c11b94411ef9061e0c3909a82bb41842fd815c84870294035950d2cc6368418a859f167a0a0c15d824f0486084416f83bb20b20304b5a88332492179443091db0c86433a1ddc5cf2cf5093e05283152a1a0eec11b803d0182029403596b308ca2cf4141859f0c2a2d9cc44827321225f2c63385190c7617c42ed85d7063a4a9c60c8bed258a305c60e86d10e82093c45743bb814a0ee6a869036862b0294a8685b3062a418482c841b03c216cc02e80c129220da6419883924921f5c44081ec862b5434035906102ba08dc82c9491062a20e44c097ca862b524441880c1254e15ac7ea849528950576183909a814b02940ae85b304f701747cf90ef070642b43d188810f3a1f5c924841d00ba03040f081ec814b09ec02e80a502ba3d0420d80c108622424a07430784f2030420d805d2d6a5d84b4f9765106608cc25992490d0e2c8a13dc27b2b12048a0f6d19316461a1c47c81ed2ced09ee0ae805d21ce43bc275825f8836017406081231f1254f47fa8769218107b60eb84b283574ba49c9415d835601e402e842b02ba56240a1415d82ba06ae02e80c1156e3e7a0aec05d0856050c0ae805d1f12439c2ec8ff482bb029402e8f3900ba02940ae86431e85057606096b51066114c25f41298856190c93740a5813601e602e80c10356078403c8f27014a05741b440a5a58e1e5c4409265007201746ed8ddf0b6643a4283841921de178c18381292d5e09ec34384b3014a18741dd83b90e3a5f1a0aec05d00f23c9c98a90ef02464b1c1cc883300ba5ad496e90e72de643c203cc0c100f2140403c9315258e0e6441994b11f564b744874129860e4b1c3cb92652d5e1a1c440927b00ba5c8c14a80e38466) (q (ReplayFast.packedGroup 6 0xa16002914c8507001483b427f800a3ada13dc0051e6d09d6002911c84bf0014762425b800a3b3a12cc0052131094600290b2849f001474d4243800a42c211fc0051e3508d600290b6844300147a44219800a35620e9c0051f8907260028fbc838f001477580bd030e539c72d41878b4e061a0c7c1c91e69061e0028ab91e5102f60c781c7017a3c3c7c181871d1a42042258f82830f42048d2926d20cd02f60e38615030e074c7e48ed30852043401d804f228e1e0c8c282f30179074e7d1844b1d55061e0e39101031e074c30a8187038e439c0f6c4210bbd078e1eb895683a73cac0e3c18f038e074c0f18f8529ce3a3a0f1c1d31efa112c74441d3a0ba3c249369055234a3df20e3c18f038e05b4bdf8ab903a6427c7d38a931d5d074e0b697bf157218540e988770405074e25b8e9883930e6c78f41c7838e072477894e71cc10726773844b1cad071e797818f1dce584c8d28f26831f059c0c78195800a415a0c7c00502462ae40c78fc129ce3b220c7c16d0c2a063c0028195096e3e420cac005157222147858005157212dc74d418fa6fa194a0c3c40d012a011403283d7304613da0b3c00521e504ce9e383191ca504a600290f68247001479440c18516146a05fc00515723aa203cc10d00f5017629d8409093a072c28d81951dd24c1c1be8cad27390036872800580ba10ac0068019000a009c830405d991202fc2158005004e017400685f52aae00640918da31efa3c2404b8107008a104c03c83ef04ea02b205fc42b000a009c02e800d00323df447e8f0880f34754006405d88560014013805d001a0064830405d84fe142c2158005004e017400691d51e11017620e813300ba02fc002806507b20f442c7842b001a00648308939206d017605f842b001a00648309037096e4172006c0bb001a017403c842b000a009c644906108560014013803f205249c49ff878f073241641f48419230220cc82d843725ba1494831872525da31bc0bf922f1fa901e62158005004e3df202ed8b1001b00342158005004e04a40c3805c801b001402e842b004e059c0068079000a048ca3590851ea24222006c00d02ce04a402e818f2b3e10ac0028027024651ac82990890fde09dcc0a80c11faa1494435971902b9063e0b3807988560014013807920b50576208815c80f3107403c400d82520174006842b000a009c0c3c005024608fc7be400d800a10ac013805d024651ac830800500ba10ac013812328d6061c20e842b000a009c81b8367001a12920aec4a302b9061e0b38186826710ac0028027024501b6c5d90ce80bb059c002842b004e36840948095008a063c02e81330aa2071c02f837f0ae2194c96d88e9261e4f741ee863100da0f4c16482471ec611b4016972d0cc619c42e683050b0649fcb3d87148267063c002842b004e36842088133038d063e2158005004e368408d805d030e10640e490230aa210cc418882b031e017c1bf8af10ca62f9496d88e9261e12440bf83dd0c6255d4282418f8856001401381c92046063c0c341c980ba0014022842b004e36840e4837f278a094432941c9830e14b40c7ccb10a5a1064c0a818e830f0014215802720b5059e0b38187085600140138f09038e4f0c96d8fd502fe1f9a0e3c42b000a009c18a418fa93a3e3a0c3c42b000a009c82c417382b2427c7fe804305561254068822082cf02fc0b38129012a10444528ab7000a4bfc7be4167817e04a40028901062905760b384e8825302fc78440c1a30a46c49f694d2817f00142158026814f214c3a740a58996522c0c88313278e0404290408980be03140d391c320d25ea4143407d896e42a2029c6f50556125402180d108a60882002c00506f2001406080a71cd21074029825b1cad014e00280531d5a14b400280a700fa39a2029c0a50112104400280a71cd2014c6968d2f018217d41f2853d0aaa3ad2053c005014e3ab42968005014e3ab420c80bf05e2395a05fc005017e3ab405a80a50182022449d804928ca3a6413997a2817f02941838053800a0304759841b00a63ab405f8e6900f301e4a5940bf80d600140298ead1d66030405285f508560d0475a865308b63a242a580bf1cae14b40028eb308360bc205fd2fd03260d84236844328d1014e0028eb3014a014c29280a701121324208816d10021b9c0028e691a5602fc0604053800a0f0c0298eb281c73a64acf8e9e814b00147558533000a030407180a481eb0bb411c8c1481c7001475580890182029c75680e30636395a071c0051d5a3e240e38e76814f01aca148088814b60547344089800a3a22029c41b2a4a20cc41c92490fae49ec440805280fb60540604079907220c44409185061d014e06082792a32552cb3b82950b6e07b2028d84122d5001602e8079000a014479390eb047a553c941846f2b2e3e7a028c0c1011200e496387970f2646ac92780a5014e08f476f97f32a9e05cc941934100fa0bac95f8d731ade0dbc005805100a61fdc3a4880f0ab60e72053c0c10112029403c8aa71f4d0296052808900f2086498a8089800a022444b8ee681130224052c07908562682044c0051e6601e4060842b28ca0b9c139858f2ec9001603c805d018210ac00290eb07c208f4052804901c63e7c04490e7259e050a044c05d000a030403c842b07c243ac11e80a501c63e7c2fa80891f12) (ReplayFast.packedGroup 6 0x12267568d471d55024e027809283470f5c0d186472a061adc64241e3810614e407096130c8a078c758910b09da44420f1c53901c21914b09808303c6487c150910883c70a8475640838a7219142448f2b0a7203840f180830a863cbc2838e5707c608f43238f350a6a1adc60091cb19c9141e7988f2f1e56150c3238f350a6a1bb435b850b08de141c21c8ce48a173cbc7988f171762046c11c8c152396343a283c46f13d6344c486870d0d36622c67f44898a72191429c81e3010609dc0708f2f0c8e3cd402e85510d6e18cc4a989832b6a09b2041cf271e5a449c40f883f010619147968f271e5e622c244850681073cb4322840901c215247938f2f0a0e449c40f883f01c214bc24484512886020c77d41e38a72191407085390ab2078c795850b0a6a141a285cf2f1e62150c3238f3501931bb435b80c883c715647958f310a72078c28540c995ee56fc57a409388a6024c0648b6c8ab314e407096131cae191410a8f2e8aab102445245518812127444a805c8a9f150c5ee879e8a7314dc75c81228a6f121c070c00101c24182299c1d5281a57e49eb43a1aab633ba070c4170a7209dc0708e89047a0a543f187e10fca1f5c8c2924f231252b2070d05f0bca038482c83a1032a542c0a3864720c614d4a3191db12c621c227dc10d1d290e860ca83a11e1214dc20b8f0904ee065429983d72abe18c4546415d9a8e416a070c00120c203840ae854f032a01cc08684fa8a9f03840ae81951d1214ec04a88bf093a1044a85926d02e2152e323889509ee146c6568443273905760ae8539832a0e86322905c82bb057482d803b0741057674480e1032a542c0a393c51faa05749368e8881c30004070906089db00e41d0c23d07410386276905d1e12038429bd21f1d1113b63228194897b0264251840681c3105c0ca864509da06542048f0901c2127429d905f20ba14cc01f955f097a1794a02929d0c8e18bca7e90370dce418c90595b51375038605a8fd520b6038487044ed832a128c04c8409080e17a478484ed0a67417c68690548a63127407740c18816127432680c08a5b237c2034529a5f643ba28ec3d724e514462299104818314ec06040bf881202fa285ce5705663cb213ec27d087d141e3238f348a0334348734075809e00ec11b938100e913ee2048095114a044c27d420388121364c43801e81c7217c10180e289f718b450a44f78a76127489681ca89db557c2048099094618a4a7e44eb80023cca265c6b7196913262b79774897f229425ec6292abd12ee76d878e84fb191c2a94001816a09f4000801c84fb12c422b8615016a0a2413e44b5808a23aca8544a5896e090a245ca1b087a288213ec27d2ae50aee1fd82ba890f009c1b542278a860644254815f2a7e336a087c353021d04be113812e88e700eca0f446f808e1562202c39b080906160c288ce88b7061446444178c8200621efc03f07bd0ef620f83bc880b0564476409d8c1602721e6c0270a86011c032957707ae570caaf9649087e2f74234840b0ca255f43369174841f1b54386420b84164bc410743839a8e0a12197c86102b221ac43791b121b25f6a145d85715e5061eaef8453021a149c19740e7800a23d421440418082039a0c2c40b003103f616c85ab295502fe2a38708817b10844a4401f8a76200200ec0bf20b202f405f818502ce3e8c30a818705120e0c02497bf0c9e531c1ed824b26865864abf801d003e06fc07e977908ae105c60741878516061c5498eaa8707539c755418787b6542c0b5957f081a608c0c3828b8516539c74e428b881a542c1ed982302d655fc85c9095080a3f9a0c3d0ff218a550c7fc41859e5602fe05e80bf1e12061c0c2418f8a7613644698800830f3df40ca94c70c9e061cacf827d1d12418c85685d125dd061e0c38a931d11061ea738e84830b3c240c28f7c81831364400869b23ba03020c2c185032a061ca89950b278a051c7ea9055175e416a0aec15d20a9061e1ed8185a9ce3a220aec7fb20b502fe05e8187031e02fc325861502da0a2c1ab97bf02ba39a47c782370c2a3e94171838282bb539c13e861502da0a2c914949300360d5c2a481852872057492386d906921a6c327870e830b3a9c7568e77224e06141e6445583aa2f8c12d40bf8682539c05f41c784b2550c183418f817a063c0e340c181821472145c357093a193c325828b00b9063e0c38ee7031e395c1ab844b92b63c9a0c7c3570c2a1274327864b00ba0a2c0b78f27031e278221bc16f0e165d3a1abc3d51efd0a2e2a4974f05160d5c0e641458a5e122a002c005028910d600288848867001447f4431800a332a215c00508a910a600290c2884700147a6441d800a3d2a20dc00520f510660028dbc87df00146d343eb800a37021f4c0051b510f960028e5a87c3001478643dd800a3bfa1e8c0051e9d0f2e0028eca8787001485a43bb800a453a1dcc00520f10e760028f44872b00148a24391800a452a1c0c00522850dfe0028f4686f3001483a436f800a3b1a1b5c0051d510da60028de286cf00146f34351800a43d21a1c00521f90d060028fa08677001487d431b800a454218cc0051d990c560029148861f001483e430d800a41ca183c0051fed0bce0028f6e85e3001480c42eb800a406a173c0051fc90aee0029014854b00148094299800a39e2147c0052009))))) (q (q (q (ReplayFast.packedGroup 6 0x46ac12e830919360d4203cc0390a260c1a002c00500f2059a05ac473001e23e203cc429016a01e205bc0b70ed102d619d842902b6009c05a83cb0bc61bd494c40b5a58e1e5c93296b1015502962f1929a80f3059c19d812301563e24b5886f5060e21ac438849502a646b48d784c3001a149ca868350800b00148ea812302ce0cec21480a5090d00162148027000a0c6418a823500f2108c7c482eb01a21e9c1fd4079846e2ce43cb87930f96436422983de800b10a400280c1016a10a401380c9073a097c13a8f89046e015403c82a4819302d4214802701920f947c4846705310326214803d01c23e24064828f00aa043411b89b72a9501ee11b807a81c309ec11b810d08a635a486880e68193588425c87d8816b10a405a80c1848608fc7c4846705cd02d621480b5073a3e24a8682a52a860e0205ac429004e02d41f28f892a1a0a64aa1806e816b10a42f381231f125434a32827324361f6486c81c7057500162148005004e090c12780a582b600e405087970f2646ac86c9199021a3b52002c09b000a4c12049c039084a12449ab809f00264c0203ac4170175013e0b697be8053102425f400180ea024c027802900025764851404f814a00a4000910501920384049804f0052000407b90cd02aa0b843259112814b024c064804f0052038400091051e6615240b68679082a030486690010eda4432049c09300eb12c422b8029000202d403a409380520004882802900023acc07080c92c26038c0b980e10192584c07180930a92013c014800102c60ff4052864d2baa443488d90ef219a11842978155172d024e06480e10a92013cb1797390125038e0708ab901c505ce0148001177a14a207bc5490e16098cc10816f2e3e5d3c6758844812700a4000910d21de345c800404f8052000405a804f08ae01d6288828910ee2a3a027c0290002013c070833b222e024c759810d02da5efc03a90a2812700a400080e10676103455c80450382608c882878921de400418890cc809f038c0148001222e079c027800100520cec07b80e2809f038c04980010052013c7598039222e0366373805c81270324071804f00520384000961321de00a40008e011c061024070854902e640a4a2181630f1e1a6c22c91850cea03640dd93e0809f024c06480e3017600a4000804f03cf343487741738052000405a844f097640a2027c04f01ef02ec0148001220a038422b85111a8e0ba4886911b0c9e444c90f8eb3079a428c08d8326809f000401480e12c263acc02784092c360b0a071c02909d5024e06480e10a92000401480931e6644146a3910c81930004014833a8127150c19d4029882e00a202cd34d0afd00a605d80c90c8a016425880c90052038432382050e26115c07b82110126089c2a181fd0dea05cc0f3409381ee0844064864700b2024c02180e281670d84224846d1de60b2416a80b282e71bd4229817283cf12c422b8d01214905ce0f3817284230324014928101ee09ac102c02901c2032402c80f702d61e24a8580370c8a038a049d0a51d32024c84e40e38962115c12980e3040a5f942298a60840b3abc17682390a65038e84f82151d31016607b80c90052191c07182050c8a1c4c08d805904a65e845f28913183d016620680e12a16608c0a381c12136431488090e700b23fe20e0c0452a1614740e092a8840b038c07b80292e1a0382071c0f700520324070816b2a16038c3ab8eaa81c700a406480e102d6542c18f80f70c8a179413b80e32bb2217c75740e384ee1794071909e83c7019426140f78052032407082a70092375432387132f7e051c22b80f703c6150c10281fc83c7078c102c6f508a62b820fed0cf0dda34020f1d0c7219e62ec376806481ef038401480c90092375407b8645040a08f488040f781c200a40648095081a0a9c024954702823754323871303c619148628913220203dc2378eaa83c703840248dd52a8e3fe20a0d6c50f56101a07bd1070616132a078c49508a6086c1fd40c9819214dcaec8258819314dc064802901c20a6c078816701ee10a4229810d007609dc19740f781c200a40648537053603c422b8167016a09840f1816b201e0fe41fb959f08ae059c1308579132a03dc18384530281078e03983e708a631320a0c14d16dd03de0c8953f0282084407b40f1ab3e03c2064c1e30852032429b8643009e0d441a184271039078e29b81e3005214dc027959f06a20964213823722d90326064853703c7013c0b38c7906a1032629b802901c201cc1f380c90236094c21a8c03034704a42b78258819310440b683708173144c17840838cc634ea037c02706dd01960fe884680bb179494e402d8bca4b4a014c0bb010600b405c853901c2191c0148eb90c8a191c2a18eaf00ca3ad2014c0e11d723aac204849d04ee00a43cb926500b900a60508029028e46c4790886b2e31017675a85e516464b4c37397691d3d00b605d80e10a7202e432286470a86020c02e802d0a02343487590f100cb14d4064402d80e21914323854300ca0f5cae18457134601bc2a7923708d2460c016826d0351017607085392c2602e4323855100ba18ccad940b98172068c885849b21d9068e05c80830542343487440b9810614e40f181a32aca0134a358489049202d487f84270e4602e20d1c1a309da3abc888910905664402276c1a3243e) (q (ReplayFast.packedGroup 6 0x3c09140938bca218424a988c801f0654049800f06a2089c1b580390392027c08f8737000a0b949e380d906260c2421440d9844e0dac0078351013e001401c962f2ea20364055411f8686027c08f94cf0009047e04f8093001e0d44113836b085215140e48039061231bc7eb83130009027e049822706d6027c1a18643250604a204fc22706d60d3c963879724f64994049800f06a200e41ba84290bca01748ed86e72ea2059a049c22706d600e40e4827328ca00340d792c70fba1e5c094926504f2179419d86430686476c02e81670dde10a40078351032a06bc113836b00720364ba8400f844e0dac01c8125023e10a40078147030201741a780ab0676024c04f819502ce098ca67870b04590606113836b024a047c007814708521b9c0c0834f01560cec049809f032a059c13194cf045b545c2be85708303089c1b592c70bca4a0c3cb926524f646ac2fb829706325a3c9ea868706da07642bb822d10ad003e01c836706d2028c3cb878f24ca49ec44091ab23020a54a988297063208dc119823d06da04a418d85e500ba17dc9ea86cd0d0e003c0ec857710ae1ff43fb923d03024e5218dc34f01560cec2f38e290c920d0a08fc125044e0dac01c81c9063e0c2418d805d069e0cec049811f032a059c0c681552cc2058c5a8932716a50c6e18d8319064a0cac1e3431ba35646c43cb87e10662028a18cd46d04ba0cec2f2834e86130c7c183842b25bd0496113836b258e1e3c40c8273024a577c0064125a8ca072208fc22706d6024c0b382790bce00e40e481250156065418c83431c5221e41cc87d7014651b4184811f2cc20c1a18cc195044e0dac01c94cf315a10a40a381630146185c183412584f21094963928917e221e427f842e802300441f68124835f0d3c13c833a800300040d741c58002071218ac00129b90c460008f78831300040c442f380023ea2178c0011ae50bb60008f9c85d700047b542cf80023dda161c00105e50b060008f66857700047c742b380023e32150c0011dcd0a6e0008fd083a700040e9429980023e6a147c0011f2909fe0008fac84ef00047d54261800239a212fc0011f49093e0008f9e849b00047d34249800235ba0f5c42503d5090e3218342800b00040024227804e06520efcc5b18ae11e423b8b1f1e323182080c10103be4c1a10dcabd158611dc55f4215842a2b7c23f8a1c842b11e423b8a22840f0004258821483f744cc3c788190f2e2204932803f02aa178c12684210b225d9c8d793b326e64d94946861d0d9611042b4856d06f620a20e4c001068106c60008019000904e60008f7c8217213443c97bb25f2042a077c43d19c5033602f9849261e01145f0822680fb4b9402f950b008a06cc5f0808a80c7000430a8eab019a0014108805f00fa011c2fa8615261e61249e68287012e017cc24930f05b60b1c36b8be101160454a418cd100c619c433a844d092501f610880ef22021294077910100be17d430a930f30920a1c115955f023601f42c88be515f503be02f85e30c2a086c98783db17c25c6c139808f1ba200dc32780ef1e3a42a485e805d251207ec210873d2c4503be795918f2a99033675581b12206000430a80050392017c30a930f17c261249e682870456557c06680ef150644042c8807c81df182430a930f00be6124143822b2abe0b1c5f0864d220201f42c88a6915f616ec9268afc819b4c3c115822500be102c9728097008e033401a820701de04e44824207808e0b3c16d8207175617f43508407266224120e4c0011f9600047e481c90c2a19347e68289096e3e4c121826304ca3e642b08eec848709e453841b1800206c40e4864b1f9506c610d8eab0c960f6c9d3807f217601140d88f52844f022cb4d82868437000410ac615000908460008fa2840b0f54b8d41e783ce101a0fec20f0daa5e420f3c6e5038e146a0eec671094e071c1da851a838f129c36d8406838319d42f986aa83770edc753417383ba401a0adc3b720a9042e2f18e2881ef057ca468934814302848bd96ae81db4efc1e740e78812138a036c06d218d038ea27877081c334e4b6d40cfb17210a2064c6c316c5001600283408183126416095de8173163c8fa4005800a065203cc347079205d2002c167000a01e42438123004e3e240b5953d08ae0964183810d08a608dc0a68b092b0a2d7205ad87306fd027e2fd825880f301e40028027013e0f2c18c91671a8e1e5c1b791ab033202d414c986b193502d68b3879321b21e3c8c0879724f6351c2f1815724ce00fc9468453092a0344a5e9251235e03a4076837704fe042c848818904e61efc14a82970fe2312a04fc09f258e114c0ab8d470f260c6c86c83fb08e65e2c175409f813e078401c831f016a047405c85e3258e4a743cb86f30dd649948d593b304f24f540fd946d250607641b6923d0aee20343ff40b99a8e459c1dd8797193646acc3540b581724b1c3c990d90f2e46ac2298157016902e601c80b8813f00e404f8235258e08dc086845302ae4e8a04fc09f04f24b1c3cb926527661e4c86c888124f6178c01c929d0dda1bac379932925060a5ca988295046608dc259841907d6187c8fa845302ae11cc1b98721019e459204fd355078501e600280793062048a03cc02700f20c64086845302ae4f248b34079800a121c01c80790bce09e4049809f0f2e) (ReplayFast.packedGroup 6 0x3b475688410a561c6c0b940a5817e018c0528007800e01f405c8ead0216395a072c71b02bd02e61b5864d04c20dac0108e88800f02fc0318eb1000e0394756811d1cae4cac05f80630bc6098441695e51d4e5194bf582730171047605f80631d3e001c0728ead0922109430a836b04c20a9c74c971b03765bda072c0bf00c63ac42f1861506d6098408e8bdd03d639dc24a8e892c7654349fd82731d4e1c6421080e52c4504761b585431d11001e003843d06d5042e05f8d4700c5001e7588e9f04c2042c75680071cee010c0c68e8880873ab405f80630bc6010c1304007817e018c2f18261000e05fc021c8b5018a3a9c02683bc800f047405f8063092210942f180431cae2ef48b0878f0146000c00392b48087109405f80630bc60dac1538e990086053495d916100260edc3e18ea703d20f54757410b9d62185413081eb1cee042c72b82a303323a22151c36b04c20a9c74c80bf00c622d40628ea7009a0edc210877c83d70f240d08c6f07163ec4c6382868217098405f8063092a3a24a868ea7235e4caa05fc36b04c20a8c0f5831f017e0dac0858e572a863a2474c91d5269507ae27780bf023a0dac130810b1cae102430a8e9f00fa05c415380ad1d32005c0f581d305823ad205fc36b04c2042c72b8e77046a4f44af88ead009202fc74c81eb1d69042e130810b1cee592c744410b86d6098408582a39d5a5184744410b9d120af4758836b04c2042c32782a32f620312085c36b02163a7c15e8eb10bc6185475a86512ece0d5c43596d31d4d042e15e8eb106d618541308e8928c2592c09682c11d5a39dc1ab8eb509323a9c072810a8583193c09642bd857a3a2474f870b06d634bc69683350c9a05bc75a974f03d61004250849f07663a6215ec2790bce0dac1308e8928c21934b258ead1d6a39dc2ae8e2885670e6492480a32d5e051ca1b42a39d5e0984035887b1d4d09a616c80670b5109962978ee284a31094230859126e6208440f8881109e140c28483f102fe50943134235881a06841e49867057a3ec2119d2971645018639781a700c1057e57c843d15ad024e1858092825b05bc20485490ca22f3c36393f1074e12845ee80e117ad041e0e8835509cd03860b786c503a23c64ad494ce819b47540ca801901c2001403e80cd05ce0c2c0a58019046a0004ac4825109325ecca3640e1808601f4155801903622ae419d81d523321f643e381e5086a08dc3248454819f01cc08940cd8362000403e831f273d030e9e680c30ec216a40968225006902561c783c080fb000420985f5012a01f432f866f0bda033412b82650852431c8ea86d5080e1b740af80cf082e192c867810704a65d6c11990cd0e36308413480e11a72209ca3285b1184e16d4611426997fa31c435e8c2682bf01f4066826502be10a2132c5ed0826099c37e86130362057e8ea864b2c6d033603e866f0cbe19cc3388667012a22aa03ec07d019a19e421440cd800201f433c95f1019a011402f8417157202240e940cd80fa000433c864d219e47540af80cd259e4bf49148f7f0a9205b400b84170c9653bca27860d238616a4bad84e701c20b1c98d82a2819b192c20b800123aa01f433c815f2be2074c03580cc83a710b48e140cd819a41220afc0010cf247542098095117e1e04ac4853b093a544c326864b0bfe53bc27181e7219e0ebcbad922b15fe1464151407d8002057c0e9807d208e03b6326802080fb09940e9800102be03b42f4822d0bd217ac03e40cda0a640d405e904e80fb01f400091d5019a01aca3288b528ee5fac1e9810508da198ca4a82532eb619341638d39219e4844360843d0545033603e90c700020bd4134407d800201f4066426987c6115c860984f29c50996325815e845b513c030873483a7000407685e9306254749108165002e470c21680ed0002057c9108017018a470cc03983104ce17ac2f481d30c9651dc22b811307a6143ca4a864d058e49340d441d381da00040af9221002e0314c0398310bd2192c0e9415f81da17a400240ed8362104c04a840702be1aac255822d01da4312131c06b04d103b686384490cea198c00091d50c9a105c3259211219e041c39682532eb61624295823304c610f407685af0d7a3012131c9b5104e264a119d09f03d6438a116c0013062488400b876105b2105c2d4410780024b6ca85805f261e01f408381310859057e2098095080e105c0af864d208e00047c48021095d057e0008413300e54749108165002e12bc062850d0a2a10fc325815f07c5074e000905920ba41548308e89026a4ee48ab415f84d2000620b800104ed030600c81d280a70c2c060401d812a025c1504001800208b4130861505124754000822d10ee0aec11b810d176e561458b40018136007409c826504ce081c029823302be0002029c0530c9a099caa587db051e09fc98e840484670acc23382c0840f00dc029c207046500de09c80532a8e012401b840d01ee0aec12f840303d60934327827e838b56340b5831504a6046c5b0405384c6071415d828f05d608cc0a68052838b08cc30a84b1051204e40b581c508ae21dc2298b7284c70a9c14782332d6221ac19982ea8467026c00e422da5020722113c6632d4906be23584710cc60b243614181abd256fc9ce4057851e055c02b412588a6084208fc097114903662588004813f))) (q (ReplayFast.packedGroup 6 0x474258800f08ae00a42298261049a193c1ed827f2afe0ba41504029803a053424a8453005201942624029803a114c2d9811d001e1bb4130827f0c8e0a2413b8877006e21ec617824f079a09b2004c4210011007608e801d0052003c04c82a1082214f4000934a8133026400782f3024e001c06e811d018200a400e84090a7a003cb0982f104920a3c13b81fb049d049e5e680dd803a0474007864f04990306323801c813300a424e801d001e4d9cb17816301320b0c06080b908510266326801c8053003c108401d801e0844007849d0a7e00a400e82a1000251a4208816d09d21a6c914811d031e0d540e6819b11b2477428d40298052026406e809b118e09bc0b7832281d703cc0c44029823a102429f815f02e619140c080dd005205240c58465093a101c2f785e1025e026c00780710c5603ac093826f028e052c94686e7174e09fa0b9c18b023a102424e840702be17bc29f80dd02e6008431584f683170474204849d02be14fc44a851a82e7102429f816f06fa049c1688ee882bf14fc08e840901ba12740f3840702e617cc330815f0e1e05bc10141738812197c36a815fa3ba4e720a4c039000d008e204849d03ce07740e08022824f127495b81268267003c179412f801e0374179412789b2110c11140dd823a58bc06e83130812003c093812f026622fc12b829b05da0b3c397830b070a0522099c1272c5e003c099841705d904ce08e800f2c5e03741898127025e105c14d82cf07360c2c4cf8959070a216c5fd9204825f049c08e962f01ba0c4c00781cb025e105c176829b059e0e6c48b830b036a267a097c127023a58bc06e83130a7e1274204800f117e0a6c17682cf0616053c0a4814b31522e0206ec40901ba04fc1c481ca824f58bc08e8409001e1854144812704ae057c09780dd026606440e5415fac5e003c147412f8626003c09780b9062104be189811d0812127400786150512049c203812f0616053c0a4814b2e9e180c5b5414b881212740da81cb070a23620a4c49d0a7e4adc0a48c3d18721d2404e8c40829304742048530825f003c1754127ac5e102424e800f024e04bc13c839b0292254c4bd91fb0316007c4c39625065225d20a4c279073625dc8f7897a825f09e4325818105321adc4c1412781320c4405c90ce823b003c0e44023a60e13dc16a872e804332b4122400f801e008c01040b7910210ba007d50d001e001405b8e1d0046003c0d2918d00c102de00782e50009008e011950d034a4c24abe963b0332631c0078286804750a42a281990a421c9c007959d2c75003e007811d02ce50a401184a9060e4db41b583f7002e02dc2c2812302d602b205bc11d00320d3c0078167004612a4183942900d602dc214411d8c8e0082011c0230a860664857407780724b1c3cb879324f6493c14b859900ed008e869800f285201ac011936d06d60d0c1a7800d02ce0edc376963b28de09cc09785e516460c1c4358495024e46c43fc84292d1e4b8412c953d0245003ea14806700d60664a3092fd1c3a048c774800e8217120c58540f58d221c32076cbbd0861010603984fa807b1824ab7400b847600f4887810d01da3cd407a81470216400c06882b9220e05bc86782ab06ba010400584c6821709fcb258c8281eb09fc2d9807301ea400cb25818d220e055c08540f58b6601cc88784990292042c0bf80f4821709fc88788b531560f8c32e90f081eb08ec91792cd0f6903b61a1827f021a08ec0f085b300e63e2480180ed292646fc00b8193238609cc12980f500fa218c05d40f582960aac583952b16ad03b613f8f89200604340b5816d219e441c1ae93a50595039e0248097064103962eb8854817f096c013830e817300fc0f840a58a5e0392031c097013a039a016c71b04a1001e0038eb300ea00b4755806301723a7a031c0631d5a0dac0038eb30c8e3ad40168eab0a5602fc03a86ed0922029421c958d19aa395a016c0071d6609841b580a5087a10e432286471d6a018c04b8d2f1a5a3a24a37929f078200b41d180e105ed00b61b58e89000e3acc3238eb500ea105c74f934b005a395a05fc36b014a10f40038eb30c8a3abc20b8e9929de55bc07a40b9832e018c756836b000e3acc323894d1d6902961b580071d66191c75a807500c63ab413080a51d561bb474480b910e246b49168157029a395c7c48e768173001c759807506d6191cb788eb4814b0dac7bf8e8880c7001c759836b00c6191c75a40639d1209840d280071d66031c0318e9f00863ac41b58d2f1a5a5184a148543073e3aac00b84d50dda1e2409082331cad018e0218eb1000e3acc1b58261063e191c0318eab1d1206642a1946f215e38942548147012639da031c36b000e3acc3238eb507360c7c0218261012e10242aa83970a7612740c788dd0c560ebc28f8c0718de3f7473b4043800e105c759400786d6098405f8063000e029472b8043046a39dc05c8eb104f220143268eb4817302fc031800706d609840528e57008608d473b84952d6221ac8d784c11d4d010e0528e5704c2001c05f80631d5a109405c8eb10bc65ac44358e891f1239dc0218153128502e6003826106d6029472b91d51d323ab4206831f017e018c30a80970c96193475782531d6a07d411c86f10a561c6c5e38c29186e3072052ce89014a3ac400380bf00c60dac130864d1d6a) (q (ReplayFast.packedGroup 6 0x7e202fc05f000100d601b803483e33ec400040c5818a00020f4d1c3000106860d08000831b0634000419383260002035c06b0001075e3cb95e70f25062e0c581d703d2302a092c001024a0bd20f5c1eb08ea11e451041eb95ca120c50f41e988f230420e0c1c10001079e2b78bc483c3061c825418b83162c4a0ebc48308fa30220c5c18b161d04ce00080370265072e000820d2726076c2d441c980020b1c15793930b51070678093350b5106ae00081c1035661220e2c26900010706000803705be01a4c63822f24ba1b5a049d053210a024c84741bba0da419c0499048825700dc0958c06834f0004034821f2385067e16382d30761025601b80010ebe02547d8419d9446288423d8a1e833700047b091c283332c7c5908b2716322c9458e84f5217d01de00090e102fe4b940628fb1000e0134139807680a73fe487f90c500a6439a0cbc4cd036621520c8c0d1076e015419b95de8313000401b94fb2fd6519445a836109ad060e01b853b093a079a008d181002259520c0c3a10e8232f204cc03700021b54269870f024e02620b1c0012cce157cc4b809882a7054c0494137ad1e1f6cbfe8166822b1794185849904ba1f6c3db931282270b249cb410f8002178c035871b04c9040601b87350db62592078c17f01df22d4000407f8a4e124403f40dd966e2cec23b8b3481631c6c23080ef2f09019e0008067033a0312044d66d00010206000840b095a037203fc039109100ce01b80010066017c0b1800f24da01140d281552a1605dc1538089018e040432384b525020d641af810f000201fc8b7845700be02c404580812392085456c848515d502c622b8115060a0c0410d80b115da298c5758ae730ba2a8a058c457087a02c4aad847515bd02c623b847b15b50206000805f0116287c8e48214807b075c04040338002003c0aa8163000e00cc45a8fb104e6031400b9179292605dc1538267028e01347ea803b01a200f4841906d20820fec1db81d5002900f6007803d207a40e424a83fb0f5e03c431286ed2086191c822403d81a200ec0ea968f0fb243643bb83fb076e419a019c007021a06240198181001e055480f800102c610340198371087e02c401e8457001e044c0d2951d03062d0466383d50c8a175c0538136831711d45884033806606260078113087a286a019c001006e115c0b18155001e05dc18f807d054e069c089840d09de10fcab78183167e2d04a778b0f198e0f54322864f0bae07745a1872f168e1cfc2dd95cf112222b4ad58b2f06960cfc5a280331661060e007811303060fcc510418382c6103421f82a7001e175c089800729de5f945084181801e4e2a0b1c00f02aa05d472081630f0905ce11a800082c70554000800f1faa058c00392e502fe551482c4163801e41640078fd91faa00e49bd83fa82ab047c09c413f88a6416209cd64f000104960d29306823f000409284a9023e18b404c411f8002049408f828108761b7c6374125af9a000208fc00f032900860008037034a544c29d8409093a0f5432781e700424c1a053c0370ce2070204bc0370002102408f853b03ba008c2f981c1029213dc9ce87270ea500de04b8000803b0f5c0034001803a00dc1088037024a000413b825f0a4e124409f80a68003097c01b8125039200042fa8d470542103409c814706e2191c13f87eb0c8a0c5209cc25f0002483c42392650392191cb78827e8003097c2938491006e04941798001014f526415040758a4a10fa01bc1c9014e0bcc32580a705e6072409c801d04be093401b9613082e093c22e8276806f029c03a80a705e6072409c8549000e007412f8037054205540b1912a82ab2ef40aa9739051d058e126823d0f2e49ec43b8294814f007412f8037054204e4053827702c609340b99337000d05ce2f1803f039215242049613049e0edc9b9834510360bac25182b282c709dc212803f03921524204816307b6193c5ee827f05661c6c43c88771ba5058e13b85e3007e07242a48409000e4b1c94e87970dce46acb0d82eb316a0d12053c01d04be00dc15081c90272191401f81c90a92097c204824d02c6584c323824f04fe14bc35b846102e6051c0b780a3051e1e5c1cd86ef014d05ce0b98bbd094654fca2192c92bd234120b9cb9b035e2e5a0b1c24d179a001a01bc1c9027215240008ab9009e0bcc00382bb006e08dc13b86450c8e0c5408d825304fe14bc60a41618a761274204854a82bf10245d684e482971a4436141498cea198422c413f840e00041794133b0921b5c8e1412f831a0582093c65f2f21047629d864f004503de095831c81bb17b404c40c192a2060a04cc097080d015e22d964e80a304fc0cf83871f61010e385864d012e102c007854902de07d4325983b2bd216f2014d49500a2098a00ec139001f0474014840b0a86007400780570086192ca44864d082e10fc126824f04fe09dc2c885350d6e0a2caad4057801e0074014811d00020a8408691670f26493c32587b1049900a600e800f00520264150813300ae148c13f4057805204cc0078099054204742a1801d22ce114c02b83a709a9026608e840d01ed00a600782eb001e0bcc00e800f0052026406085850541030608e800f006e09343228276813300740a68073023a003c2d9823d01320a8420681c5029a024c1474099803a05341704029803a) (ReplayFast.packedGroup 6 0x2ec8318cf920b1023e00a8021040a056c05d80930376108482c81ff2dfd01d6019855280a7013c0348287059a0b5c0128309081a02bca498021040a0054029864f02e204741358059040a0b44a498171038a00a408c806d887a17142e785db03562152029c1c5002a0084014830902320814019845705a210f4072404f8612524c20681c5002a031416980c305b605cc05380db026500a602f82f5008a0bcc13f864520d2023a010c015081a013c010805f05ea01140629493015e4f4407c81710566014c15e80290c5a025a010c04f002a103403697bf054e0a7c01480210eb210fc292854709ba13349198651012a418c10a8113249a0602014c29f00920b7c014406d802a0234bf2811b019e331c0868b14809f005403680530066013cbf2808d08ae046c09f8cc7181901b600a806d00ea00cc206827d05be1d6203ac06d002a103401980e70eb20b4421f86510ed6115c0678759021a0372036d7bf0092005402f82f5018a01b401980c280db005432380c7054e5efc0bb805f018a0bd420681310635014e1359179043a0112027c40d00be0114062827f292602bc07c9672802b013c11d800f017610342f282e5002a0dc41538147020e014c0f1806d0322124424a8ffa80db0a9c0f181ff081a0dc40a380490476003c03a87590b9e176c3228b23039621c4154931d235a01b40a983390736400a0f1c40d0a9a10fc3278758832307fc0f14107881a0dc4024805f05ea092c062827f020e05f200ac0bb009e0b94206823b001e005402280af0f1209aa00ac03b002a425c84e8187213500560ea819105ba3fec87480d107f60edc02a801485bb114c0c3852709223fd40a682dc832343fc7fc819121cd0b96206823b040a08d407782b104e605fc10182472d1e1f643e384c922020b2c7fe42479fc60b2c84d4203801e0b7c07341f984e607a20bed0690366022a083c40d0c8e031c4348371009208ec02f82f5018a064c0d9808b03f2241418d404f881a08ec00780bb269605c46ea804f0a92080c7bf80ff2452005c022817f03261d640f4864f0c8a09cc1848107022e0b940e881fb0726123c18e8247213a05f4886431da12e05f48774247abbe546c40d852f0fae5a3c852421dafca023452a41ef848e022a0eecf7f01fe1d62083c1e909b20714184811705661524083410380be0312011c409057a14ec0ee80230be61c0c0a4939c81ff0d5c16f812c81f30b2407f80f90206022c0f7821c863707ec0c2862d0ca105f613c8237114103560be80d514590b7e16f823486330eac70694d6862b017c062818d06275a6c21e8090829700741304037829661949ce4021aa2600dc3ac864b00410c4678f830b1df500c60078a0f006228d2184c2c71c2d092e023824b05e6023a17ac05f03d1070683481c085c3023c4018006856300740c44255801e152420b82b105c101ce03983e6822f01cc08b404b80e6012a129c07304a902360398252800f0234003408f811e001a045c08b000d02460488006822304440034247848e001a120c241000d092e1258006810f021c0034085810a001a179c3db000d09de1ec8006808b01140034047808e001a02fc05f000d0266270809881c3175c07040238a76008a01bc277006d065e2688196805b14bc016407980f205f202cc5d300b102ce00780b281835f0c06041e78472079a0c7c409031d071e0e381f4833717140cd41838812060a028c05102810b0632682c0840b08cc102401f8812007a046c05f0119023e02f808e8117017c045406f801e01ba178c48703290bb603596b28343003c0d08fd485d709746f042e980d60f4a173c2fb07610b9609397dd08b10926035824885bf18b416f42b1856203ba170c41704ba018c13181c525910b7e11a80ef00d618c4124c28107a610e41b08248838f071c03042d9a9be56ec0f842d58c5a12f2158c36104c508ce1ea8232830b06141694027804e001c00783510562048a116c027000e003c1bf84230cee0f420c0cad72e9206020b0c22d0db612b40fd412f893a25f201bc03702c1000609780008187000401b80c2805b00b400041d383a60002116c22d0001098e131800081ef00dc07b405180a20002030c0610001010e0218000840b081400042d38b520002014c03700520002073c0e70001095e01b825680c7018c0004023806e008a08ec0370239015e02b800083bb00dc0ee41c7806e071a0fec03703f90b4617a8000841f00dc107407980f200020a0c03702810b3e01b852c858700dc2aa418f806e063a15ec0371149087601b821c83eb00dc0fa42bbae16000215cd29f00010ace3b08000826b04d400042ab806e2362151c03711a50a866358000820700dc0814229806e08a214dc03710d90a361468000853352140004185830a000204ec03701390a3ec5580008517631c0004289ac96000207dc0fb00010a06bf5800084ff61240004277806e22fa0d2c1a5000109a6b30800084cb5db40004261a9f6000212fd71b00010976b31800084b75bbc0004251a92a0002127d2d700010936af88000849300dca7e4245a37e000211dcf89000108d6a328000846754ec000422faa660002111c0371151087e01b86d4843751bc00040c7818e000210ad153000108465018000840f49ac0004203a5fa0002065c0cb000101a6034800083f700dc20341f9806e)))) (q (q (ReplayFast.packedGroup 6 0x18487880a521dd018620f846100c2400488d852f262d0186bc2911520064dcc06893b927290146207805105e2015e32582b080a3017c20b805700c2193417a827f05a6014483483132e71018eb4d809080c3105c20d814300c219240404061882e106c2f382790286015c385805f081e02fc03182bd04ae04e4030827f05a603dc300819f06c64d345d34063882e106c21083790aae1184714871b0a5e5ce443e8fd5109e0fd202bc41700c6015c32686490836050c040c1ed0505015e02b8417075e020420d8433017e155c1bc82790e3614bc63d95bb199102061d780570946017c20b840f05ea03fc040816103f6061413f83090c0217fc0d3969b062a24cc04590cf008e0ad418c406380be012c016841700c619340284063883610a405c8fd480a3105c028404b882e103c066864d0c9619e4126804b00be025c1588051818a074c03181828097033433c824d081e0144325864d23aa01f404697e500960ebc04e875917d22fd41cd8fe0813b033433c824d23aa01f420b840f00d6097411a80ef04c60aec13f81d306120d841248257056a027430083188097033433c864b0c9a105c914816d1efe1834ba780b304c61d62016c04b00be105c20780b50246193415880c500c6060c0164007af32044c0038091008e5b7a016cf2f1e4e3cb4799802d1e69018e3599899025e04942218062816b012c20b864b016a09ec13b825e816b012c3258649017e0f84037841708461c6c007822d08c212641ee825b04d23d8c4328aee8097041c325804b016a003c1f040b5816a09ea025c10700961494146845f0c9619241e88417084603bc0bf850f06fe1c6c2128509016e2142025c107051a192c10c803580d609fc0778235082e103c1b081fb013a06e42fe860104a241a427484e30412089492e804b00690456207843d0311041e0918f0904aa00ec20b8f2f1e4e5cbc79940ff8c960bd4184924c81eb0cec17884470019039e1bf82e304f503963b195be81bf0b7c204875901120bd431682c3097a0aca06ec2a10761030e15082e6815701146ea401385e6004a053c48308fa33d42db8cf28133192c7bf82550eb1025e02f80c504fe0bd4022817d2925024e14a92b104e601340f4408f86c20a3a036d1d50029016e55080df1439015615083a9049d013e0d38252802700541378013001e02240f4827f05a641a40ed80290eb2011c0459757038100a60f482d3045603140e282632fbe0922001c0130a9210240078015000603fc16880291e5a354c793804f1e660b040fa97851e69013e03886450572077401040298026000c01480710812003c027805f05ea092c139812d0c8e031c18d848f0042014c15c4021808e0082029c2eb1bee0edc20f8054809f05bc7bf854903ba4b1c2ed86450b9e1e5c0e481c524f6045c0e88393069a0a5c9c981f88053000c009800f01fe0b442a48f7f01c23372001c01305121024007801504de0504014805f05ea092c15880c504fe09cc168817f005e01040248ffb218e1794b9e814f0616000c3d94049801e0b4414485490092317463284f1009d012600782d105121524029896118b613cc27c804900ab17949ef91b310365a4a029c4fd009f1184024cff5255a4302020c633020100be79683111e4e118461d40298512003c0148f2d1df60c4478f85e5055a4c7c02d8f350c8e3cca014c409051205042a48a7f14ea4b1c3c9924f0f2e49ec932803900ba464c2b3934f03d209cc9418297064a269c32790c88027003c00a80ab06a2048c04f82f1258e1e5c93291930ace00a4009842904de0f14183825b003600bc105401389621794178800f007e4a74963879724ca464c34391ab11020da41b38351063e010419d827911f210942178e29002607649ab86c9092d010617892c70f2620f492780412f920032020c2f108a2003c1a8810d1f7204a432182ed0686117c0a24029802a115c04f4015802a02ec0ca823b060e00a4024953d1baa10a40a981668053065411d8307001e0d44178803b04b2075411b8029001a01ac11a80ef04fe09cc0bf968f022a04dc3ec91b1085210440b787c710d61f8407b81e505260aa41c9971906c900a60ea819504760c1c068800f06a20bc401d83b700aa107c3bb877d0fb2059cb478dd504e6005c0f44021822207ba00ac0210c8a00840148015081a013c00b804903d209fc184906900a6071c1d8804080b308dc55d8a6f0e7a1d045368a6b043e03d2020c1c50232010411b9036808329bc5088a5d00821d0439e8a6b232e29b2029c64f0041013ea498021040a00540ad805300b2013c153816500663f5482c8495206e416c830841f2ded013e0109493028e014c027864f011d013e02c8053002a0084102815b009e07c401480bb034201b40f090c680db416482d9061083e1244b654059802a0084102905480a7013c0f88015038a4f440108205023a06b416682d702261034057949302e209ac32782d10052033c0f4802500a601640364053802a013c0f893d10042081408e8113081a193c04a949302e20ebc01480cf013210fc50d8525099a01040fd8181024e1b02027c40d015e524c0e2802100520054184804f00d25a24b6d8287071e014c21f864f0a4a175404993d102e2133408c81fb024e1b040c090cf00823f845964093881a02bca498053087e1754010864f002a) (q (ReplayFast.packedGroup 6 0x10c024404b84ce0052024c00308ae1cdc2a985bd027e016a021c0030066009a020c0030066000c06e82fd05fe33dc2a9813d1d4500ee39b863305b100b60db80c4800f009c01d8a89000e29dc3a1802d14fd001e01d8a89000e009c39b80dd05fe29e4542873f087a29fa01dc737008200ec04a4041804e10e453c403b838e1cac15586330a2e07c2003c003004e01c439b800f000e2a2435791ed05b2025410d82b90816515c543802b07460d8c53b82f90e8e2a12003c003004e003c38c803b14fe001c29a90ff0c8a1c6c882403b804e00b621e8a78804f000c0d8800302ce00b41dc802d002a10740078026805b0054016852307c100b600186ed002a003c01d852b0922335401685e5164603b4435818d2bca03bc13d403b801e01bc1bf803b00b900de0018004806b06343e78298805f000c0d8402d883a0dfc032922c804f351c1dd401f819a005200dc00306f20f84009cd4706190036001800f00f1001e53f8a890e7e1d0c39d8a8514ee0ffc54340038026006c2048003000e00b482f800d1e124b1c3c9924f003e05a425e90470bc204343d892d320ba193c831401f800600340038f09003e5f2482a401f8006006c00680071e1200b482f92c70f2643643cb88810eaa004c0a380270502163c017905d0466193c83090630bc60284373801f08a24e74a84905a805f000c003800d179a3c22013c01b000600340038f09258e1e4c92783d51f724172011c0151e11007ea108fd48027000c00380cf0046009c00d84090006001c016801f043e004c50b835b056e1a74508870f047a193c82e4013803e283c013800300260cb406b8a188027007c013801b005a00bc009818f219e431c297848a8027004c01783551432286c01a85d7144500d600d800309161d2c8314013805e000cadf8a23006a006c0038a1b00262f3a01ad0cf0d6e413a017c0030e06411a00fc027003610240018007144a007c01785470c9e10fc27484e701121d64251808f018a0ba408985c9033900be00d84090006001c04a8a27006a286401783ae806b000c39e9062805f0c7c06180dd05fe0d341aa8a111446285c512823d046e5dc2013ca1300470434003401b80060652006c02d0029000e016800d000602ea006c02d017600b400a8007001e006c12c8123013e5e7c11b8027258e043400691bb03ae01ac13981a301965444146401b800e00b47bf956f00363c5c011808d03ba3cbc13881e68047001c7bf80131e66003c796840906ae193c1688f27012a02c479a401b800e003c96387970f1e1e4c93d8819249e024c11b97e5213a0d5caef909680270b7c3228758800f00b402f8007001e02ac009801b008e096c17884090a923dfc17a8023018a09fc15880bb2ade09cc0bf93b5008200d4063812d01ee09bc0178049006e442414e8c3f1ff500d6003800f0156004c00d825b005a0bc4023805f018a008c20482b1276a064c7bf808504fe0bd42a48071006a0744362885519d601541cf971d05460c6c156813b04e20e3401b4035800e003c00982f100461024158805f018a4ed47bf80850a9200d407284df10a900d600380ab0026006c12d802d05e215240b78037008e09c402f80c5081204ac0da800f006a535c32380c0806f003c8638f1f00ee3fa201ac02d000e02ac009804702de09c4178805f018a102409582f5001e09fc020802305624ed40bf82731efe021c042956f033602ec2a4801b04b60c6c2688197005e062c0ef95410092066405391088027001c007805f006a0bc4204854905ea031413f82b1276a010400980370116069c021804b03a21dc40cb831a809700b400380370116069c05d803500064dc2021c037000e003c178803508120ac402f80c5276a152400988550116069c17a84cf09be136c18d4037800e017c17880c5032609fc17a85490512088c055800f022206cc01b804302be04cc6fb8d5300ee3632021cceb0d365b941144037800e017c01682f1018a17340d9811100260bd4204800f04fe01042a4803504461dc4273865119d60ae2009c00700be0bc40628549006a039400995a90366139a009c02d05e2001c01a80370c8e3dfc2a480e105ea022c18180132dbd00de78c95c9011500d61788023800e0bcc7bf400785e2001c02f827f05ea0bcc32282d320d2018a003c05f0812008c07d8007087e037cb4d82d28047008c003c5470a76017c13f80c505ea1024016843d000e0b54328402385ea017c13f80c5081200b400a843f0562008c168803504da011c07c808b01be41a201aca7f142611f453e4023881200b400a82bd0c5a5f741848023024a00dc1378cdc805b010c01a80510c961d6401680cf062d00d6028864b022a0974021804b082e00d41314051832a00b60168043001e0144325800d0c9661cc1a84051805a192c007804b051a027ca8880ee805b003c021804b005a105c028805700e6027c07a82612592052407e40578132010a028c051082e103c88981290c9a071c052911480a3010c007809906a1010e20b840f00a2003c178864b00ae010c874910903da4432021c05100be0bc413f8417081e015c325864d001e0b4408080c50a920a24025802d00860ab4030404380a2017c178827f05ea105c834864d01fe103c02b864b2e521524144804b005a10dc0b7983b093e11645de869f00862d8c88a406182fe) (ReplayFast.packedGroup 6 0x5fc01481b308ae00bc118808b0122011c00e82f305a200e40f5823915b6426c293909c805f000c02f829902f6115c06281b303260bd42a68071001e00ec01781a7040e0c0c61981a90ce20d7c93f80e2805f02440c5801d05a100a60018013001a000402f8299005a026c2a6812108ae19340078a39147a191c327848108ea290c01481af14750006001800d002615340168393007a063400081cf088a00ba01ec003001a004c016809b07261534090802f039e05fc895879724f6003c01e864f00721f7414a8273046a123201ec003001a004c01683930a9a026c090802f039e05fc007823d0c9e00e6bd79108805f0034016912b0f26493c01c8109005e06cc70d80c4805f03ec0178a2b0602045a017c003005a003400988bd00721934007823d0146191c32780bb0f1e444c88496d9220100b60068013072600bc11d803d005a010402181cf039a0314084816b009a01b402580072006433c03d90a4808705fc021404b8c9a0052024c4170029010e0018007047601040f191070596400a020c015082e025a016c0070006003c2a6910f220e400c87882d108ae05340c3846108a6017c0168b92807b000c003800d0476004c20680ef02fe00f42a6822f220e400c05682cb008900f6001800d002603bc1018457046a08ec206800f087e0b7c00e83d502c65f940468249007a589c5e08bc30366042a01ec04b0c0209aa017c00700060034009800f1e563cd4796864d0a9a02ec017806b05323bec293803d05be3cca01ec0ef02fe08d41398491084a178c01e88e727f900f6212884d10f21414b87845f0b1e0ba2017c0070006004c0068f271e6a15340078f2d1e560b4422b988b291d004e0068013000600bc0d880378ca6007c1108003073a107410c8071057200dc1398863047e008411e803d01de05fc0c682cb07b900f600780e6806f000c007841d06fe08d40f8827b02fe06341db841f01da0f742f292ba806b007c1bf402f8006001c12180048027000c003800d001e004c013c027000a190c015cd47221d009e00380030722006632180048027000c0068013072a005c07782750fba040a00bc003001e0e040bf818d21c20a92009c00d0026351c0374013801a003c9638793249e351c7dc8284801b000c006801306f20c34017801507c2459c3c79181026a1e548d6879321b21e5c8d5803f02ae0ee41f48037023e07c47ea827308a6125406888892d1e4f54262956101d203cc01e4013805e004c00a83e08027000c009400d80320c7c00b800d1e11005e00390630c9e41745e68017000600ac17a827300be031403890591b46417c01382e1008e40dc8c79166804f0bcc00e905d20aa009c0f69060804f001c013402b80323c242068045009602ba013c64720c5008e00190588033000c00c8023013609bc06a4025803e0f8200cc00320b2005c00c80d8802f001c3269062801b01f400a40078006001c39b800d001e00941508457002e0d4c0da81bf03860eb4147979c802f00940068007006a000c01382a1001e1cdc025840d04760dc412280ad075a216c04a817f037a005c02282ff00a207a41238237009200ac55940358006115c012800d001e00ec01a988b1472000c79580710242056414c80671e3e01a41cf403580060034007803b08ae0094003804121fe14bc0218bb9088a0cf401a40438e6e0a845fd804305fa53aa021c003001e43fc15080710e6e093c15c828b05b244140de94868083000c22b81570eb900ee0018df71be2351c6a94025804e010421d8003000e003401d8041004e1034205800f00e21cdc02186af05b20ae410d873104de09b4338865f0cde2d3c15782c905b2102c319864503d2005c01286bd0b0608341808c32808300ec006800f0e6e0254231800d0076010432f86630e6e003c04a805515aa2b5c39e8aba80ab000c00785d7011249340f48299058e12bc18d40418e6e001c35e8041004e192c00a826e8083000c39b86c106060c1435e934d001a003c0138095000e012c13298550c96175c05d843f0122048451b81b7018a4e4c02c8003213a426c78b86ed00fd00ee013800d000e1cdc01d80030d220efc3068ed70876083a01dc0030e6e009c006800f00aa001c1df860d2406020c0258349006a00ec02f82f5018a064c2368041087610e409089af057d0106001860d01060b3c31681fc8077000c0068737000e0efc9018349006a009c025860d0176020c00780550dce00ec16785e10bf221ac43a88191c424b1c7958efb1e5a577c24a8f2705be043c799403b804e10ec17b400d800e01040068003004e00cc01d4049858a0b1c20b82868077000c013840d00961cdc2a9809500a2010a006c00300821cdc006803b0aa601242e88ac080a3000c90140498a6a000c297907e8077000c0aa817900a1003602080070092015c006805b019e00ec17a405b804e012439b8057001a025416c863308720c5c17a405780ae0124013873700a202548f6840b06ca09b410081f303ee0abc14d8439062e022a028c00300a1015e00180490e6e0d7c02a8051842239040284055aa6e26640f840518006115c09f8a388093000c013873700ea000c09f800308ae2b8c55e874315b5010e0218ac7158a1cec560404380862c143a48af880871cf43a18af68083001c0138737113e0a841d780dd17f60d5417f82fd0082))) (q (ReplayFast.packedGroup 5 0x51e400540198032004e00580010022004c013804500da00b401e8061006600c400e8043002a02f420b80368027004c025401f82fe004200dc2730015005e003827e8023001c062400b80020bd2003c05f000300040058007002e4ca4021400b800e002c2fa8010800f000c0158001000e2f3496390eb2bba4422003c00b0bea005422580018002001c015804a800f002c2fa8001002a003c01580068003002c2fa801500024174078800100d6003c14c80391e5d000601a8017047a2f3400d8f09001e007c796852714ca000417d804e806b002c2fa8031179a004600a8026800f016c035800b002e001c025829901de00dc01392c7006a05fc2f184250f1e05440084017802e00fc01580408037002c2fa8014802f002c2fa8bcd002a00a2005c0bb002e002c00c80268017006c8ea8019009600b4018800f0015018603882e0800b052c002401d803a0012019c2f30009000e00180330009001e003910e8017001c005405d80063f6202dc23300090166001812080af01c45fc405580e208a2028c64700090136038820680030004560404b800e418a024c0032205010e00390f08083000c880403f8006001c883403d800e381a01dc0031be100de003911a806b001c8014031800e4452017c003213500b600390a48057193c0024027800e3cd2012c5410009007e2a68004803319340024017800e001400180bb002e006200dc64b000900663269106802f02ecbe48017000a2f34325905c802f0014003864d21e203bc325817f031a4454801823d131500160028017001e0092002c003002e003c1868157007e028c3c990d90036006400293bd1fa900160018005002d006e0018017001e026c00281748033000c00b800f00323f54002c11f0009006600080070006005c007801900be0c340ab803f01461e3c8c081350f2e49ec065827305220bbc1f483ef017e13bc0688495297a48bc069837701d61efc3e087791162085c10995ab0ee6001439289288033001c001809b002e003c186830f02ae05540ba810d000228d400b81a5001e00c450783a50231005e00181b10032194c024801707c2000400b801b00323b7c14140178002006c00c8017006e3b7c1c1401b802e006400f801b00de351c01b4019803200d400c8027003e1072013c001002e12440138019003e108c6998425316e1f8a013c007048500660018007004d005e00380030722006400183950002000c00f839d1dbe017c1868017018900a60018f2a801b000c023805f018a05d472082b301f228b2000c02d001a0004009c003000e441c007802a8003000c016809b001a004c00783930a9a000402f80c50532) (q (ReplayFast.packedGroup 3 0xa62000c0130056005402c8009000200640544001803e00140008009001e002c84e90e11fc5002e00d8005231e5eda004c0050036000402e8009005e010411c91b68013007c00295451fa9000600d801d004e000401d8d8d092a014c009800505d600ec01280510012380a000c0150002002c001800c8017002c00b8001002a004400c8027008e064c010804d00aa015c120808b01b601640d98663044e0322013c01f000a5e9c020401d803e001400c80492a8a3ffa002c003002a0014796401580320052002c019003e00a47988491000a3c9c1db841f31422162002c0110002004c002801d0502041423686750056) (ReplayFast.packedGroup 0 0x7000600040ae8004800f008c000c001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40457 : (runProg 6 (evenMask 217) (s40457,get4 s40457 0) p40457).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 50] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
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
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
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
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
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
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h22 h24 h34 h36 h38 h44 h72 h74 h85 h88 h98 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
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
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s40457 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3595,(R (R Z7360 u34 34) u98 98),(R u1 Z3 1)⟩,⟨Z926,Z4708,Z926,Z926⟩,⟨(R u101 Z1901 101),(R Z5375 u36 36),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2783 120),(R (R Z6562 u34 34) u98 98),(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨Z176,Z3824,(R Z7475 u16 16),Z176⟩,⟨Z1193,(R (R (R Z4807 u8 8) u22 22) u72 72),Z1193,Z1193⟩,⟨(R u44 Z2235 44),(R Z5545 u36 36),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2948 57),Z6777,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4084 u36 36),(R (R Z7755 u34 34) u98 98),(R u91 Z554 91)⟩,⟨(R u91 Z1428 91),(R (R Z4901 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2401,Z5800,Z2401,Z2401⟩,⟨Z3198,Z6926,Z3198,Z3198⟩⟩,⟨⟨Z737,Z4396,Z737,Z737⟩,⟨(R u91 Z1584 91),Z5131,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2585,Z6158,Z2585,Z2585⟩,⟨Z3341,(R Z7074 u16 16),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3649,Z7384,(R u65 Z24 65)⟩,⟨(R u91 Z970 91),(R (R Z4744 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1970 37),Z5407,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2829 u56 56),Z6599,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3873,(R (R Z7528 u34 34) u98 98),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4829 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2310 101),Z5617,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2981 121),Z6830,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z628,Z4171,Z7772,Z628⟩,⟨Z1501,(R Z4960 u22 22),Z1501,Z1501⟩,⟨(R Z2433 u103 103),Z5966,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3234,Z6983,Z3234,Z3234⟩⟩,⟨⟨Z765,Z4472,Z765,Z765⟩,⟨Z1642,Z5178,Z1642,Z1642⟩,⟨Z2627,(R (R (R Z6310 u16 16) u34 34) u98 98),Z2627,Z2627⟩,⟨Z3386,(R (R Z7129 u34 34) u98 98),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3742,(R Z7408 u16 16),(R u1 Z41 1)⟩,⟨Z1018,(R (R Z4763 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u57 Z2076 57),(R Z5452 u22 22),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u120 Z2888 120),Z6688,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R Z326 u5 5),(R (R Z3982 u8 8) u72 72),(R (R Z7688 u34 34) u98 98),(R Z326 u5 5)⟩,⟨(R u27 Z1377 27),(R (R Z4852 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2351 u38 38),Z5727,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R Z3101 u108 108),Z6854,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z668,Z4284,Z7796,Z668⟩,⟨Z1530,Z5023,Z1530,Z1530⟩,⟨Z2469,Z6026,Z2469,Z2469⟩,⟨Z3271,Z7007,Z3271,Z3271⟩⟩,⟨⟨Z816,Z4552,Z816,Z816⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5318 u22 22),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u120 Z2674 120),Z6371,(R u120 Z2674 120),(R u120 Z2674 120)⟩,⟨Z3467,Z7148,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3786,(R (R (R Z7451 u16 16) u34 34) u98 98),(R u65 Z116 65)⟩,⟨Z1138,(R (R Z4790 u8 8) u72 72),Z1138,Z1138⟩,⟨(R u44 Z2175 44),(R Z5491 u22 22),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2932 121),Z6727,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u10 Z472 10),(R (R Z4016 u8 8) u72 72),Z7725,(R u10 Z472 10)⟩,⟨Z1394,(R (R Z4874 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2375,(R Z5765 u36 36),Z2375,Z2375⟩,⟨(R u121 Z3149 121),Z6883,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z700,(R Z4339 u22 22),Z7842,Z700⟩,⟨Z1547,Z5082,Z1547,Z1547⟩,⟨(R u121 Z2529 121),Z6090,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3300,Z7034,Z3300,Z3300⟩⟩,⟨⟨Z883,Z4628,Z883,Z883⟩,⟨(R Z1867 u98 98),Z5349,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2700,(R (R Z6536 u34 34) u98 98),Z2700,Z2700⟩,⟨Z3545,(R Z7306 u16 16),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3602,Z7365,(R u1 Z9 1)⟩,⟨Z931,Z4728,Z931,Z931⟩,⟨(R u101 Z1933 101),Z5382,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u120 Z2792 120),Z6570,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z187,Z3835,(R Z7481 u16 16),Z187⟩,⟨(R (R Z1197 u85 85) u88 88),(R (R (R Z4812 u8 8) u22 22) u72 72),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z5570,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u57 Z2952 57),(R (R (R Z6783 u16 16) u34 34) u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z565,Z4100,(R (R Z7759 u34 34) u98 98),Z565⟩,⟨Z1447,Z4912,Z1447,Z1447⟩,⟨Z2407,Z5829,Z2407,Z2407⟩,⟨Z3203,(R (R (R Z6936 u16 16) u34 34) u98 98),Z3203,Z3203⟩⟩,⟨⟨(R Z749 u16 16),Z4416,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u91 Z1591 91),Z5141,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2591 u98 98),Z6250,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3355,(R Z7080 u16 16),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3665,Z7389,(R u65 Z28 65)⟩,⟨(R u91 Z979 91),(R (R Z4751 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1974 37),Z5417,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 Z2833 120),Z6619,(R u120 Z2833 120),(R u120 Z2833 120)⟩⟩,⟨⟨Z293,Z3879,Z7533,Z293⟩,⟨Z1307,(R (R Z4838 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u101 Z2317 101),Z5656,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6840 u34 34) u98 98),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z643 u5 5),Z4187,Z7783,(R Z643 u5 5)⟩,⟨Z1507,Z4980,Z1507,Z1507⟩,⟨Z2437,Z5986,Z2437,Z2437⟩,⟨Z3251,(R (R Z6993 u34 34) u98 98),Z3251,Z3251⟩⟩,⟨⟨Z771,(R Z4516 u36 36),Z771,Z771⟩,⟨Z1651,Z5196,Z1651,Z1651⟩,⟨Z2641,(R Z6319 u16 16),Z2641,Z2641⟩,⟨Z3413,(R (R Z7134 u34 34) u98 98),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3749,(R Z7435 u16 16),(R u65 Z67 65)⟩,⟨Z1030,(R (R Z4775 u8 8) u72 72),Z1030,Z1030⟩,⟨(R u121 Z2102 121),(R Z5462 u22 22),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u120 Z2896 120),Z6702,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R (R Z3992 u8 8) u22 22) u72 72),(R (R Z7693 u34 34) u98 98),(R (R Z350 u72 72) u103 103)⟩,⟨(R u91 Z1381 91),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2356,Z5737,Z2356,Z2356⟩,⟨(R u57 Z3106 57),Z6859,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u10 Z676 10),Z4303,Z7806,(R u10 Z676 10)⟩,⟨Z1535,Z5029,Z1535,Z1535⟩,⟨Z2476,(R Z6042 u16 16),Z2476,Z2476⟩,⟨Z3280,Z7012,Z3280,Z3280⟩⟩,⟨⟨(R Z825 u72 72),(R Z4568 u36 36),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R Z1788 u36 36),Z5327,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2681,Z6398,Z2681,Z2681⟩,⟨Z3493,Z7159,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3799,(R Z7456 u16 16),(R u65 Z126 65)⟩,⟨(R (R Z1142 u85 85) u88 88),(R (R Z4794 u8 8) u72 72),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨Z2214,(R Z5507 u22 22),Z2214,Z2214⟩,⟨(R u121 Z2936 121),(R (R Z6738 u34 34) u98 98),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u10 Z481 10),(R (R Z4024 u8 8) u72 72),(R (R Z7736 u34 34) u98 98),(R u10 Z481 10)⟩,⟨(R u27 Z1399 27),(R (R Z4878 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2379,(R Z5774 u36 36),Z2379,Z2379⟩,⟨Z3160,Z6892,Z3160,Z3160⟩⟩,⟨⟨Z707,(R Z4352 u22 22),Z707,Z707⟩,⟨Z1551,(R Z5089 u22 22),Z1551,Z1551⟩,⟨Z2542,(R Z6112 u16 16),Z2542,Z2542⟩,⟨(R u120 Z3305 120),Z7057,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R Z906 u22 22),Z4656,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u37 Z1879 37),(R Z5353 u36 36),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2729 101),(R (R Z6540 u34 34) u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3550,(R (R Z7343 u34 34) u98 98),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3615,Z7369,(R u1 Z16 1)⟩,⟨Z935,(R (R Z4735 u8 8) u72 72),Z935,Z935⟩,⟨(R u101 Z1940 101),Z5390,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2799,Z6588,Z2799,Z2799⟩⟩,⟨⟨(R Z192 u72 72),Z3858,(R Z7487 u16 16),(R Z192 u72 72)⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),(R (R Z4819 u8 8) u72 72),(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨(R u37 Z2278 37),Z5591,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2973 121),(R Z6790 u16 16),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z608,(R Z4130 u22 22),(R (R Z7763 u34 34) u98 98),Z608⟩,⟨Z1477,Z4944,Z1477,Z1477⟩,⟨Z2418,Z5844,Z2418,Z2418⟩,⟨Z3207,(R Z6941 u16 16),Z3207,Z3207⟩⟩,⟨⟨Z754,(R Z4432 u36 36),Z754,Z754⟩,⟨(R u91 Z1598 91),(R Z5149 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2600,Z6270,Z2600,Z2600⟩,⟨Z3373,Z7087,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3689,Z7395,(R u65 Z32 65)⟩,⟨Z989,(R (R Z4755 u8 8) u72 72),Z989,Z989⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z5426 u22 22),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u120 Z2839 120),Z6658,(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R Z297 u72 72),Z3886,Z7540,(R Z297 u72 72)⟩,⟨Z1348,(R (R Z4843 u8 8) u72 72),Z1348,Z1348⟩,⟨Z2329,Z5677,Z2329,Z2329⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6845 u34 34) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z648,Z4260,Z7787,Z648⟩,⟨Z1516,Z5003,Z1516,Z1516⟩,⟨Z2443,Z5994,Z2443,Z2443⟩,⟨Z3260,(R (R Z6998 u34 34) u98 98),Z3260,Z3260⟩⟩,⟨⟨Z776,Z4528,Z776,Z776⟩,⟨(R Z1657 u88 88),(R Z5268 u36 36),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2646,(R Z6342 u16 16),Z2646,Z2646⟩,⟨Z3441,Z7139,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3755,(R Z7441 u16 16),(R u1 Z90 1)⟩,⟨(R Z1037 u88 88),(R (R Z4782 u8 8) u72 72),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2117,(R (R Z5466 u22 22) u36 36),Z2117,Z2117⟩,⟨(R u120 (R Z2907 u88 88) 120),Z6715,(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z3998 u8 8) u72 72),Z7697,(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1385 91),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2362,(R Z5753 u36 36),Z2362,Z2362⟩,⟨(R u57 Z3118 57),Z6869,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z680,Z4312,Z7810,Z680⟩,⟨Z1539,Z5059,Z1539,Z1539⟩,⟨(R Z2483 u108 108),(R (R Z6062 u34 34) u98 98),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3291,Z7022,Z3291,Z3291⟩⟩,⟨⟨(R Z829 u72 72),(R Z4588 u36 36),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R Z1814 u103 103),Z5334,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u120 Z2686 120),Z6500,(R u120 Z2686 120),(R u120 Z2686 120)⟩,⟨Z3512,Z7172,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z139,Z3814,(R Z7460 u16 16),Z139⟩,⟨(R Z1147 u88 88),(R (R (R Z4799 u8 8) u22 22) u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2221 u108 108),Z5518,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2940 121),(R Z6764 u16 16),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z512,(R (R Z4040 u8 8) u72 72),(R (R Z7740 u34 34) u98 98),Z512⟩,⟨(R u27 Z1403 27),(R (R Z4883 u8 8) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2383,Z5789,Z2383,Z2383⟩,⟨Z3174,Z6897,Z3174,Z3174⟩⟩,⟨⟨Z717,(R Z4366 u22 22),Z717,Z717⟩,⟨(R u27 Z1559 27),(R Z5100 u22 22),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2559,(R (R Z6130 u34 34) u98 98),Z2559,Z2559⟩,⟨Z3313,Z7062,Z3313,Z3313⟩⟩,⟨⟨Z911,Z4668,Z911,Z911⟩,⟨(R u37 Z1885 37),Z5361,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2740 101),(R (R Z6548 u34 34) u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3566,Z7349,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,Z7374,(R u65 Z20 65)⟩,⟨(R u27 Z945 27),(R (R Z4740 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1960 37),Z5400,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2823,Z6594,Z2823,Z2823⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3862,(R (R Z7523 u34 34) u98 98),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R Z4825 u8 8) u72 72),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨(R u37 Z2291 37),Z5601,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2977 121),(R (R Z6796 u34 34) u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z616 u108 108),Z4148,(R (R Z7767 u34 34) u98 98),(R Z616 u108 108)⟩,⟨Z1496,(R Z4953 u22 22),Z1496,Z1496⟩,⟨Z2427,Z5866,Z2427,Z2427⟩,⟨Z3211,Z6950,Z3211,Z3211⟩⟩,⟨⟨Z759,Z4460,Z759,Z759⟩,⟨(R u24 Z1617 24),Z5172,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2619,Z6282,Z2619,Z2619⟩,⟨Z3380,Z7122,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3694,(R Z7402 u16 16),(R u1 Z36 1)⟩,⟨(R u24 Z1002 24),(R (R Z4759 u8 8) u72 72),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u120 Z2049 120),(R Z5443 u22 22),(R u120 Z2049 120),(R u120 Z2049 120)⟩,⟨Z2850,Z6670,Z2850,Z2850⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z3976 u8 8) u72 72),Z7552,(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1356 u74 74),(R (R Z4848 u8 8) u72 72),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2342,(R Z5710 u36 36),Z2342,Z2342⟩,⟨(R u44 Z3072 44),Z6850,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z657,Z4271,Z7791,Z657⟩,⟨(R Z1526 u22 22),(R Z5014 u36 36),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u44 Z2452 44),Z6014,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3265,Z7003,Z3265,Z3265⟩⟩,⟨⟨Z809,Z4544,Z809,Z809⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5314 u22 22),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2656,(R (R Z6364 u34 34) u98 98),Z2656,Z2656⟩,⟨Z3447,Z7143,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3776,(R (R (R Z7447 u16 16) u34 34) u98 98),(R u1 Z100 1)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R Z4786 u8 8) u72 72),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R Z5478 u22 22),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u120 (R Z2911 u88 88) 120),Z6722,(R u120 (R Z2911 u88 88) 120),(R u120 (R Z2911 u88 88) 120)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4008 u8 8) u72 72),Z7702,(R u65 Z450 65)⟩,⟨(R u91 Z1390 91),(R (R Z4868 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2368,(R Z5759 u36 36),Z2368,Z2368⟩,⟨(R u121 Z3138 121),Z6874,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u10 Z690 10),(R Z4322 u22 22),Z7816,(R u10 Z690 10)⟩,⟨Z1543,Z5076,Z1543,Z1543⟩,⟨(R Z2487 u108 108),Z6072,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨(R u120 Z3295 120),Z7027,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4612,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1854,Z5339,Z1854,Z1854⟩,⟨(R u120 Z2691 120),Z6526,(R u120 Z2691 120),(R u120 Z2691 120)⟩,⟨Z3521,(R Z7301 u16 16),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3820,(R Z7465 u16 16),(R (R Z164 u8 8) u36 36)⟩,⟨(R u24 (R u21 Z1152 21) 24),(R (R (R (R Z4803 u8 8) u22 22) u36 36) u72 72),(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u44 Z2227 44),Z5530,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2944 121),Z6771,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4048 u8 8) u72 72),(R (R Z7745 u34 34) u98 98),(R u91 Z544 91)⟩,⟨(R u91 Z1424 91),(R (R Z4888 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2390,Z5794,Z2390,Z2390⟩,⟨Z3181,Z6921,Z3181,Z3181⟩⟩,⟨⟨Z721,Z4376,Z721,Z721⟩,⟨(R u27 Z1566 27),Z5116,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2571,Z6136,Z2571,Z2571⟩,⟨Z3323,Z7067,Z3323,Z3323⟩⟩,⟨⟨Z921,Z4688,Z921,Z921⟩,⟨(R u101 Z1892 101),Z5370,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R Z6554 u34 34) u98 98),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,⟨Z3575,(R (R Z7356 u34 34) u98 98),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,(R (R Z7361 u34 34) u98 98),(R u1 Z5 1)⟩,⟨Z927,Z4722,Z927,Z927⟩,⟨(R u101 Z1902 101),(R Z5376 u36 36),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2788,(R (R Z6564 u34 34) u98 98),Z2788,Z2788⟩⟩,⟨⟨Z181,Z3825,(R Z7476 u16 16),Z181⟩,⟨Z1194,(R (R (R Z4808 u8 8) u22 22) u72 72),Z1194,Z1194⟩,⟨(R u44 Z2236 44),(R Z5546 u36 36),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2949 57),Z6778,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4088,(R (R Z7756 u34 34) u98 98),(R u91 Z555 91)⟩,⟨(R u91 Z1429 91),(R (R Z4902 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2403,Z5818,Z2403,Z2403⟩,⟨Z3200,Z6927,Z3200,Z3200⟩⟩,⟨⟨Z738,Z4410,Z738,Z738⟩,⟨(R u91 Z1585 91),Z5135,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2588 u98 98),Z6162,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3351,(R Z7076 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3651,Z7385,(R u65 Z25 65)⟩,⟨(R u91 Z971 91),(R (R Z4748 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1971 37),Z5411,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2830 u56 56),Z6614,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3874,(R (R Z7529 u34 34) u98 98),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4830 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2311 101),Z5636,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2982 121),Z6833,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4178,Z7773,(R Z639 u5 5)⟩,⟨Z1503,(R Z4963 u22 22),Z1503,Z1503⟩,⟨(R Z2434 u103 103),Z5968,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3236,Z6986,Z3236,Z3236⟩⟩,⟨⟨Z766,Z4480,Z766,Z766⟩,⟨Z1644,Z5180,Z1644,Z1644⟩,⟨Z2630,(R (R (R Z6312 u16 16) u34 34) u98 98),Z2630,Z2630⟩,⟨Z3388,(R (R Z7131 u34 34) u98 98),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3743,(R Z7409 u16 16),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1019,(R (R Z4765 u8 8) u72 72),Z1019,Z1019⟩,⟨(R u121 Z2093 121),(R (R Z5454 u22 22) u36 36),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u120 Z2890 120),Z6690,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z343,(R (R Z3986 u8 8) u72 72),(R (R Z7689 u34 34) u98 98),Z343⟩,⟨(R u91 Z1378 91),(R (R Z4856 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2353 u38 38),Z5730,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3102 u108 108),Z6855,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z669,Z4288,Z7803,Z669⟩,⟨Z1532,Z5026,Z1532,Z1532⟩,⟨Z2470,Z6030,Z2470,Z2470⟩,⟨Z3274,Z7008,Z3274,Z3274⟩⟩,⟨⟨Z819,(R Z4556 u36 36),Z819,Z819⟩,⟨Z1765,(R Z5320 u22 22),Z1765,Z1765⟩,⟨(R u120 Z2678 120),Z6378,(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3488,Z7149,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3787,(R (R (R Z7452 u16 16) u34 34) u98 98),(R u65 Z117 65)⟩,⟨Z1139,(R (R Z4791 u8 8) u72 72),Z1139,Z1139⟩,⟨Z2185,(R Z5492 u22 22),Z2185,Z2185⟩,⟨(R u121 Z2933 121),Z6729,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u10 Z475 10),(R (R Z4020 u8 8) u72 72),Z7728,(R u10 Z475 10)⟩,⟨(R u27 Z1395 27),(R (R Z4875 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2376,(R Z5767 u36 36),Z2376,Z2376⟩,⟨(R u121 Z3150 121),Z6885,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z701,(R Z4342 u22 22),Z7845,Z701⟩,⟨Z1548,Z5083,Z1548,Z1548⟩,⟨(R u121 Z2532 121),Z6094,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨(R u120 Z3301 120),Z7036,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨Z898,Z4640,Z898,Z898⟩,⟨(R (R Z1868 u98 98) u108 108),Z5350,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u37 Z2703 37),(R (R Z6537 u34 34) u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3546,(R (R Z7310 u34 34) u98 98),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3603,Z7366,(R u1 Z10 1)⟩,⟨Z932,Z4730,Z932,Z932⟩,⟨(R u101 Z1934 101),Z5383,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u120 Z2793 120),Z6578,(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨(R Z188 u72 72),Z3837,(R Z7482 u16 16),(R Z188 u72 72)⟩,⟨(R (R Z1198 u85 85) u88 88),(R (R Z4814 u8 8) u72 72),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z5578,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 Z2953 57),(R Z6784 u16 16),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u44 (R u10 Z569 10) 44),Z4112,(R (R Z7760 u34 34) u98 98),(R u44 (R u10 Z569 10) 44)⟩,⟨(R u21 Z1455 21),(R Z4937 u22 22),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2411,Z5830,Z2411,Z2411⟩,⟨Z3204,(R Z6937 u16 16),Z3204,Z3204⟩⟩,⟨⟨Z751,Z4420,Z751,Z751⟩,⟨(R u91 Z1592 91),Z5145,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2592 u98 98),(R (R Z6254 u34 34) u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3357,(R Z7081 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3666,Z7390,(R u65 Z29 65)⟩,⟨(R u91 Z980 91),(R (R Z4752 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2011,(R Z5419 u22 22),Z2011,Z2011⟩,⟨(R u120 Z2834 120),Z6620,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R Z294 u72 72),Z3880,Z7536,(R Z294 u72 72)⟩,⟨(R u10 Z1324 10),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u101 Z2320 101),Z5660,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6842 u34 34) u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z644 u5 5),Z4204,Z7784,(R Z644 u5 5)⟩,⟨Z1510,Z4991,Z1510,Z1510⟩,⟨Z2438,(R (R Z5989 u34 34) u98 98),Z2438,Z2438⟩,⟨Z3257,(R (R Z6995 u34 34) u98 98),Z3257,Z3257⟩⟩,⟨⟨Z772,Z4520,Z772,Z772⟩,⟨(R Z1653 u88 88),Z5199,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2642,(R Z6334 u16 16),Z2642,Z2642⟩,⟨Z3415,(R (R Z7135 u34 34) u98 98),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3750,(R Z7438 u16 16),(R (R Z87 u74 74) u98 98)⟩,⟨Z1031,(R (R Z4776 u8 8) u72 72),Z1031,Z1031⟩,⟨(R u121 Z2106 121),(R Z5463 u22 22),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u120 Z2897 120),Z6704,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z3994 u8 8) u72 72),(R (R Z7694 u34 34) u98 98),(R Z352 u103 103)⟩,⟨(R u91 Z1382 91),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2358,Z5746,Z2358,Z2358⟩,⟨(R u57 Z3111 57),Z6860,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u10 Z677 10),Z4304,Z7807,(R u10 Z677 10)⟩,⟨Z1536,Z5031,Z1536,Z1536⟩,⟨Z2477,Z6046,Z2477,Z2477⟩,⟨Z3283,Z7013,Z3283,Z3283⟩⟩,⟨⟨Z826,(R Z4572 u36 36),Z826,Z826⟩,⟨Z1799,Z5328,Z1799,Z1799⟩,⟨Z2683,(R (R Z6494 u34 34) u98 98),Z2683,Z2683⟩,⟨Z3495,Z7160,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3810,(R Z7457 u16 16),(R u65 Z127 65)⟩,⟨(R (R Z1143 u85 85) u88 88),(R (R Z4796 u8 8) u72 72),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R Z2217 u108 108),(R Z5508 u22 22),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2937 121),Z6740,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u10 Z482 10),(R (R Z4028 u8 8) u72 72),(R (R Z7737 u34 34) u98 98),(R u10 Z482 10)⟩,⟨(R u27 Z1400 27),(R (R Z4880 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2380,(R Z5776 u36 36),Z2380,Z2380⟩,⟨Z3166,Z6893,Z3166,Z3166⟩⟩,⟨⟨Z711,(R Z4360 u22 22),Z711,Z711⟩,⟨Z1552,(R Z5090 u22 22),Z1552,Z1552⟩,⟨Z2548,Z6114,Z2548,Z2548⟩,⟨(R u120 Z3307 120),(R (R Z7058 u34 34) u98 98),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨Z907,Z4662,Z907,Z907⟩,⟨(R u37 Z1880 37),Z5354,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2732 101),(R (R Z6545 u34 34) u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3551,Z7344,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3616,Z7371,(R u1 Z17 1)⟩,⟨(R u27 Z938 27),(R (R (R Z4736 u8 8) u22 22) u72 72),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u101 Z1941 101),Z5394,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2804,Z6590,Z2804,Z2804⟩⟩,⟨⟨(R Z193 u72 72),Z3859,(R (R Z7512 u34 34) u98 98),(R Z193 u72 72)⟩,⟨(R (R u24 (R Z1223 u22 22) 24) u56 56),(R (R Z4821 u8 8) u72 72),(R (R u24 (R Z1223 u22 22) 24) u56 56),(R (R u24 (R Z1223 u22 22) 24) u56 56)⟩,⟨(R u37 Z2281 37),Z5596,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2974 121),(R Z6791 u16 16),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z4132 u22 22),(R (R Z7764 u34 34) u98 98),(R (R Z613 u74 74) u108 108)⟩,⟨Z1483,Z4945,Z1483,Z1483⟩,⟨Z2420,Z5850,Z2420,Z2420⟩,⟨Z3208,(R Z6944 u16 16),Z3208,Z3208⟩⟩,⟨⟨Z755,Z4436,Z755,Z755⟩,⟨Z1606,Z5157,Z1606,Z1606⟩,⟨Z2606,Z6274,Z2606,Z2606⟩,⟨Z3375,Z7089,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3690,Z7397,(R u65 Z33 65)⟩,⟨(R u24 Z995 24),(R (R Z4756 u8 8) u72 72),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5431 u22 22),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u120 Z2841 120),Z6662,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z298,Z3888,Z7541,Z298⟩,⟨Z1351,(R (R Z4844 u8 8) u72 72),Z1351,Z1351⟩,⟨Z2333,Z5691,Z2333,Z2333⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6846 u34 34) u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z650,Z4263,Z7788,Z650⟩,⟨Z1519,Z5010,Z1519,Z1519⟩,⟨(R u44 Z2446 44),Z5996,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3262,(R (R Z6999 u34 34) u98 98),Z3262,Z3262⟩⟩,⟨⟨Z804,Z4532,Z804,Z804⟩,⟨(R Z1658 u88 88),Z5282,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2647,(R Z6348 u16 16),Z2647,Z2647⟩,⟨Z3443,Z7140,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,(R Z7442 u16 16),(R u1 Z91 1)⟩,⟨(R Z1038 u88 88),(R (R Z4783 u8 8) u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u44 (R u10 Z2130 10) 44),(R (R Z5470 u22 22) u36 36),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u120 (R Z2908 u88 88) 120),(R Z6716 u16 16),(R u120 (R Z2908 u88 88) 120),(R u120 (R Z2908 u88 88) 120)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z4000 u8 8) u72 72),Z7699,(R u1 Z417 1)⟩,⟨(R u91 Z1387 91),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2365,(R Z5754 u36 36),Z2365,Z2365⟩,⟨(R u121 Z3132 121),Z6870,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z681,(R Z4314 u22 22),Z7811,Z681⟩,⟨Z1540,Z5071,Z1540,Z1540⟩,⟨(R Z2484 u108 108),(R (R Z6064 u34 34) u98 98),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨(R u120 Z3292 120),Z7024,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z830,Z4592,Z830,Z830⟩,⟨(R Z1817 u103 103),Z5335,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2687,Z6510,Z2687,Z2687⟩,⟨Z3515,(R Z7296 u16 16),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z141,Z3816,(R Z7462 u16 16),Z141⟩,⟨Z1148,(R (R (R Z4800 u8 8) u22 22) u72 72),Z1148,Z1148⟩,⟨Z2222,Z5519,Z2222,Z2222⟩,⟨(R u121 Z2941 121),Z6765,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4042 u8 8) u72 72),(R (R Z7742 u34 34) u98 98),(R u27 Z518 27)⟩,⟨(R u91 Z1421 91),(R (R Z4884 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2385,Z5790,Z2385,Z2385⟩,⟨Z3175,Z6899,Z3175,Z3175⟩⟩,⟨⟨(R Z718 u74 74),(R Z4368 u22 22),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u27 Z1560 27),Z5106,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2562 u34 34),(R (R Z6131 u34 34) u98 98),(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨Z3317,Z7064,Z3317,Z3317⟩⟩,⟨⟨Z914,Z4672,Z914,Z914⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5362,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R Z2748 u85 85),(R (R Z6549 u34 34) u98 98),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3568,Z7351,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,Z7375,(R u65 Z21 65)⟩,⟨(R u27 Z954 27),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1961 37),Z5401,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2824,Z6595,Z2824,Z2824⟩⟩,⟨⟨Z247,Z3864,(R (R Z7525 u34 34) u98 98),Z247⟩,⟨Z1254,(R (R Z4826 u8 8) u72 72),Z1254,Z1254⟩,⟨(R u37 Z2296 37),Z5605,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2978 121),Z6798,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4154,(R (R Z7768 u34 34) u98 98),(R (R Z617 u74 74) u108 108)⟩,⟨(R Z1498 u85 85),(R Z4957 u22 22),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2429 u103 103),Z5867,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3219,Z6951,Z3219,Z3219⟩⟩,⟨⟨Z760,Z4464,Z760,Z760⟩,⟨(R u24 Z1621 24),Z5175,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2621,Z6286,Z2621,Z2621⟩,⟨Z3382,Z7124,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3696,(R Z7403 u16 16),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1005,(R (R Z4760 u8 8) u72 72),Z1005,Z1005⟩,⟨(R u120 Z2051 120),(R Z5446 u22 22),(R u120 Z2051 120),(R u120 Z2051 120)⟩,⟨(R Z2858 u103 103),Z6674,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z3978 u8 8) u72 72),Z7554,(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1357 u74 74),(R (R (R Z4849 u8 8) u36 36) u72 72),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2345,(R Z5714 u36 36),Z2345,Z2345⟩,⟨Z3074,Z6851,Z3074,Z3074⟩⟩,⟨⟨Z660,Z4272,Z7793,Z660⟩,⟨Z1527,(R Z5018 u36 36),Z1527,Z1527⟩,⟨Z2463,Z6016,Z2463,Z2463⟩,⟨Z3267,Z7004,Z3267,Z3267⟩⟩,⟨⟨Z810,Z4546,Z810,Z810⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5315 u22 22),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2662,Z6366,Z2662,Z2662⟩,⟨Z3449,Z7144,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3778,(R (R (R Z7448 u16 16) u34 34) u98 98),(R u1 Z101 1)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R Z4787 u8 8) u72 72),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R (R Z2168 u74 74) u98 98),(R Z5481 u22 22),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u57 Z2929 57),Z6723,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z455 u74 74),(R (R (R Z4010 u8 8) u36 36) u72 72),Z7703,(R Z455 u74 74)⟩,⟨(R u91 Z1391 91),(R (R Z4869 u8 8) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2369,(R Z5760 u36 36),Z2369,Z2369⟩,⟨(R u121 Z3142 121),Z6877,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z691,(R Z4328 u22 22),Z7836,Z691⟩,⟨Z1544,Z5077,Z1544,Z1544⟩,⟨(R u57 Z2490 57),Z6078,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3297,Z7028,Z3297,Z3297⟩⟩,⟨⟨(R u65 Z859 65),Z4616,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1863,Z5340,Z1863,Z1863⟩,⟨(R u120 Z2692 120),(R (R Z6533 u34 34) u98 98),(R u120 Z2692 120),(R u120 Z2692 120)⟩,⟨Z3522,(R Z7302 u16 16),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3821,(R Z7466 u16 16),(R Z165 u36 36)⟩,⟨(R u24 Z1155 24),(R (R (R Z4804 u8 8) u22 22) u72 72),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u44 Z2229 44),Z5535,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2945 121),Z6774,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4060,(R (R Z7746 u34 34) u98 98),(R u91 Z546 91)⟩,⟨(R u91 Z1425 91),(R (R Z4889 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2392,Z5795,Z2392,Z2392⟩,⟨Z3192,(R (R Z6922 u34 34) u98 98),Z3192,Z3192⟩⟩,⟨⟨(R Z722 u74 74),Z4378,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u27 Z1571 27),Z5124,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2574,Z6138,Z2574,Z2574⟩,⟨Z3326,(R Z7071 u16 16),Z3326,Z3326⟩⟩,⟨⟨Z922,Z4692,Z922,Z922⟩,⟨(R u101 Z1893 101),Z5371,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R Z6556 u34 34) u98 98),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,⟨Z3577,(R (R Z7357 u34 34) u98 98),Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3598,Z7362,(R u1 Z6 1)⟩,⟨Z929,Z4724,Z929,Z929⟩,⟨(R u101 Z1903 101),(R Z5377 u36 36),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u120 Z2790 120),(R (R Z6566 u34 34) u98 98),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z182,Z3830,(R Z7477 u16 16),Z182⟩,⟨(R (R Z1195 u85 85) u88 88),(R (R (R Z4810 u8 8) u22 22) u72 72),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u44 Z2239 44),(R Z5548 u36 36),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2950 57),(R Z6779 u16 16),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4092,(R (R Z7757 u34 34) u98 98),(R u91 Z557 91)⟩,⟨(R u91 Z1430 91),(R (R Z4903 u8 8) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2404,Z5820,Z2404,Z2404⟩,⟨Z3201,Z6931,Z3201,Z3201⟩⟩,⟨⟨Z739,Z4412,Z739,Z739⟩,⟨(R u91 Z1586 91),Z5136,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2589,Z6166,Z2589,Z2589⟩,⟨Z3352,(R Z7078 u16 16),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3661,Z7387,(R u65 Z26 65)⟩,⟨(R u91 Z973 91),(R (R Z4749 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1972 37),Z5415,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2831 u56 56),Z6617,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z290,Z3875,(R (R Z7530 u34 34) u98 98),Z290⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4831 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2313 101),Z5654,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z2998,Z6835,Z2998,Z2998⟩⟩,⟨⟨(R Z640 u5 5),Z4180,Z7775,(R Z640 u5 5)⟩,⟨Z1504,(R Z4964 u22 22),Z1504,Z1504⟩,⟨Z2435,(R Z5970 u16 16),Z2435,Z2435⟩,⟨Z3245,Z6987,Z3245,Z3245⟩⟩,⟨⟨Z768,Z4488,Z768,Z768⟩,⟨Z1645,Z5184,Z1645,Z1645⟩,⟨Z2632,(R Z6314 u16 16),Z2632,Z2632⟩,⟨Z3390,(R (R Z7132 u34 34) u98 98),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3746,(R Z7410 u16 16),(R u65 Z62 65)⟩,⟨Z1025,(R (R Z4766 u8 8) u72 72),Z1025,Z1025⟩,⟨(R u121 Z2096 121),(R Z5457 u22 22),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u120 Z2891 120),Z6694,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z3988 u8 8) u72 72),(R (R Z7691 u34 34) u98 98),(R (R Z348 u72 72) u103 103)⟩,⟨(R u91 Z1379 91),(R (R Z4857 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2354 u38 38),Z5735,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3103 u108 108),Z6857,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z670,Z4292,Z7804,Z670⟩,⟨Z1533,Z5027,Z1533,Z1533⟩,⟨Z2471,Z6038,Z2471,Z2471⟩,⟨Z3276,Z7010,Z3276,Z3276⟩⟩,⟨⟨Z822,(R Z4560 u36 36),Z822,Z822⟩,⟨(R Z1786 u36 36),(R Z5321 u22 22),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u120 Z2679 120),Z6390,(R u120 Z2679 120),(R u120 Z2679 120)⟩,⟨Z3489,Z7150,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3789,(R Z7453 u16 16),(R u65 Z118 65)⟩,⟨Z1140,(R (R Z4792 u8 8) u72 72),Z1140,Z1140⟩,⟨Z2207,(R Z5493 u22 22),Z2207,Z2207⟩,⟨(R u121 Z2934 121),Z6730,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u10 Z478 10),(R (R Z4022 u8 8) u72 72),(R (R Z7733 u34 34) u98 98),(R u10 Z478 10)⟩,⟨(R u27 Z1396 27),(R (R Z4876 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2377,(R Z5771 u36 36),Z2377,Z2377⟩,⟨Z3155,(R Z6886 u16 16),Z3155,Z3155⟩⟩,⟨⟨Z705,(R Z4344 u22 22),Z7849,Z705⟩,⟨Z1549,Z5085,Z1549,Z1549⟩,⟨Z2537,Z6098,Z2537,Z2537⟩,⟨Z3303,(R Z7053 u16 16),Z3303,Z3303⟩⟩,⟨⟨(R Z904 u22 22),Z4644,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R Z1869 u108 108),Z5351,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z6538 u34 34) u98 98),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3547,Z7312,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3613,Z7367,(R u1 Z11 1)⟩,⟨Z933,Z4732,Z933,Z933⟩,⟨(R u101 Z1935 101),Z5384,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u120 Z2794 120),Z6580,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R Z189 u72 72),Z3841,(R Z7485 u16 16),(R Z189 u72 72)⟩,⟨(R Z1199 u88 88),(R (R (R Z4816 u8 8) u36 36) u72 72),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z5579,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u57 Z2954 57),(R Z6787 u16 16),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4116,(R (R Z7761 u34 34) u98 98),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1470,Z4939,Z1470,Z1470⟩,⟨Z2412,Z5831,Z2412,Z2412⟩,⟨Z3205,(R Z6938 u16 16),Z3205,Z3205⟩⟩,⟨⟨Z752,Z4424,Z752,Z752⟩,⟨(R u91 Z1596 91),Z5146,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2593 u98 98),(R (R Z6256 u34 34) u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3359,Z7084,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3668,Z7391,(R u65 Z30 65)⟩,⟨(R u91 Z982 91),(R (R (R Z4753 u8 8) u22 22) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R Z5421 u22 22) u36 36),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u120 Z2836 120),Z6622,(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨(R Z295 u72 72),Z3881,Z7537,(R Z295 u72 72)⟩,⟨Z1329,(R (R Z4840 u8 8) u72 72),Z1329,Z1329⟩,⟨(R u101 Z2322 101),Z5662,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6843 u34 34) u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z645,Z4220,Z7785,Z645⟩,⟨Z1512,(R Z4992 u36 36),Z1512,Z1512⟩,⟨(R u44 Z2440 44),(R (R Z5990 u34 34) u98 98),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3258,(R (R Z6996 u34 34) u98 98),Z3258,Z3258⟩⟩,⟨⟨Z773,Z4524,Z773,Z773⟩,⟨(R Z1654 u88 88),Z5201,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2644,(R Z6338 u16 16),Z2644,Z2644⟩,⟨Z3417,(R (R Z7136 u34 34) u98 98),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z88,Z3752,(R Z7439 u16 16),Z88⟩,⟨Z1035,(R (R Z4777 u8 8) u72 72),Z1035,Z1035⟩,⟨(R u121 Z2109 121),(R (R Z5464 u22 22) u36 36),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u120 Z2899 120),Z6706,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z406,(R (R Z3995 u8 8) u72 72),(R (R Z7695 u34 34) u98 98),Z406⟩,⟨(R u91 Z1383 91),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2359,Z5751,Z2359,Z2359⟩,⟨(R u57 Z3112 57),Z6861,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u10 Z678 10),Z4307,Z7808,(R u10 Z678 10)⟩,⟨Z1537,Z5033,Z1537,Z1537⟩,⟨Z2481,Z6058,Z2481,Z2481⟩,⟨(R Z3288 u56 56),Z7014,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R Z827 u72 72),(R Z4580 u36 36),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R Z1812 u103 103),Z5329,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u120 Z2684 120),(R (R Z6496 u34 34) u98 98),(R u120 Z2684 120),(R u120 Z2684 120)⟩,⟨Z3496,Z7162,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3811,(R Z7458 u16 16),(R u65 Z129 65)⟩,⟨(R (R Z1144 u85 85) u88 88),(R (R Z4797 u8 8) u72 72),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R Z2219 u108 108),Z5509,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2938 121),Z6744,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u10 Z484 10),(R (R Z4032 u8 8) u72 72),(R (R Z7738 u34 34) u98 98),(R u10 Z484 10)⟩,⟨(R u27 Z1401 27),(R (R Z4881 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2381,(R Z5780 u36 36),Z2381,Z2381⟩,⟨Z3172,Z6895,Z3172,Z3172⟩⟩,⟨⟨Z712,(R Z4362 u22 22),Z712,Z712⟩,⟨(R u27 Z1554 27),(R Z5091 u22 22),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2552,Z6126,Z2552,Z2552⟩,⟨(R u120 Z3308 120),Z7059,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨(R Z909 u22 22),Z4664,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u37 Z1882 37),Z5356,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u101 Z2734 101),(R (R Z6546 u34 34) u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3563,Z7347,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3619,Z7372,(R (R u1 Z18 1) u5 5)⟩,⟨(R u27 Z941 27),(R (R Z4737 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1957 u98 98),Z5397,(R Z1957 u98 98),(R Z1957 u98 98)⟩,⟨Z2806,Z6592,Z2806,Z2806⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3860,Z7516,(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R Z4823 u8 8) u72 72),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨(R u37 Z2285 37),Z5599,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2975 121),(R Z6792 u16 16),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4136,(R (R Z7765 u34 34) u98 98),(R (R Z614 u74 74) u108 108)⟩,⟨(R Z1494 u85 85),Z4946,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2421,Z5851,Z2421,Z2421⟩,⟨Z3209,(R Z6945 u16 16),Z3209,Z3209⟩⟩,⟨⟨Z757,Z4440,Z757,Z757⟩,⟨(R u24 Z1608 24),Z5162,(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨Z2616,Z6276,Z2616,Z2616⟩,⟨Z3376,(R (R Z7118 u34 34) u98 98),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3691,(R Z7400 u16 16),(R u65 Z34 65)⟩,⟨(R u24 Z1000 24),(R (R Z4757 u8 8) u72 72),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z5432 u22 22),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2845,Z6666,Z2845,Z2845⟩⟩,⟨⟨Z300,Z3890,Z7543,Z300⟩,⟨(R Z1354 u74 74),(R (R Z4846 u8 8) u72 72),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2339,Z5705,Z2339,Z2339⟩,⟨(R u44 Z3066 44),(R (R Z6847 u34 34) u98 98),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z651,Z4264,Z7789,Z651⟩,⟨(R Z1521 u22 22),(R Z5012 u36 36),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u44 Z2447 44),Z5998,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3263,(R (R Z7000 u34 34) u98 98),Z3263,Z3263⟩⟩,⟨⟨Z806,Z4536,Z806,Z806⟩,⟨Z1659,Z5292,Z1659,Z1659⟩,⟨Z2649,Z6358,Z2649,Z2649⟩,⟨Z3445,Z7141,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R (R (R Z7444 u16 16) u34 34) u98 98),(R u1 Z92 1)⟩,⟨(R Z1040 u88 88),(R (R (R Z4784 u8 8) u22 22) u72 72),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z5472 u22 22) u36 36),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u120 (R Z2909 u88 88) 120),Z6720,(R u120 (R Z2909 u88 88) 120),(R u120 (R Z2909 u88 88) 120)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4002 u8 8) u72 72),Z7700,(R u65 Z443 65)⟩,⟨(R u91 Z1388 91),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2366,(R Z5755 u36 36),Z2366,Z2366⟩,⟨(R u121 Z3136 121),Z6872,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u10 Z688 10),(R Z4316 u22 22),Z7812,(R u10 Z688 10)⟩,⟨Z1541,(R Z5073 u22 22),Z1541,Z1541⟩,⟨Z2485,Z6066,Z2485,Z2485⟩,⟨Z3293,Z7025,Z3293,Z3293⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4596,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1850,Z5337,Z1850,Z1850⟩,⟨Z2688,Z6512,Z2688,Z2688⟩,⟨Z3517,(R (R (R Z7297 u16 16) u34 34) u98 98),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3817,(R Z7463 u16 16),(R Z162 u8 8)⟩,⟨(R u24 (R u21 Z1150 21) 24),(R (R (R Z4801 u8 8) u22 22) u72 72),(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R u44 Z2224 44),Z5521,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2942 121),Z6768,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u27 Z524 27),(R (R Z4044 u8 8) u72 72),(R (R Z7743 u34 34) u98 98),(R u27 Z524 27)⟩,⟨(R u91 Z1422 91),(R (R Z4886 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2388,Z5791,Z2388,Z2388⟩,⟨Z3178,Z6900,Z3178,Z3178⟩⟩,⟨⟨(R Z719 u74 74),Z4370,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u27 Z1564 27),Z5108,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2563,(R (R Z6132 u34 34) u98 98),Z2563,Z2563⟩,⟨Z3319,Z7065,Z3319,Z3319⟩⟩,⟨⟨Z918,Z4676,Z918,Z918⟩,⟨(R u101 Z1890 101),(R Z5363 u36 36),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2753,(R (R Z6550 u34 34) u98 98),Z2753,Z2753⟩,⟨Z3570,(R (R Z7353 u34 34) u98 98),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,Z7376,(R u65 Z22 65)⟩,⟨(R u91 Z964 91),(R (R Z4742 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1962 37),Z5402,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2827 u56 56),Z6596,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3866,(R (R Z7526 u34 34) u98 98),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4827 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2304 101),Z5607,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2979 121),Z6800,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z618,Z4162,Z7770,Z618⟩,⟨(R Z1499 u85 85),(R Z4958 u22 22),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2430 u103 103),Z5954,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3225,Z6953,Z3225,Z3225⟩⟩,⟨⟨Z761,Z4468,Z761,Z761⟩,⟨(R Z1629 u16 16),Z5176,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2623,Z6288,Z2623,Z2623⟩,⟨Z3384,Z7126,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3727,(R Z7405 u16 16),(R u1 Z38 1)⟩,⟨(R u24 Z1008 24),(R (R Z4761 u8 8) u72 72),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u120 Z2054 120),(R Z5447 u22 22),(R u120 Z2054 120),(R u120 Z2054 120)⟩,⟨(R u120 Z2886 120),Z6678,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z3979 u8 8) u72 72),Z7556,(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1358 u74 74),(R (R Z4850 u8 8) u72 72),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2348,(R Z5715 u36 36),Z2348,Z2348⟩,⟨(R Z3099 u108 108),Z6852,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z665,(R Z4276 u36 36),Z7794,Z665⟩,⟨Z1528,Z5021,Z1528,Z1528⟩,⟨Z2464,Z6018,Z2464,Z2464⟩,⟨Z3268,Z7005,Z3268,Z3268⟩⟩,⟨⟨Z813,Z4548,Z813,Z813⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5316 u22 22),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R Z2670 u36 36) u56 56),Z6369,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3456,Z7146,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3780,(R (R (R Z7449 u16 16) u34 34) u98 98),(R u1 Z104 1)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R Z4788 u8 8) u72 72),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R Z5487 u22 22),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u121 Z2930 121),Z6725,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u10 Z462 10),(R (R (R Z4012 u8 8) u36 36) u72 72),Z7704,(R u10 Z462 10)⟩,⟨(R u91 Z1392 91),(R (R Z4870 u8 8) u72 72),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2371,(R Z5761 u36 36),Z2371,Z2371⟩,⟨(R u121 Z3143 121),Z6880,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4330 u22 22) u36 36),Z7838,(R Z695 u16 16)⟩,⟨Z1545,Z5079,Z1545,Z1545⟩,⟨(R u121 Z2516 121),Z6082,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u120 Z3298 120),Z7029,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u65 Z866 65),Z4620,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R Z1865 u98 98) u108 108),Z5341,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2693,(R (R Z6534 u34 34) u98 98),Z2693,Z2693⟩,⟨Z3524,(R Z7304 u16 16),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3822,(R Z7467 u16 16),(R (R Z167 u8 8) u36 36)⟩,⟨(R u24 Z1158 24),(R (R (R Z4805 u8 8) u22 22) u72 72),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u44 Z2230 44),Z5537,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2946,Z6775,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z548 91),Z4072,(R (R Z7747 u34 34) u98 98),(R u91 Z548 91)⟩,⟨(R u91 Z1426 91),(R (R Z4895 u8 8) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2394,Z5796,Z2394,Z2394⟩,⟨Z3193,Z6923,Z3193,Z3193⟩⟩,⟨⟨(R Z723 u74 74),Z4380,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u27 Z1572 27),Z5125,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2580,Z6146,Z2580,Z2580⟩,⟨Z3327,(R (R (R Z7072 u16 16) u34 34) u98 98),Z3327,Z3327⟩⟩,⟨⟨Z923,Z4700,Z923,Z923⟩,⟨(R u101 Z1898 101),Z5372,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2780 120),(R (R Z6558 u34 34) u98 98),(R u120 Z2780 120),(R u120 Z2780 120)⟩,⟨Z3589,(R (R Z7358 u34 34) u98 98),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3599,Z7364,(R u1 Z7 1)⟩,⟨Z930,Z4726,Z930,Z930⟩,⟨(R (R u101 Z1904 101) u103 103),(R Z5379 u36 36),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R u120 Z2791 120),(R (R Z6568 u34 34) u98 98),(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨Z183,Z3833,(R Z7478 u16 16),Z183⟩,⟨(R (R Z1196 u85 85) u88 88),(R (R (R Z4811 u8 8) u22 22) u72 72),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u44 Z2242 44),Z5552,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2951 57),(R Z6782 u16 16),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z560,Z4096,(R (R Z7758 u34 34) u98 98),Z560⟩,⟨Z1446,Z4905,Z1446,Z1446⟩,⟨Z2406,Z5822,Z2406,Z2406⟩,⟨Z3202,(R Z6935 u16 16),Z3202,Z3202⟩⟩,⟨⟨(R Z747 u16 16),Z4414,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 Z1590 91),Z5137,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2590 u98 98),(R Z6234 u16 16),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3353,(R Z7079 u16 16),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3663,Z7388,(R u65 Z27 65)⟩,⟨(R u91 Z977 91),(R (R Z4750 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1973 37),Z5416,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2832,Z6618,Z2832,Z2832⟩⟩,⟨⟨Z292,Z3876,Z7531,Z292⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4836 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2316 101),Z5655,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6839 u34 34) u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z642 u5 5),Z4184,Z7782,(R Z642 u5 5)⟩,⟨Z1506,(R Z4965 u22 22),Z1506,Z1506⟩,⟨(R u44 Z2436 44),Z5974,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3247,(R (R Z6992 u34 34) u98 98),Z3247,Z3247⟩⟩,⟨⟨Z770,Z4512,Z770,Z770⟩,⟨Z1648,Z5191,Z1648,Z1648⟩,⟨Z2639,(R Z6317 u16 16),Z2639,Z2639⟩,⟨Z3412,(R (R Z7133 u34 34) u98 98),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3747,(R (R (R Z7434 u16 16) u34 34) u98 98),(R u65 Z64 65)⟩,⟨Z1029,(R (R Z4767 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u121 Z2100 121),(R Z5461 u22 22),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u120 Z2893 120),Z6698,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R Z3990 u8 8) u22 22) u72 72),(R (R Z7692 u34 34) u98 98),(R (R Z349 u72 72) u103 103)⟩,⟨(R u91 Z1380 91),(R (R Z4858 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2355 u38 38),Z5736,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3105,Z6858,Z3105,Z3105⟩⟩,⟨⟨Z671,Z4296,Z7805,Z671⟩,⟨Z1534,Z5028,Z1534,Z1534⟩,⟨Z2475,Z6040,Z2475,Z2475⟩,⟨Z3277,Z7011,Z3277,Z3277⟩⟩,⟨⟨(R Z824 u72 72),(R Z4564 u36 36),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R Z1787 u36 36),(R Z5326 u22 22),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u120 Z2680 120),Z6394,(R u120 Z2680 120),(R u120 Z2680 120)⟩,⟨Z3491,Z7151,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3794,(R Z7455 u16 16),(R u65 Z125 65)⟩,⟨Z1141,(R (R Z4793 u8 8) u72 72),Z1141,Z1141⟩,⟨Z2209,(R Z5506 u22 22),Z2209,Z2209⟩,⟨(R u121 Z2935 121),Z6732,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u10 Z480 10),(R (R Z4023 u8 8) u72 72),(R (R Z7735 u34 34) u98 98),(R u10 Z480 10)⟩,⟨(R u27 Z1398 27),(R (R Z4877 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2378,(R Z5772 u36 36),Z2378,Z2378⟩,⟨Z3158,(R (R Z6891 u34 34) u98 98),Z3158,Z3158⟩⟩,⟨⟨Z706,(R Z4348 u22 22),Z7852,Z706⟩,⟨Z1550,Z5086,Z1550,Z1550⟩,⟨Z2541,(R Z6110 u16 16),Z2541,Z2541⟩,⟨(R u120 Z3304 120),Z7054,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R Z905 u22 22),Z4652,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R (R Z1870 u98 98) u108 108),Z5352,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z6539 u34 34) u98 98),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3548,Z7314,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3614,Z7368,(R u1 Z15 1)⟩,⟨Z934,(R (R Z4733 u8 8) u72 72),Z934,Z934⟩,⟨(R u101 Z1939 101),Z5387,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u120 Z2795 120),Z6586,(R u120 Z2795 120),(R u120 Z2795 120)⟩⟩,⟨⟨(R Z190 u72 72),Z3854,(R Z7486 u16 16),(R Z190 u72 72)⟩,⟨(R u24 Z1206 24),(R (R Z4817 u8 8) u72 72),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2276,Z5584,Z2276,Z2276⟩,⟨(R u57 Z2955 57),(R Z6789 u16 16),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z596,Z4120,(R (R Z7762 u34 34) u98 98),Z596⟩,⟨Z1476,Z4943,Z1476,Z1476⟩,⟨Z2415,Z5840,Z2415,Z2415⟩,⟨Z3206,(R Z6940 u16 16),Z3206,Z3206⟩⟩,⟨⟨Z753,Z4428,Z753,Z753⟩,⟨(R u91 Z1597 91),Z5147,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2594,Z6258,Z2594,Z2594⟩,⟨Z3372,(R (R Z7085 u34 34) u98 98),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3670,Z7394,(R u65 Z31 65)⟩,⟨Z985,(R (R Z4754 u8 8) u72 72),Z985,Z985⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5422 u22 22),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u120 Z2837 120),Z6626,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R Z296 u72 72),Z3883,Z7538,(R Z296 u72 72)⟩,⟨Z1344,(R (R Z4842 u8 8) u72 72),Z1344,Z1344⟩,⟨Z2325,Z5674,Z2325,Z2325⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6844 u34 34) u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z647,(R Z4256 u22 22),Z7786,Z647⟩,⟨Z1513,Z4993,Z1513,Z1513⟩,⟨(R u44 Z2441 44),(R (R Z5992 u34 34) u98 98),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3259,(R (R Z6997 u34 34) u98 98),Z3259,Z3259⟩⟩,⟨⟨Z774,Z4526,Z774,Z774⟩,⟨(R Z1656 u88 88),Z5206,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2645,(R Z6340 u16 16),Z2645,Z2645⟩,⟨Z3420,Z7137,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3754,(R Z7440 u16 16),(R u1 Z89 1)⟩,⟨(R Z1036 u88 88),(R (R Z4781 u8 8) u72 72),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2112,(R (R Z5465 u22 22) u36 36),Z2112,Z2112⟩,⟨(R u120 Z2902 120),Z6710,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R (R Z3996 u8 8) u72 72),(R (R Z7696 u34 34) u98 98),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u91 Z1384 91),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2361,Z5752,Z2361,Z2361⟩,⟨(R u57 Z3117 57),Z6862,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z679,Z4308,Z7809,Z679⟩,⟨Z1538,Z5039,Z1538,Z1538⟩,⟨(R Z2482 u108 108),(R (R Z6061 u34 34) u98 98),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨(R Z3290 u56 56),Z7015,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R Z828 u72 72),(R Z4584 u36 36),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1813 u103 103),Z5333,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u120 Z2685 120),Z6498,(R u120 Z2685 120),(R u120 Z2685 120)⟩,⟨Z3509,Z7165,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R Z7459 u16 16),(R u65 Z130 65)⟩,⟨(R (R Z1145 u85 85) u88 88),(R (R Z4798 u8 8) u72 72),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R Z2220 u108 108),Z5510,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2939 121),Z6746,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u10 Z485 10),(R (R Z4038 u8 8) u72 72),(R (R Z7739 u34 34) u98 98),(R u10 Z485 10)⟩,⟨(R u27 Z1402 27),(R (R Z4882 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2382,(R Z5786 u36 36),Z2382,Z2382⟩,⟨Z3173,Z6896,Z3173,Z3173⟩⟩,⟨⟨Z713,(R Z4364 u22 22),Z713,Z713⟩,⟨(R u27 Z1558 27),(R Z5093 u22 22),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2554,(R (R Z6129 u34 34) u98 98),Z2554,Z2554⟩,⟨(R u120 Z3310 120),Z7060,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z910,Z4666,Z910,Z910⟩,⟨(R u37 Z1883 37),Z5360,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u101 Z2738 101),(R (R Z6547 u34 34) u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3564,Z7348,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,Z7373,(R u65 Z19 65)⟩,⟨(R u27 Z944 27),(R (R Z4738 u8 8) u72 72),(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R u37 Z1959 37),Z5398,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2817,Z6593,Z2817,Z2817⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3861,(R (R Z7522 u34 34) u98 98),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R Z4824 u8 8) u72 72),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨(R u37 Z2287 37),Z5600,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2976 121),Z6795,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4142,(R (R Z7766 u34 34) u98 98),(R (R Z615 u74 74) u108 108)⟩,⟨(R Z1495 u85 85),(R Z4952 u22 22),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2424,Z5852,Z2424,Z2424⟩,⟨Z3210,(R (R Z6949 u34 34) u98 98),Z3210,Z3210⟩⟩,⟨⟨Z758,Z4444,Z758,Z758⟩,⟨(R u24 Z1615 24),Z5165,(R u24 Z1615 24),(R u24 Z1615 24)⟩,⟨Z2618,Z6278,Z2618,Z2618⟩,⟨Z3378,Z7119,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z35,Z3692,(R (R (R Z7401 u16 16) u34 34) u98 98),Z35⟩,⟨(R u24 Z1001 24),(R (R (R Z4758 u8 8) u36 36) u72 72),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z5441 u22 22),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2847,Z6668,Z2847,Z2847⟩⟩,⟨⟨Z320,Z3891,Z7544,Z320⟩,⟨Z1355,(R (R Z4847 u8 8) u72 72),Z1355,Z1355⟩,⟨Z2341,(R Z5709 u36 36),Z2341,Z2341⟩,⟨(R u44 Z3069 44),Z6848,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z654,Z4267,Z7790,Z654⟩,⟨(R Z1524 u22 22),(R Z5013 u36 36),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2449,Z6006,Z2449,Z2449⟩,⟨Z3264,Z7001,Z3264,Z3264⟩⟩,⟨⟨Z807,Z4542,Z807,Z807⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5313 u22 22),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2651,(R (R Z6362 u34 34) u98 98),Z2651,Z2651⟩,⟨Z3446,Z7142,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3775,(R (R (R Z7445 u16 16) u34 34) u98 98),(R u1 Z99 1)⟩,⟨(R Z1041 u88 88),(R (R Z4785 u8 8) u72 72),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R Z5474 u22 22),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u120 (R Z2910 u88 88) 120),(R (R Z6721 u34 34) u98 98),(R u120 (R Z2910 u88 88) 120),(R u120 (R Z2910 u88 88) 120)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4006 u8 8) u72 72),Z7701,(R u65 Z447 65)⟩,⟨(R u91 Z1389 91),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2367,(R Z5758 u36 36),Z2367,Z2367⟩,⟨(R u121 Z3137 121),Z6873,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u10 Z689 10),(R Z4320 u22 22),Z7815,(R u10 Z689 10)⟩,⟨Z1542,Z5075,Z1542,Z1542⟩,⟨(R Z2486 u108 108),Z6070,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3294,Z7026,Z3294,Z3294⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4600,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1851,Z5338,Z1851,Z1851⟩,⟨(R u120 Z2690 120),Z6518,(R u120 Z2690 120),(R u120 Z2690 120)⟩,⟨Z3519,(R Z7298 u16 16),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3818,(R Z7464 u16 16),(R (R Z163 u8 8) u36 36)⟩,⟨(R u24 (R u21 Z1151 21) 24),(R (R (R Z4802 u8 8) u22 22) u72 72),(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u44 Z2226 44),Z5529,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2943 121),(R (R Z6769 u34 34) u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4046 u8 8) u72 72),(R (R Z7744 u34 34) u98 98),(R u91 Z541 91)⟩,⟨(R u91 Z1423 91),(R (R Z4887 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2389,Z5793,Z2389,Z2389⟩,⟨Z3180,(R Z6917 u16 16),Z3180,Z3180⟩⟩,⟨⟨(R Z720 u74 74),Z4374,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u27 Z1565 27),Z5115,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2565 u34 34),Z6134,(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨Z3321,Z7066,Z3321,Z3321⟩⟩,⟨⟨Z920,Z4684,Z920,Z920⟩,⟨(R u101 Z1891 101),Z5366,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R Z6552 u34 34) u98 98),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,⟨Z3572,(R (R Z7354 u34 34) u98 98),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3647,Z7383,(R u65 Z23 65)⟩,⟨(R u91 Z967 91),(R (R Z4743 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1969 37),Z5406,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2828 u56 56),Z6598,(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3868,(R (R Z7527 u34 34) u98 98),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2307 101),(R Z5608 u36 36),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2980 121),(R (R Z6829 u34 34) u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z621,Z4164,Z7771,Z621⟩,⟨Z1500,(R Z4959 u22 22),Z1500,Z1500⟩,⟨(R Z2432 u103 103),Z5958,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3233,(R (R Z6982 u34 34) u98 98),Z3233,Z3233⟩⟩,⟨⟨Z764,Z4470,Z764,Z764⟩,⟨Z1635,Z5177,Z1635,Z1635⟩,⟨Z2626,(R Z6294 u16 16),Z2626,Z2626⟩,⟨Z3385,(R (R Z7128 u34 34) u98 98),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3729,(R Z7406 u16 16),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1013,(R (R Z4762 u8 8) u72 72),Z1013,Z1013⟩,⟨(R (R Z2059 u72 72) u103 103),(R Z5448 u22 22),(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,⟨(R u120 Z2887 120),Z6682,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z3980 u8 8) u72 72),Z7560,(R (R Z324 u5 5) u8 8)⟩,⟨(R u27 Z1364 27),(R (R Z4851 u8 8) u72 72),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2350 u38 38),Z5723,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3100,Z6853,Z3100,Z3100⟩⟩,⟨⟨Z666,Z4280,Z7795,Z666⟩,⟨Z1529,Z5022,Z1529,Z1529⟩,⟨Z2465,Z6022,Z2465,Z2465⟩,⟨Z3270,Z7006,Z3270,Z3270⟩⟩,⟨⟨Z815,Z4550,Z815,Z815⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5317 u22 22) u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2673 u36 36) u56 56),Z6370,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3463,Z7147,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3784,(R (R (R Z7450 u16 16) u34 34) u98 98),(R u65 Z115 65)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R (R Z4789 u8 8) u36 36) u72 72),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨Z2170,(R Z5488 u22 22),Z2170,Z2170⟩,⟨(R u121 Z2931 121),Z6726,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u10 Z471 10),(R (R Z4014 u8 8) u72 72),Z7718,(R u10 Z471 10)⟩,⟨(R u91 Z1393 91),(R (R Z4873 u8 8) u72 72),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2374,(R Z5762 u36 36),Z2374,Z2374⟩,⟨(R u121 Z3144 121),Z6881,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z699,(R (R Z4332 u22 22) u36 36),Z7840,Z699⟩,⟨Z1546,Z5081,Z1546,Z1546⟩,⟨(R u121 Z2525 121),Z6086,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u120 Z3299 120),Z7030,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R Z878 u85 85),Z4624,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R (R Z1866 u98 98) u108 108),Z5345,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2697,(R (R Z6535 u34 34) u98 98),Z2697,Z2697⟩,⟨Z3525,(R Z7305 u16 16),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z175,Z3823,(R Z7474 u16 16),Z175⟩,⟨(R u21 Z1164 21),(R (R (R Z4806 u8 8) u22 22) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u44 Z2233 44),Z5540,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2947 57),Z6776,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4080,(R (R Z7754 u34 34) u98 98),(R u91 Z550 91)⟩,⟨(R u91 Z1427 91),(R (R Z4896 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2398,Z5799,Z2398,Z2398⟩,⟨Z3194,Z6924,Z3194,Z3194⟩⟩,⟨⟨Z724,Z4387,Z724,Z724⟩,⟨(R u91 Z1580 91),Z5127,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2582,Z6154,Z2582,Z2582⟩,⟨Z3339,(R Z7073 u16 16),Z3339,Z3339⟩⟩,⟨⟨Z924,Z4704,Z924,Z924⟩,⟨(R u101 Z1899 101),(R Z5373 u36 36),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 Z2781 120),(R (R Z6560 u34 34) u98 98),(R u120 Z2781 120),(R u120 Z2781 120)⟩,⟨Z3593,(R (R Z7359 u34 34) u98 98),Z3593,Z3593⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40457 ok40457)
