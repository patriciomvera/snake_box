import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s30455 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087604776) (lf 57349) (lf 57349)) (node (lf 12416524425) (lf 136352864600136) (lf 12416524425) (lf 12416524425)) (node (lf 1053962173263921290) (lf 1062937482116726792) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 2023639) (lf 122058944790596) (lf 2023639) (lf 2023639))) (node (node (lf 9740205152083657170948) (lf 1008893187278503966) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 93091568025198314593337364) (lf 1008916278163537992) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101255881) (lf 8191147079233580695564) (lf 15101255881) (lf 15101255881)) (lf 70927023841345)) (node (node (lf 10268893331) (lf 1135012668542779456) (lf 10268893331) (lf 10268893331)) (node (lf 1423205656265465914) (lf 891811141637423112) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 141302345490593) (lf 9445624756539425865742) (lf 141302345490593) (lf 141302345490593)) (lf 3408153)) (node (node (lf 999903581552427150) (lf 10470227992) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 9445602264933595480224) (lf 1112503470458011718) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 110620845065368920025317422) (lf 7674737335355692335136) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3391829))) (node (node (node (lf 1204359) (lf 15033172035) (lf 1204359) (lf 1204359)) (node (lf 1941645) (lf 139654889193596) (lf 1941645) (lf 1941645)) (node (lf 7449731087) (lf 8781532959386884407304) (lf 7449731087) (lf 7449731087)) (node (lf 16980599019) (lf 8781650087062056714310) (lf 16980599019) (lf 16980599019))) (node (node (lf 17985282052) (lf 1116999921246863400) (lf 17985282052) (lf 17985282052)) (node (lf 2023609) (lf 125354795466852) (lf 2023609) (lf 2023609)) (node (lf 1117015867253227720) (lf 1062958373106401292) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 70926084087873)) (node (node (lf 88520954929301) (lf 1008922874092453972) (lf 88520954929301) (lf 88520954929301)) (node (lf 9298023808194401697948) (lf 9396215820) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 195720855199842) (lf 87970862596116) (lf 195720855199842) (lf 195720855199842)) (lf 3424553)) (node (node (lf 123708011454621) (lf 13423050824) (lf 123708011454621) (lf 123708011454621)) (node (lf 11953940565910645915652) (lf 135805525540958) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1007733) (lf 1071986464424575008) (lf 1007733) (lf 1007733)) (lf 3309923))) (node (node (node (lf 4630683653) (lf 864774700667502616) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176731410598) (lf 783718704608559144) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14430150867) (lf 15838806024) (lf 14430150867) (lf 14430150867)) (node (lf 139105067180221) (lf 130856782774366) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 188435) (lf 1026919680415924276) (lf 188435) (lf 188435)) (node (lf 4362543145) (lf 864790092018352180) (lf 4362543145) (lf 4362543145)) (node (lf 69825498701911) (lf 9445804899425009385484) (lf 69825498701911) (lf 69825498701911)) (lf 1157564758855778496)) (node (node (lf 6789122479188201341064) (lf 1144031962425442390) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12819325103) (lf 9933086740) (lf 12819325103) (lf 12819325103)) (node (lf 131407143297191) (lf 8781541973183208931348) (lf 131407143297191) (lf 131407143297191)) (lf 3359031)) (node (node (lf 1482921) (lf 10604118046) (lf 1482921) (lf 1482921)) (node (lf 963880284776317062) (lf 5903588682303826657288) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1859763) (lf 114361021104176) (lf 1859763) (lf 1859763)) (lf 3359091))) (node (node (node (lf 9597689991) (lf 102265051504698) (lf 9597689991) (lf 9597689991)) (node (lf 12953460911) (lf 98966516400180) (lf 12953460911) (lf 12953460911)) (node (lf 16443416725) (lf 81373255860236) (lf 16443416725) (lf 16443416725)) (lf 141304358985951)) (node (node (lf 86321931657349) (lf 1116994971498381370) (lf 86321931657349) (lf 86321931657349)) (node (lf 9150449853405299277976) (lf 9372081002112122585152) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1843297) (lf 96766553096206) (lf 1843297) (lf 1843297)) (lf 3195149)) (node (node (lf 2214846479) (lf 126453166243942) (lf 2214846479) (lf 2214846479)) (node (lf 96718788228421268019740704) (lf 129754183655472) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16846282987) (lf 7305703374689027883040) (lf 16846282987) (lf 16846282987)) (lf 3260741)) (node (node (lf 11745419427) (lf 109963242962996) (lf 11745419427) (lf 11745419427)) (node (lf 114912455598217) (lf 9445372551661757775880) (lf 114912455598217) (lf 114912455598217)) (node (lf 16712114389) (lf 122058407919676) (lf 16712114389) (lf 16712114389)) (lf 3539325)))) (node (node (node (node (lf 286727) (lf 12080734260) (lf 286727) (lf 286727)) (node (lf 163834346455074) (lf 123159664394326) (lf 163834346455074) (lf 163834346455074)) (node (lf 15906480325) (lf 7305703361494888349704) (lf 15906480325) (lf 15906480325)) (node (lf 1693419988264583224) (lf 15839297604) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 756688309476966532) (lf 1134993976845107230) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 16443187381) (lf 1026937273742819412) (lf 16443187381) (lf 16443187381)) (node (lf 14430052505) (lf 7231970430594467725324) (lf 14430052505) (lf 14430052505)) (lf 70927023743073)) (node (node (lf 14429642899) (lf 954873081494143048) (lf 14429642899) (lf 14429642899)) (node (lf 16980091067) (lf 16577003528) (lf 16980091067) (lf 16980091067)) (node (lf 141302345375905) (lf 9445669792535699652622) (lf 141302345375905) (lf 141302345375905)) (lf 3162395)) (node (node (lf 53330676293663) (lf 105563317338136) (lf 53330676293663) (lf 53330676293663)) (node (lf 565315) (lf 129755661099078) (lf 565315) (lf 565315)) (node (lf 140203773485231) (lf 8781541979780278698016) (lf 140203773485231) (lf 140203773485231)) (lf 3490135))) (node (node (node (lf 1335435) (lf 1138800) (lf 1335435) (lf 1335435)) (node (lf 3288719375) (lf 6641611576436974796824) (lf 3288719375) (lf 3288719375)) (node (lf 12396716473473078771784) (lf 108860778528776) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 17114816731) (lf 1071986466974711878) (lf 17114816731) (lf 17114816731))) (node (node (lf 1216014782356905990) (lf 900815592314437678) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1564839) (lf 1117019161895043174) (lf 1564839) (lf 1564839)) (node (lf 1117015867253129368) (lf 114358605185036) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 141304359002305)) (node (node (lf 10805780631) (lf 1117009265149542484) (lf 10805780631) (lf 10805780631)) (node (lf 4362592287) (lf 806225706689396750) (lf 4362592287) (lf 4362592287)) (node (lf 15906676963) (lf 7674638249566820237332) (lf 15906676963) (lf 15906676963)) (lf 3260715)) (node (node (lf 8265006124671624773784) (lf 15302099044) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8412670172895966150788) (lf 1933431) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 111830139851395718072385586) (lf 1062952877964099632) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3457381))) (node (node (node (lf 13221568645) (lf 1008889888743620632) (lf 13221568645) (lf 13221568645)) (node (lf 1071961176664227982) (lf 1008898685977493544) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14698569875) (lf 1153051256106778632) (lf 14698569875) (lf 14698569875)) (node (lf 139104664527037) (lf 9445804944504986124382) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 945853788350218387) (lf 1116991672963498036) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 8120639529) (lf 9298167921729048674362) (lf 8120639529) (lf 8120639529)) (node (lf 12913288357932668993614) (lf 7674512145478718750734) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3252619)) (node (node (lf 155035032076306) (lf 123158389456992) (lf 155035032076306) (lf 155035032076306)) (node (lf 17114325167) (lf 882803943993278496) (lf 17114325167) (lf 17114325167)) (node (lf 1108016365720617126) (lf 1062963871201493012) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3195197)) (node (node (lf 15369314437) (lf 105564391079976) (lf 15369314437) (lf 15369314437)) (node (lf 1646665) (lf 7305541231908302716936) (lf 1646665) (lf 1646665)) (node (lf 8389599349) (lf 1062971569662050352) (lf 8389599349) (lf 8389599349)) (lf 3252619))) (node (node (node (lf 10134610055) (lf 116561320050772) (lf 10134610055) (lf 10134610055)) (node (lf 1466419) (lf 1008908581582143546) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672278) (lf 6493974566855176880140) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 140204578824415)) (node (node (lf 117110136316053) (lf 900825487919087680) (lf 117110136316053) (lf 117110136316053)) (node (lf 1007675) (lf 1144031961552912470) (lf 1007675) (lf 1007675)) (node (lf 70925010329681) (lf 103363622961166) (lf 70925010329681) (lf 70925010329681)) (lf 3326221)) (node (node (lf 52228882882575) (lf 1144040762276560998) (lf 52228882882575) (lf 52228882882575)) (node (lf 141300197744801) (lf 1071953476324278320) (lf 141300197744801) (lf 141300197744801)) (node (lf 1135037413930598604) (lf 1062946279820492832) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3227975)) (node (node (lf 15503515783) (lf 105565599039546) (lf 15503515783) (lf 15503515783)) (node (lf 876623) (lf 7674512142180183867400) (lf 876623) (lf 876623)) (node (lf 16980549813) (lf 1071986466303623228) (lf 16980549813) (lf 16980549813)) (lf 3441023)))) (node (node (node (node (lf 548899) (lf 12886040640) (lf 548899) (lf 548899)) (node (lf 1548465) (lf 138553498501216) (lf 1548465) (lf 1548465)) (node (lf 6376005711) (lf 1062946278209880072) (lf 6376005711) (lf 6376005711)) (node (lf 17249018041) (lf 9445804930211334963268) (lf 17249018041) (lf 17249018041))) (node (node (lf 900812294652502150) (lf 810740301231980584) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 9002857885867424759956) (lf 1008923974744932438) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101239449) (lf 7674728317161321299980) (lf 15101239449) (lf 15101239449)) (lf 70926889590881)) (node (node (lf 7895918115861830975622) (lf 1035937874786959432) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 139101174472885) (lf 806222408020246540) (lf 139101174472885) (lf 139101174472885)) (node (lf 7181475939) (lf 130851414065166) (lf 7181475939) (lf 7181475939)) (lf 3293467)) (node (node (lf 1297089473536073752) (lf 138548666662936) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 1630403) (lf 1153057307581481030) (lf 1630403) (lf 1630403)) (node (lf 139654017663150) (lf 1062963872006799392) (lf 139654017663150) (lf 139654017663150)) (lf 3277149))) (node (node (node (lf 1597603) (lf 16912572540) (lf 1597603) (lf 1597603)) (node (lf 4228243471) (lf 954849992890810398) (lf 4228243471) (lf 4228243471)) (node (lf 1513271053890756680) (lf 8191291192222633558024) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 9372081034554964132026) (lf 1062971571809534032) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 96217938911367) (lf 95665028358190) (lf 96217938911367) (lf 96217938911367)) (node (lf 2023591) (lf 1135043456009207928) (lf 2023591) (lf 2023591)) (node (lf 137453853434066) (lf 122055186694156) (lf 137453853434066) (lf 137453853434066)) (lf 141304224751841)) (node (node (lf 10805780629) (lf 1144030866671910996) (lf 10805780629) (lf 10805780629)) (node (lf 8523341883) (lf 806232304161914900) (lf 8523341883) (lf 8523341883)) (node (lf 15906676933) (lf 8781442893991406600212) (lf 15906676933) (lf 15906676933)) (lf 3211569)) (node (node (lf 319523) (lf 16912711804) (lf 319523) (lf 319523)) (node (lf 98530627489893313900199942) (lf 17180917811) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007251) (lf 107763951239216) (lf 2007251) (lf 2007251)) (lf 3424615))) (node (node (node (lf 1220741) (lf 1116976279800709144) (lf 1220741) (lf 1220741)) (node (lf 62126769446959) (lf 954858788983832622) (lf 62126769446959) (lf 62126769446959)) (node (lf 7852433477) (lf 78074720927756) (lf 7852433477) (lf 7852433477)) (lf 1139548161054703804)) (node (node (lf 10182981044251920580612) (lf 1144021519816441908) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12416622745) (lf 1008911877164236864) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862871) (lf 8781316789903305113614) (lf 140202833862871) (lf 140202833862871)) (lf 3547567)) (node (node (lf 103914386137229) (lf 1135030264486920288) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738221944865) (lf 12013797408) (lf 35738221944865) (lf 35738221944865)) (node (lf 8255299691) (lf 8781650059574266019860) (lf 8255299691) (lf 8255299691)) (lf 3375425)) (node (node (lf 1026919682362589316) (lf 136350717116456) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 44535120437257) (lf 1062926487000285192) (lf 44535120437257) (lf 44535120437257)) (node (lf 8389566565) (lf 140749300564016) (lf 8389566565) (lf 8389566565)) (lf 3449251))) (node (node (node (lf 13356032135) (lf 136349911965816) (lf 13356032135) (lf 13356032135)) (node (lf 417811) (lf 1135009371148746810) (lf 417811) (lf 417811)) (node (lf 14967038151) (lf 8191075021639542636556) (lf 14967038151) (lf 14967038151)) (lf 9445881521099734106302)) (node (node (lf 7822230220957885309074) (lf 1008911878976176192) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 137451571470514) (lf 9298276029010826690656) (lf 137451571470514) (lf 137451571470514)) (node (lf 6510223393) (lf 1062957273728974862) (lf 6510223393) (lf 6510223393)) (lf 3260687)) (node (node (lf 122606352326799) (lf 138551552344176) (lf 122606352326799) (lf 122606352326799)) (node (lf 141300197728417) (lf 12617441340) (lf 141300197728417) (lf 141300197728417)) (node (lf 62129856929839) (lf 1062952876890357792) (lf 62129856929839) (lf 62129856929839)) (lf 3260747)) (node (node (lf 1333096279248805926) (lf 138550948364346) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 1794253) (lf 8781316786604770230280) (lf 1794253) (lf 1794253)) (node (lf 9298276040562678857908) (lf 1062958376864497732) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 3309953)))) (node (node (node (node (lf 1204357) (lf 14228217940) (lf 1204357) (lf 1204357)) (node (lf 15906349233) (lf 16912449648) (lf 15906349233) (lf 15906349233)) (node (lf 7449731143) (lf 7674728314962298044424) (lf 7449731143) (lf 7449731143)) (node (lf 8389615723) (lf 8781587036667273412678) (lf 8389615723) (lf 8389615723))) (node (node (lf 1155085) (lf 954870334661230632) (lf 1155085) (lf 1155085)) (node (lf 1515699) (lf 123155772211296) (lf 1515699) (lf 1515699)) (node (lf 16711950537) (lf 8781532961585907662860) (lf 16711950537) (lf 16711950537)) (lf 70926889394241)) (node (node (lf 31338296188937) (lf 1135017070347386952) (lf 31338296188937) (lf 31338296188937)) (node (lf 12685058205) (lf 1112503466565697548) (lf 12685058205) (lf 12685058205)) (node (lf 15772475619) (lf 9445804900524521013262) (lf 15772475619) (lf 15772475619)) (lf 3277089)) (node (node (lf 123705863954585) (lf 11678220334) (lf 123705863954585) (lf 123705863954585)) (node (lf 55531042054213) (lf 129756331696208) (lf 55531042054213) (lf 55531042054213)) (node (lf 70926084202545) (lf 9445732852826087604256) (lf 70926084202545) (lf 70926084202545)) (lf 3277151))) (node (node (node (lf 1409359877) (lf 85772108652568) (lf 1409359877) (lf 1409359877)) (node (lf 131403519221903) (lf 86871888494622) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027423944) (lf 122054918258696) (lf 14027423944) (lf 14027423944)) (node (lf 8658067517) (lf 140751448047696) (lf 8658067517) (lf 8658067517))) (node (node (lf 783713206178758790) (lf 900818890849321012) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362543157) (lf 8486511175887282241582) (lf 4362543157) (lf 4362543157)) (node (lf 23354900576) (lf 130851279847436) (lf 23354900576) (lf 23354900576)) (lf 1157564759124410592)) (node (node (lf 101715631349897) (lf 117660831318102) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953575611) (lf 891811142442729492) (lf 12953575611) (lf 12953575611)) (node (lf 61029808365639) (lf 8781532965983954173972) (lf 61029808365639) (lf 61029808365639)) (lf 3424565)) (node (node (lf 1384611) (lf 102265185058846) (lf 1384611) (lf 1384611)) (node (lf 127008023060679) (lf 130857722863726) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056419) (lf 108863462883376) (lf 2056419) (lf 2056419)) (lf 3285391))) (node (node (node (lf 1006706695) (lf 86871888715806) (lf 1006706695) (lf 1006706695)) (node (lf 1369155863667154990) (lf 1135002774078980142) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14295916693) (lf 6493920523659648335884) (lf 14295916693) (lf 14295916693)) (lf 115457138711704186634747966)) (node (node (lf 99516071190675) (lf 963872584167505978) (lf 99516071190675) (lf 99516071190675)) (node (lf 16711688377) (lf 1116998268758130752) (lf 16711688377) (lf 16711688377)) (node (lf 1008928926708973726) (lf 9445453619753585475598) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3227913)) (node (node (lf 103364831715468) (lf 125357412712548) (lf 103364831715468) (lf 103364831715468)) (node (lf 70922862469153) (lf 1071955128343183392) (lf 70922862469153) (lf 70922862469153)) (node (lf 16040960235) (lf 140747421515796) (lf 16040960235) (lf 16040960235)) (lf 3547567)) (node (node (lf 6912598055) (lf 123156980039726) (lf 6912598055) (lf 6912598055)) (node (lf 14027399367) (lf 5903597689503081414664) (lf 14027399367) (lf 14027399367)) (node (lf 7852564533) (lf 107764756545596) (lf 7852564533) (lf 7852564533)) (lf 3187075))) (node (node (node (lf 9740061028098481635332) (lf 864777999202385950) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1466515) (lf 1116998271174115392) (lf 1466515) (lf 1466515)) (node (lf 15101255893) (lf 9445453618654073847820) (lf 15101255893) (lf 15101255893)) (lf 2105473)) (node (node (lf 1677910035) (lf 105562445316160) (lf 1677910035) (lf 1677910035)) (node (lf 68723839311931) (lf 108863664611398) (lf 68723839311931) (lf 68723839311931)) (node (lf 17248821471) (lf 8191246159524894654478) (lf 17248821471) (lf 17248821471)) (lf 3227925)) (node (node (lf 855771900802154638) (lf 1144050654123114616) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 141300197630113) (lf 13154803780) (lf 141300197630113) (lf 141300197630113)) (node (lf 69826438324327) (lf 107762877497376) (lf 69826438324327) (lf 69826438324327)) (lf 3244369)) (node (node (lf 11342766217) (lf 136352327729216) (lf 11342766217) (lf 11342766217)) (node (lf 1925315) (lf 7305631303900850290696) (lf 1925315) (lf 1925315)) (node (lf 974935) (lf 114362363281476) (lf 974935) (lf 974935)) (lf 1597596))))) (node (node (node (node (node (lf 155653) (lf 11678081070) (lf 155653) (lf 155653)) (node (lf 101716705222793) (lf 138551887888456) (lf 101716705222793) (lf 101716705222793)) (node (lf 14027432133) (lf 8781370829800298774536) (lf 14027432133) (lf 14027432133)) (node (lf 2039929) (lf 1062971571004227652) (lf 2039929) (lf 2039929))) (node (node (lf 110511187370119) (lf 1035914785042776094) (lf 110511187370119) (lf 110511187370119)) (node (lf 11363716797751741530132) (lf 109961632677960) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16711950551) (lf 96766418878476) (lf 16711950551) (lf 16711950551)) (lf 70927023808625)) (node (node (lf 10671562903) (lf 1135014321366990912) (lf 10671562903) (lf 10671562903)) (node (lf 106115557187765) (lf 1112497968739041288) (lf 106115557187765) (lf 106115557187765)) (node (lf 17248821457) (lf 114358739402766) (lf 17248821457) (lf 17248821457)) (lf 3473689)) (node (node (lf 1318945) (lf 92369177608216) (lf 1318945) (lf 1318945)) (node (lf 9445602264933327044768) (lf 13289021510) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 110621361578709332567638062) (lf 8191246169420499304480) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3359063))) (node (node (node (lf 1335431) (lf 15033983072) (lf 1335431) (lf 1335431)) (node (lf 15906349197) (lf 756690509506084888) (lf 15906349197) (lf 15906349197)) (node (lf 1712209) (lf 9445615746041636225032) (lf 1712209) (lf 1712209)) (node (lf 16980599003) (lf 15839313990) (lf 16980599003) (lf 16980599003))) (node (node (lf 918820095354028164) (lf 1135014319756378152) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1564851) (lf 1117018062383415396) (lf 1564851) (lf 1564851)) (node (lf 1008923978503880856) (lf 8781541968785162420236) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 116061638510497148122693696)) (node (node (lf 84122774184073) (lf 1035944471856726100) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564735) (lf 16577036300) (lf 1564735) (lf 1564735)) (node (lf 195719848542276) (lf 8781370836397368541204) (lf 195719848542276) (lf 195719848542276)) (lf 3457321)) (node (node (lf 123708011454617) (lf 14228357204) (lf 123708011454617) (lf 123708011454617)) (node (lf 7822338331541218279556) (lf 1071978769118249054) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 958563) (lf 1153051257717391392) (lf 958563) (lf 958563)) (lf 3375461))) (node (node (node (lf 9463472261) (lf 878307490654584856) (lf 9463472261) (lf 9463472261)) (node (lf 1071953480082833550) (lf 837761900137103400) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14698586323) (lf 130851011411976) (lf 14698586323) (lf 14698586323)) (node (lf 141304224719085) (lf 140752387571806) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 679955) (lf 1035926879670681652) (lf 679955) (lf 679955)) (node (lf 4362543129) (lf 864793390553235514) (lf 4362543129) (lf 4362543129)) (node (lf 53332690001951) (lf 5903624714399380570126) (lf 53332690001951) (lf 53332690001951)) (lf 1157563659344150720)) (node (node (lf 18924945426) (lf 1144031966183538774) (lf 18924945426) (lf 18924945426)) (node (lf 12819325087) (lf 129754385776660) (lf 12819325087) (lf 12819325087)) (node (lf 1108016365720846534) (lf 9445624759837960749076) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3408183)) (node (node (lf 1384581) (lf 139648580960286) (lf 1384581) (lf 1384581)) (node (lf 1035937878814244998) (lf 6493884492663606050824) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1728691) (lf 1062963873080541232) (lf 1728691) (lf 1728691)) (lf 3391859))) (node (node (node (lf 10134560903) (lf 105563586388032) (lf 10134560903) (lf 10134560903)) (node (lf 106114751783081) (lf 1116991674104348724) (lf 106114751783081) (lf 106114751783081)) (node (lf 134704470204565) (lf 1062930885315297292) (lf 134704470204565) (lf 134704470204565)) (lf 141304358887647)) (node (node (lf 99516339658901) (lf 1135009370007896122) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228358203) (lf 1135017065582559304) (lf 4228358203) (lf 4228358203)) (node (lf 6510338129) (lf 1062946278612533262) (lf 6510338129) (lf 6510338129)) (lf 3244301)) (node (node (lf 6375612447) (lf 126456924340326) (lf 6375612447) (lf 6375612447)) (node (lf 106115691421857) (lf 129754386006064) (lf 106115691421857) (lf 106115691421857)) (node (lf 16980484325) (lf 7674638256163890004000) (lf 16980484325) (lf 16980484325)) (lf 3342661)) (node (node (lf 15503515811) (lf 123157382692916) (lf 15503515811) (lf 15503515811)) (node (lf 13490495625) (lf 5903624711100845686792) (lf 13490495625) (lf 13490495625)) (node (lf 16712114357) (lf 15839232060) (lf 16712114357) (lf 16712114357)) (lf 3359103)))) (node (node (node (node (lf 548871) (lf 13087703092) (lf 548871) (lf 548871)) (node (lf 163834346553390) (lf 139652339056726) (lf 163834346553390) (lf 163834346553390)) (node (lf 13758931085) (lf 7674638242969750470664) (lf 13758931085) (lf 13758931085)) (node (lf 1693423836756623416) (lf 130855037943876) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 900803497552822404) (lf 1144001176099864606) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12685058197) (lf 116558702444628) (lf 12685058197) (lf 12685058197)) (node (lf 16711868569) (lf 103363488743436) (lf 16711868569) (lf 16711868569)) (lf 70927023743041)) (node (node (lf 10671546503) (lf 963880280748900424) (lf 10671546503) (lf 10671546503)) (node (lf 139100906021021) (lf 129754385678344) (lf 139100906021021) (lf 139100906021021)) (node (lf 1153045214564843680) (lf 122055320911886) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3195163)) (node (node (lf 53330676293657) (lf 109961363914776) (lf 53330676293657) (lf 53330676293657)) (node (lf 581699) (lf 135805525344326) (lf 581699) (lf 581699)) (node (lf 140203773452463) (lf 9445624766435030515744) (lf 140203773452463) (lf 140203773452463)) (lf 3539287))) (node (node (node (lf 1597579) (lf 1597552) (lf 1597579) (lf 1597579)) (node (lf 7449485359) (lf 9371729699350954491928) (lf 7449485359) (lf 7449485359)) (node (lf 1513262256791076936) (lf 1062958372837965832) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 17114816699) (lf 1153051260267528262) (lf 17114816699) (lf 17114816699))) (node (node (lf 1216014783430647814) (lf 954858787842981934) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1564823) (lf 136349911810160) (lf 1564823) (lf 1564823)) (node (lf 1117015867118911640) (lf 1062963870664622092) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 141304358969569)) (node (node (lf 10268893321) (lf 1135023663659057236) (lf 10268893321) (lf 10268893321)) (node (lf 8523358271) (lf 846775145766289422) (lf 8523358271) (lf 8523358271)) (node (lf 15369789637) (lf 8191147083631627206676) (lf 15369789637) (lf 15369789637)) (lf 3309867)) (node (node (lf 1008911880453079196) (lf 15436316774) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1630279) (lf 2023660) (lf 1630279) (lf 1630279)) (node (lf 2023669) (lf 7305793455477668479024) (lf 2023669) (lf 2023669)) (lf 3539301))) (node (node (node (lf 10000375941) (lf 1035911486507892760) (lf 10000375941) (lf 10000375941)) (node (lf 1450033) (lf 92369446633512) (lf 1450033) (lf 1450033)) (node (lf 8043744303020015894674) (lf 9445804897225986129928) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153060609606975724) (lf 15973843054) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1220629) (lf 1135006071473012788) (lf 1220629) (lf 1220629)) (node (lf 8120639513) (lf 1135009369001164858) (lf 8120639513) (lf 8120639513)) (node (lf 12913153249393488019486) (lf 8191020979543525720078) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3318163)) (node (node (lf 88521223348365) (lf 1117015862219309152) (lf 88521223348365) (lf 88521223348365)) (node (lf 17114325151) (lf 891800695136108576) (lf 17114325151) (lf 17114325151)) (node (lf 9076870067985174806694) (lf 8781587009179482718228) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3277117)) (node (node (lf 1482885) (lf 109962437656616) (lf 1482885) (lf 1482885)) (node (lf 44535120453701) (lf 7674476113383164837896) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121131109) (lf 8781650074967428808752) (lf 8121131109) (lf 8121131109)) (lf 3375481))) (node (node (node (lf 11208351879) (lf 117658214293590) (lf 11208351879) (lf 11208351879)) (node (lf 434227) (lf 1026922980091658298) (lf 434227) (lf 434227)) (node (lf 12618104419007622332438) (lf 7231844329804901122060) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 140204578824383)) (node (node (lf 117110136348821) (lf 954868683447631936) (lf 117110136348821) (lf 117110136348821)) (node (lf 104466222637234) (lf 1117015860944175200) (lf 104466222637234) (lf 104466222637234)) (node (lf 53332689952801) (lf 7305793436785970806798) (lf 53332689952801) (lf 53332689952801)) (lf 3162383)) (node (node (lf 88521357582479) (lf 136348770959472) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557171361) (lf 891816092325429308) (lf 106115557171361) (lf 106115557171361)) (node (lf 1957999) (lf 8781442900588476366880) (lf 1957999) (lf 1957999)) (lf 3342663)) (node (node (lf 1384489) (lf 109963645616186) (lf 1384489) (lf 1384489)) (node (lf 876611) (lf 8191020976244990836744) (lf 876611) (lf 876611)) (node (lf 16443547861) (lf 7674737355146901635140) (lf 16443547861) (lf 16443547861)) (lf 3506559)))) (node (node (node (node (lf 9518817198302440767492) (lf 13087801408) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1450125) (lf 139653010145376) (lf 1450125) (lf 1450125)) (node (lf 7449747535) (lf 103363220307976) (lf 7449747535) (lf 7449747535)) (node (lf 1153058410315284664) (lf 8191291226307494019142) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 900812294652502148) (lf 878300894658461736) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 466983) (lf 1117010365802020950) (lf 466983) (lf 466983)) (node (lf 16711852233) (lf 8191237151226128269324) (lf 16711852233) (lf 16711852233)) (lf 70926889590849)) (node (node (lf 1253401) (lf 109960491827272) (lf 1253401) (lf 1253401)) (node (lf 12953559197) (lf 806225706555179020) (lf 12953559197) (lf 12953559197)) (node (lf 7181492323) (lf 140747018862606) (lf 7181492323) (lf 7181492323)) (lf 3326235)) (node (node (lf 106113677910173) (lf 139648178307096) (lf 106113677910173) (lf 106113677910173)) (node (lf 1728707) (lf 13960110160) (lf 1728707) (lf 1728707)) (node (lf 139654017630382) (lf 8781587015776552484896) (lf 139654017630382) (lf 139654017630382)) (lf 3342685))) (node (node (node (lf 7158066364012550996100) (lf 16913031292) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449468943) (lf 963857192145567774) (lf 7449468943) (lf 7449468943)) (node (lf 123709085556937) (lf 114358336749576) (lf 123709085556937) (lf 123709085556937)) (node (lf 2072701) (lf 8781650092559614853200) (lf 2072701) (lf 2072701))) (node (node (lf 86871016292486) (lf 1116988374428614702) (lf 86871016292486) (lf 86871016292486)) (node (lf 2023575) (lf 1144050655263965304) (lf 2023575) (lf 2023575)) (node (lf 8389402709) (lf 1062971567246131212) (lf 8389402709) (lf 8389402709)) (lf 141304224751809)) (node (node (lf 101715094446217) (lf 1008923973604081750) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228243487) (lf 806241100255068180) (lf 4228243487) (lf 4228243487)) (node (lf 16443547845) (lf 7674728321559367811092) (lf 16443547845) (lf 16443547845)) (lf 3309873)) (node (node (lf 811043) (lf 17046929534) (lf 811043) (lf 811043)) (node (lf 98531217785703672605851654) (lf 17181335680) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007219) (lf 1062957276010676272) (lf 2007219) (lf 2007219)) (lf 3457383))) (node (node (node (lf 13221666949) (lf 1134990678310223896) (lf 13221666949) (lf 13221666949)) (node (lf 62126769446953) (lf 1008901984512376878) (lf 62126769446953) (lf 62126769446953)) (node (lf 5704818709) (lf 1062927586780364812) (lf 5704818709) (lf 5704818709)) (lf 1153060609204256956)) (node (node (lf 10182981059645083369476) (lf 864793392365174842) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16711622837) (lf 9150593972437638709312) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862815) (lf 9445399576558056931342) (lf 140202833862815) (lf 140202833862815)) (lf 3383707)) (node (node (lf 846764701413179532) (lf 1144037459983581280) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 70922862567473) (lf 10738393120) (lf 70922862567473) (lf 70922862567473)) (node (lf 909419) (lf 9445732846229017837588) (lf 909419) (lf 909419)) (lf 3408193)) (node (node (lf 1368103) (lf 138549740404776) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 8781280757807751200776) (lf 114912455614661) (lf 114912455614661)) (node (lf 8389566549) (lf 1071986465498316848) (lf 8389566549) (lf 8389566549)) (lf 3473785))) (node (node (node (lf 7305658333200028598407) (lf 136352529350776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1482931) (lf 1144016570403504186) (lf 1482931) (lf 1482931)) (node (lf 14967038103) (lf 87970325725196) (lf 14967038103) (lf 14967038103)) (lf 9445881521099733975230)) (node (node (lf 7822230218758660702340) (lf 1008913531800387648) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 137451705688242) (lf 1135043453861691504) (lf 137451705688242) (lf 137451705688242)) (node (lf 8657838113) (lf 8781532962685419290638) (lf 8657838113) (lf 8657838113)) (lf 3293455)) (node (node (lf 122608365609119) (lf 139647305891952) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115288670369) (lf 129754990010428) (lf 106115288670369) (lf 106115288670369)) (node (lf 69826572574823) (lf 7305793446681575456800) (lf 69826572574823) (lf 69826572574823)) (lf 3342667)) (node (node (lf 1333096278779019272) (lf 109964048269376) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1925325) (lf 6493974564656153624584) (lf 1925325) (lf 1925325)) (node (lf 991351) (lf 8781541999571487998020) (lf 991351) (lf 991351)) (lf 10201686040)))) (node (node (node (node (lf 1335429) (lf 14228676692) (lf 1335429) (lf 1335429)) (node (lf 15906250893) (lf 17046683760) (lf 15906250893) (lf 15906250893)) (node (lf 5302181903) (lf 8191237149027105013768) (lf 5302181903) (lf 5302181903)) (node (lf 8389615675) (lf 9445669823322025230406) (lf 8389615675) (lf 8389615675))) (node (node (lf 17985282052) (lf 1035935127954047016) (lf 17985282052) (lf 17985282052)) (node (lf 1564857) (lf 1117015863360159840) (lf 1564857) (lf 1564857)) (node (lf 15101141145) (lf 9445615748240659480588) (lf 15101141145) (lf 15101141145)) (lf 70926621089889)) (node (node (lf 10330428900450345598996) (lf 1144024265844047944) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16980091061) (lf 999897532962947084) (lf 16980091061) (lf 16980091061)) (node (lf 15504007331) (lf 6493974571253223391252) (lf 15504007331) (lf 15504007331)) (lf 3326241)) (node (node (lf 123708011454623) (lf 12080873524) (lf 123708011454623) (lf 123708011454623)) (node (lf 11953940565910847266882) (lf 1112519963803762768) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 62129856716849) (lf 15839002656) (lf 62129856716849) (lf 62129856716849)) (lf 3318163))) (node (node (node (lf 4630585349) (lf 878294296514854936) (lf 4630585349) (lf 4630585349)) (node (lf 131403384938639) (lf 1116979579476443166) (lf 131403384938639) (lf 131403384938639)) (node (lf 15034097868) (lf 1062971566977695752) (lf 15034097868) (lf 15034097868)) (node (lf 14020102025499227619388) (lf 1071986467645800528) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1204243) (lf 954862086377865268) (lf 1204243) (lf 1204243)) (node (lf 3825639465) (lf 1008901981559586862) (lf 3825639465) (lf 3825639465)) (node (lf 23354900564) (lf 140746884644876) (lf 23354900564) (lf 23354900564)) (lf 1157564759124410560)) (node (node (lf 10805780617) (lf 1117010364661170262) (lf 10805780617) (lf 10805780617)) (node (lf 12953575599) (lf 891794098066341908) (lf 12953575599) (lf 12953575599)) (node (lf 13208400242012121219110) (lf 7674737328758622568468) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3473717)) (node (node (lf 15369314467) (lf 105563719991326) (lf 15369314467) (lf 15369314467)) (node (lf 127007083520135) (lf 135805659873390) (lf 127007083520135) (lf 127007083520135)) (node (lf 2056403) (lf 1062958375522320432) (lf 2056403) (lf 2056403)) (lf 3309935))) (node (node (node (lf 4764803079) (lf 92369446854696) (lf 4764803079) (lf 4764803079)) (node (lf 11216124835161333678120) (lf 1144009973333737518) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 117112149942421) (lf 7305577262904345001996) (lf 117112149942421) (lf 117112149942421)) (lf 115457138711704186634616894)) (node (node (lf 99516339626131) (lf 1008908580441292858) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416524441) (lf 1135012667536048192) (lf 12416524441) (lf 12416524441)) (node (lf 1144037465621479582) (lf 7231916388498450808846) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3260681)) (node (node (lf 103364630315148) (lf 1117018061242564708) (lf 103364630315148) (lf 103364630315148)) (node (lf 96716463925156082222497824) (lf 882803945067020336) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15906726115) (lf 1071986463619268628) (lf 15906726115) (lf 15906726115)) (lf 3178821)) (node (node (lf 11342766243) (lf 11677859886) (lf 11342766243) (lf 11342766243)) (node (lf 114912455614601) (lf 7231763262812585050120) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852433461) (lf 8781532987974186729532) (lf 7852433461) (lf 7852433461)) (lf 3219847))) (node (node (node (lf 9740205143286557491204) (lf 900806796221415454) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1482805) (lf 1135012669683630144) (lf 1482805) (lf 1482805)) (node (lf 14430150857) (lf 7231916387398939181068) (lf 14430150857) (lf 14430150857)) (lf 70927023841401)) (node (node (lf 2080579607) (lf 107215269527616) (lf 2080579607) (lf 2080579607)) (node (lf 68723570860085) (lf 806221308240166920) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101321377) (lf 108861181181966) (lf 15101321377) (lf 15101321377)) (lf 3277077)) (node (node (lf 999887088878010510) (lf 1144050657881211000) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 7121298999747529801888) (lf 16577495108) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 61030076833839) (lf 1062957274936934432) (lf 61030076833839) (lf 61030076833839)) (lf 3260753)) (node (node (lf 97318121824393) (lf 138551351017536) (lf 97318121824393) (lf 97318121824393)) (node (lf 1925339) (lf 7674566185375712411656) (lf 1925339) (lf 1925339)) (node (lf 2040055) (lf 1062963874422718532) (lf 2040055) (lf 2040055)) (lf 10604339230))))) (node (node (node (node (node (lf 286725) (lf 11677491246) (lf 286725) (lf 286725)) (node (lf 828759099802173576) (lf 139651399532616) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 15906513101) (lf 9445453616455050592264) (lf 15906513101) (lf 15906513101)) (node (lf 1693423836756623476) (lf 8781650085962545086532) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 110512261111943) (lf 86870747643934) (lf 110512261111943) (lf 110512261111943)) (node (lf 103916265447573) (lf 1135017067730141256) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101255833) (lf 1062946278478315532) (lf 15101255833) (lf 15101255833)) (lf 70927023808609)) (node (node (lf 10268893319) (lf 1144019867797536832) (lf 10268893319) (lf 10268893319)) (node (lf 139101174472891) (lf 1112503466297262088) (lf 139101174472891) (lf 139101174472891)) (node (lf 15101206689) (lf 1062963870798839822) (lf 15101206689) (lf 15101206689)) (lf 3490073)) (node (node (lf 35736342749209) (lf 98966247473176) (lf 35736342749209) (lf 35736342749209)) (node (lf 9445602263833815416992) (lf 13288529990) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 110621361578709332299202606) (lf 108862389141536) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3408215))) (node (node (node (lf 1597575) (lf 15302418532) (lf 1597575) (lf 1597575)) (node (lf 129754989985932) (lf 837755302798901272) (lf 129754989985932) (lf 129754989985932)) (node (lf 62127843434569) (lf 7674737322161552801800) (lf 62127843434569) (lf 62127843434569)) (node (lf 16980598971) (lf 130855172161606) (lf 16980598971) (lf 16980598971))) (node (node (lf 1171471) (lf 1144021519011135528) (lf 1171471) (lf 1171471)) (node (lf 1466535) (lf 1135032460892930148) (lf 1466535) (lf 1466535)) (node (lf 1117015867253227672) (lf 9445624755439914237964) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 141304359002361)) (node (node (lf 10268893333) (lf 116557561593940) (lf 10268893333) (lf 10268893333)) (node (lf 4362592315) (lf 129754385711116) (lf 4362592315) (lf 4362592315)) (node (lf 195720855199812) (lf 7231916391796985692180) (lf 195720855199812) (lf 195720855199812)) (lf 3162411)) (node (node (lf 864779649745649816) (lf 14362574934) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 8412634141899923931268) (lf 1933363) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1007715) (lf 7231970450385677025328) (lf 1007715) (lf 1007715)) (lf 3391845))) (node (node (node (lf 10000343173) (lf 900803497686532120) (lf 10000343173) (lf 10000343173)) (node (lf 1071961176731410574) (lf 864783497901375528) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14698602707) (lf 140746616209416) (lf 14698602707) (lf 14698602707)) (node (lf 141304224719037) (lf 1071986468585324638) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10134659219) (lf 98965375549492) (lf 10134659219) (lf 10134659219)) (node (lf 8120705081) (lf 9298023806540972556346) (lf 8120705081) (lf 8120705081)) (node (lf 69825498701855) (lf 6493920524759159963662) (lf 69825498701855) (lf 69825498701855)) (lf 3162371)) (node (node (lf 18925174814) (lf 1035951068926492768) (lf 18925174814) (lf 18925174814)) (node (lf 17114325179) (lf 135805524934676) (lf 17114325179) (lf 17114325179)) (node (lf 1108016365720846502) (lf 8191291198819703324692) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3522871)) (node (node (lf 1876137) (lf 95668786282536) (lf 1876137) (lf 1876137)) (node (lf 8486466154191170060422) (lf 6936606350433440595976) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9224480056518695862450) (lf 8781587024572645507120) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3473779))) (node (node (node (lf 11208302727) (lf 109964250284104) (lf 11208302727) (lf 11208302727)) (node (lf 12953460905) (lf 1135006072613863476) (lf 12953460905) (lf 12953460905)) (node (lf 1098995421161226388) (lf 8781316788803793485836) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 141304358887615)) (node (node (lf 117108525703317) (lf 1144016569262653498) (lf 117108525703317) (lf 117108525703317)) (node (lf 499771) (lf 1144024264971518024) (lf 499771) (lf 499771)) (node (lf 8657838175) (lf 8781442890692871716878) (lf 8657838175) (lf 8657838175)) (lf 3260685)) (node (node (lf 52229017165839) (lf 1135033559263707238) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115691323553) (lf 129754184212528) (lf 106115691323553) (lf 106115691323553)) (node (lf 15906676941) (lf 8191147090228696973344) (lf 15906676941) (lf 15906676941)) (lf 3162439)) (node (node (lf 11745419399) (lf 12080513076) (lf 11745419399) (lf 11745419399)) (node (lf 14027399305) (lf 7231790284410349322248) (lf 14027399305) (lf 14027399305)) (node (lf 16980549861) (lf 130854501072956) (lf 16980549861) (lf 16980549861)) (lf 3383707)))) (node (node (node (node (lf 286739) (lf 12483387450) (lf 286739) (lf 286739)) (node (lf 163834346553378) (lf 15033303136) (lf 163834346553378) (lf 163834346553378)) (node (lf 15906480269) (lf 8191147077034557440008) (lf 15906480269) (lf 15906480269)) (node (lf 17249018101) (lf 140750642741316) (lf 17249018101) (lf 17249018101))) (node (node (lf 900812293645844612) (lf 1144021518340046878) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 134702859460757) (lf 1117009266290393172) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101239497) (lf 8781496932788888633356) (lf 15101239497) (lf 15101239497)) (lf 70927023611969)) (node (node (lf 14429708439) (lf 1008916277022687304) (lf 14429708439) (lf 14429708439)) (node (lf 12953559221) (lf 1071955126732570632) (lf 12953559221) (lf 12953559221)) (node (lf 1859683) (lf 1062971567380348942) (lf 1859683) (lf 1859683)) (lf 3244315)) (node (node (lf 1297089471455674392) (lf 10201464856) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 811075) (lf 1153030368271532102) (lf 811075) (lf 811075)) (node (lf 139654017663206) (lf 8191291205416773091360) (lf 139654017663206) (lf 139654017663206)) (lf 3178845))) (node (node (node (lf 1335443) (lf 16644137080) (lf 1335443) (lf 1335443)) (node (lf 61026184060943) (lf 1143997876692451352) (lf 61026184060943) (lf 61026184060943)) (node (lf 1513271052884099144) (lf 8781541966586139164680) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 16846250171) (lf 9445804931310846591046) (lf 16846250171) (lf 16846250171))) (node (node (lf 1216014783430770703) (lf 963865987097739310) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 2023615) (lf 138548935098480) (lf 2023615) (lf 2023615)) (node (lf 14967070931) (lf 8781587004781436207116) (lf 14967070931) (lf 14967070931)) (lf 141304358969537)) (node (node (lf 88520954912905) (lf 1135023667417153620) (lf 88520954912905) (lf 88520954912905)) (node (lf 4228341807) (lf 882803942785318926) (lf 4228341807) (lf 4228341807)) (node (lf 134706081079493) (lf 96766955749396) (lf 134706081079493) (lf 134706081079493)) (lf 3326251)) (node (node (lf 1008911880453079192) (lf 1278064) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 56630687899719) (lf 15973376110) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056437) (lf 7674728336952530599984) (lf 2056437) (lf 2056437)) (lf 3359079))) (node (node (node (lf 1155205) (lf 83572212760600) (lf 1155205) (lf 1155205)) (node (lf 35737416622121) (lf 810743600907714606) (lf 35737416622121) (lf 35737416622121)) (node (lf 1744981) (lf 6493893502061884063756) (lf 1744981) (lf 1744981)) (node (lf 1153060609606975676) (lf 17181802624) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 46732801155093) (lf 1135014320561684532) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526453) (lf 9298276008120105762874) (lf 12953526453) (lf 12953526453)) (node (lf 12913288357932668928030) (lf 81373390077966) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3416479)) (node (node (lf 103914654638229) (lf 1117015865977405536) (lf 103914654638229) (lf 103914654638229)) (node (lf 1581121) (lf 936847139521822752) (lf 1581121) (lf 1581121)) (node (lf 1925227) (lf 122055723565076) (lf 1925227) (lf 1925227)) (lf 3309885)) (node (node (lf 1876149) (lf 123156577386536) (lf 1876149) (lf 1876149)) (node (lf 40136939708425) (lf 8190984947447971807240) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121131093) (lf 15839133744) (lf 8121131093) (lf 8121131093)) (lf 3408249))) (node (node (node (lf 13355835527) (lf 123158389817440) (lf 13355835527) (lf 13355835527)) (node (lf 483379) (lf 102265051283514) (lf 483379) (lf 483379)) (node (lf 14967038163) (lf 7305631306099873546252) (lf 14967038163) (lf 14967038163)) (lf 140203773386943)) (node (node (lf 6641530511650192507012) (lf 954870336271843392) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1126004373065261234) (lf 1135030259722092640) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 70925010329633) (lf 7674728318260832927758) (lf 70925010329633) (lf 70925010329633)) (lf 3211535)) (node (node (lf 122606352326807) (lf 136352529055856) (lf 122606352326807) (lf 122606352326807)) (node (lf 141300197728441) (lf 12616958003) (lf 141300197728441) (lf 141300197728441)) (node (lf 62129856929895) (lf 7231970441589584003104) (lf 62129856929895) (lf 62129856929895)) (lf 3162443)) (node (node (lf 26940786663433) (lf 123157785346106) (lf 26940786663433) (lf 26940786663433)) (node (lf 181426532761666) (lf 81372987424776) (lf 181426532761666) (lf 181426532761666)) (node (lf 16443547829) (lf 8191246189211708604484) (lf 16443547829) (lf 16443547829)) (lf 3539327)))) (node (node (node (node (lf 1106053) (lf 13422911560) (lf 1106053) (lf 1106053)) (node (lf 1941681) (lf 15435956326) (lf 1941681) (lf 1941681)) (node (lf 5436465167) (lf 8781496930589865377800) (lf 5436465167) (lf 5436465167)) (node (lf 2056315) (lf 114362497499206) (lf 2056315) (lf 2056315))) (node (node (lf 1155211) (lf 864783496760524840) (lf 1155211) (lf 1155211)) (node (lf 516135) (lf 1144031963566293078) (lf 516135) (lf 516135)) (node (lf 14295834777) (lf 107761535320076) (lf 14295834777) (lf 14295834777)) (lf 70926889525345)) (node (node (lf 18143619768329) (lf 109964249923656) (lf 18143619768329) (lf 18143619768329)) (node (lf 16980123837) (lf 846775145632071692) (lf 16980123837) (lf 16980123837)) (node (lf 106993846205060452603936802) (lf 1071986463216615438) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3178785)) (node (node (lf 123705863954589) (lf 10604478494) (lf 123705863954589) (lf 123705863954589)) (node (lf 1859779) (lf 16577593424) (lf 1859779) (lf 1859779)) (node (lf 1144045712696983726) (lf 122056528871456) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3162463))) (node (node (node (lf 1089541) (lf 17046790270) (lf 1089541) (lf 1089541)) (node (lf 97318524477583) (lf 1008893188419354654) (lf 97318524477583) (lf 97318524477583)) (node (lf 123159329734856) (lf 1062963870396186632) (lf 123159329734856) (lf 123159329734856)) (node (lf 8658067579) (lf 15839395920) (lf 8658067579) (lf 8658067579))) (node (node (lf 95667109314694) (lf 864790093830291508) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076653869361316282518) (lf 1144052854287220860) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 191323345518676) (lf 8781650055176219508748) (lf 191323345518676) (lf 191323345518676)) (lf 141304224555201)) (node (node (lf 10268876937) (lf 1035945571368353878) (lf 10268876937) (lf 10268876937)) (node (lf 8523341871) (lf 1112485874916261908) (lf 8523341871) (lf 8523341871)) (node (lf 1099008066820260036) (lf 8191237155624174780436) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3375413)) (node (node (lf 1368227) (lf 92369580261406) (lf 1368227) (lf 1368227)) (node (lf 98531217821732469624815622) (lf 17180917879) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2023635) (lf 8781532981377116962864) (lf 2023635) (lf 2023635)) (lf 3211631))) (node (node (node (lf 1613957) (lf 1135014318682636312) (lf 1613957) (lf 1613957)) (node (lf 1369129474381430824) (lf 95667981516846) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 12544308434414017740820) (lf 8781289767206029213708) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2089087)) (node (node (lf 10182981059645284720644) (lf 900822189384204346) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12953526441) (lf 9298167925027583557696) (lf 12953526441) (lf 12953526441)) (node (lf 140202699579551) (lf 87970459942926) (lf 140202699579551) (lf 140202699579551)) (lf 3178761)) (node (node (lf 87971467526284) (lf 1144037463741677664) (lf 87971467526284) (lf 87971467526284)) (node (lf 70922862567457) (lf 16577200160) (lf 70922862567457) (lf 70922862567457)) (node (lf 876643) (lf 15838904340) (lf 876643) (lf 876643)) (lf 3440961)) (node (node (lf 3154452519) (lf 139649252048936) (lf 3154452519) (lf 3154452519)) (node (lf 13490512069) (lf 9445363544462503018504) (lf 13490512069) (lf 13490512069)) (node (lf 8389566517) (lf 1153051258791133232) (lf 8389566517) (lf 8389566517)) (lf 3506553))) (node (node (node (lf 1122313) (lf 138551552606332) (lf 1122313) (lf 1122313)) (node (lf 1532083) (lf 1008911880117026880) (lf 1532083) (lf 1532083)) (node (lf 14430036119) (lf 1062937482385162252) (lf 14430036119) (lf 14430036119)) (lf 9445881518900173848766)) (node (node (lf 7822230220957683957892) (lf 1026926277485690944) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1548349) (lf 1144050653250650224) (lf 1548349) (lf 1548349)) (node (lf 70925010214945) (lf 9445615749340171108366) (lf 70925010214945) (lf 70925010214945)) (lf 3326223)) (node (node (lf 122606218043535) (lf 139651063988336) (lf 122606218043535) (lf 122606218043535)) (node (lf 141300197695665) (lf 891820490371940420) (lf 141300197695665) (lf 141300197695665)) (node (lf 62129856897071) (lf 7674728328156437577760) (lf 62129856897071) (lf 62129856897071)) (lf 3178833)) (node (node (lf 10920724719606218145800) (lf 123158187999296) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1679499) (lf 6936696422425988169736) (lf 1679499) (lf 1679499)) (node (lf 1040503) (lf 9445624786226239815748) (lf 1040503) (lf 1040503)) (lf 13087473688)))) (node (node (node (node (lf 1597573) (lf 14362894422) (lf 1597573) (lf 1597573)) (node (lf 1548429) (lf 138555109113976) (lf 1548429) (lf 1548429)) (node (lf 7449862223) (lf 107761266884616) (lf 7449862223) (lf 7449862223)) (node (lf 8523833403) (lf 122059079008326) (lf 8523833403) (lf 8523833403))) (node (node (lf 17985282052) (lf 92368305782824) (lf 17985282052) (lf 17985282052)) (node (lf 1515687) (lf 1135030261869674592) (lf 1515687) (lf 1515687)) (node (lf 16711950489) (lf 7674737324360576057356) (lf 16711950489) (lf 16711950489)) (lf 70926621089857)) (node (node (lf 10330428896601853558792) (lf 1144024269602144328) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 139100905971869) (lf 9395658764) (lf 139100905971869) (lf 139100905971869)) (node (lf 8634112179769926238370) (lf 7305631310497920057364) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3375401)) (node (node (lf 106113677893785) (lf 12483526714) (lf 106113677893785) (lf 106113677893785)) (node (lf 11953868501719538221060) (lf 14899634270) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 70926083956785) (lf 130852622024736) (lf 70926083956785) (lf 70926083956785)) (lf 3342687))) (node (node (node (lf 1409392645) (lf 810731505138958360) (lf 1409392645) (lf 1409392645)) (node (lf 131404458745999) (lf 1134993977985957918) (lf 131404458745999) (lf 131404458745999)) (node (lf 15034097864) (lf 8781650052977196253192) (lf 15034097864) (lf 15034097864)) (node (lf 141304224768237) (lf 1153051260938616912) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1543675923) (lf 963869285632622644) (lf 1543675923) (lf 1543675923)) (node (lf 3825639449) (lf 9371954891426951331886) (lf 3825639449) (lf 3825639449)) (node (lf 191323345518676) (lf 1071986463082397708) (lf 191323345518676) (lf 191323345518676)) (lf 9482770506747171569856)) (node (node (lf 12416458905) (lf 1135024763170685014) (lf 12416458905) (lf 12416458905)) (node (lf 12953575583) (lf 9932529684) (lf 12953575583) (lf 12953575583)) (node (lf 131407143526599) (lf 108861583835156) (lf 131407143526599) (lf 131407143526599)) (lf 3506485)) (node (node (lf 1482915) (lf 117658348077086) (lf 1482915) (lf 1482915)) (node (lf 127008023044231) (lf 140754066178176) (lf 127008023044231) (lf 127008023044231)) (node (lf 2056371) (lf 8781541988576371720240) (lf 2056371) (lf 2056371)) (lf 3441009))) (node (node (node (lf 4764852231) (lf 95667981738030) (lf 4764852231) (lf 4764852231)) (node (lf 1369155863667154984) (lf 837768497206870068) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 16443416773) (lf 7674512144379207122956) (lf 16443416773) (lf 16443416773)) (lf 115457138711701987074490430)) (node (node (lf 117108525670547) (lf 102263910432826) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711622825) (lf 1144019866925006912) (lf 16711622825) (lf 16711622825)) (node (lf 1144037465621446814) (lf 7305703364793423233038) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3326217)) (node (node (lf 846764701413179532) (lf 1135032463510175844) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 96718788228421268288241712) (lf 891809491229130800) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16846266603) (lf 1153051256912085012) (lf 16846266603) (lf 16846266603)) (lf 3195205)) (node (node (lf 11745435815) (lf 102266661453876) (lf 11745435815) (lf 11745435815)) (node (lf 13490512009) (lf 78074452492296) (lf 13490512009) (lf 13490512009)) (node (lf 16980582645) (lf 108864268189756) (lf 16980582645) (lf 16980582645)) (lf 3375485))) (node (node (node (lf 9740205152082650513412) (lf 954849991749959710) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11363464596172608782356) (lf 1144019868938387520) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 16711868629) (lf 7305703363693911605260) (lf 16711868629) (lf 16711868629)) (lf 70927023841393)) (node (node (lf 5838675991) (lf 1116998270033264704) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311925) (lf 806222407751811080) (lf 68723839311925) (lf 68723839311925)) (node (lf 141302345490641) (lf 1062958373240619022) (lf 141302345490641) (lf 141302345490641)) (lf 3326229)) (node (node (lf 999903581619609750) (lf 1144052853146370172) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 9445602264933595545776) (lf 1071964475467087940) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 69826438324271) (lf 8781532972581023940640) (lf 69826438324271) (lf 69826438324271)) (lf 3293521)) (node (node (lf 12416589993) (lf 139650862661696) (lf 12416589993) (lf 12416589993)) (node (lf 1794187) (lf 8191075019440519381000) (lf 1794187) (lf 1794187)) (node (lf 2089207) (lf 8781587035567761784900) (lf 2089207) (lf 2089207)) (lf 13087522846))))) (node (node (node (node (node (lf 155655) (lf 13087653934) (lf 155655) (lf 155655)) (node (lf 163831125229602) (lf 14227996756) (lf 163831125229602) (lf 163831125229602)) (node (lf 14027432077) (lf 7231916385199915925512) (lf 14027432077) (lf 14027432077)) (node (lf 13872528070710259515448) (lf 9445732872617296904260) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 110512261243017) (lf 1116979578335592478) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416622741) (lf 1008922875233304660) (lf 12416622741) (lf 12416622741)) (node (lf 16711868617) (lf 8781442889593360089100) (lf 16711868617) (lf 16711868617)) (lf 70927023808577)) (node (node (lf 10671546515) (lf 1144021520621748288) (lf 10671546515) (lf 10671546515)) (node (lf 12685107357) (lf 12013600776) (lf 12685107357) (lf 12685107357)) (node (lf 17248821409) (lf 8781587005880947834894) (lf 17248821409) (lf 17248821409)) (lf 3522841)) (node (node (lf 53328528793625) (lf 102264782405656) (lf 53328528793625) (lf 53328528793625)) (node (lf 1597507) (lf 16577511494) (lf 1597507) (lf 1597507)) (node (lf 131407411994799) (lf 1062958374448578592) (lf 131407411994799) (lf 131407411994799)) (lf 3473751))) (node (node (node (lf 1204363) (lf 15436636262) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 85772108431384) (lf 1433647) (lf 1433647)) (node (lf 62128917192777) (lf 8191246156226359771144) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114816747) (lf 140750776959046) (lf 17114816747) (lf 17114816747))) (node (node (lf 1215997190170861574) (lf 864786795295408174) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1466519) (lf 1144039660147687524) (lf 1466519) (lf 1466519)) (node (lf 1117010369560772760) (lf 8191291194421656813580) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 141304359002337)) (node (node (lf 88520954929289) (lf 116561319690324) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362592303) (lf 1071955127001006092) (lf 4362592303) (lf 4362592303)) (node (lf 130307497681093) (lf 7305703368091958116372) (lf 130307497681093) (lf 130307497681093)) (lf 3195179)) (node (node (lf 1008894837821505688) (lf 15033663584) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 8412670170696942895236) (lf 1933491) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 811091) (lf 103365904662576) (lf 811091) (lf 811091)) (lf 3424613))) (node (node (node (lf 1122437) (lf 963853892469833752) (lf 1122437) (lf 1122437)) (node (lf 8781505959783715618958) (lf 954855490448949288) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134419) (lf 1071986462813962248) (lf 14430134419) (lf 14430134419)) (node (lf 141304224653501) (lf 1153051261878141022) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14161191059) (lf 107214464221236) (lf 14161191059) (lf 14161191059)) (node (lf 3825541145) (lf 900822187572265018) (lf 3825541145) (lf 3825541145)) (node (lf 69825364418591) (lf 7231790287708884205582) (lf 69825364418591) (lf 69825364418591)) (lf 3227907)) (node (node (lf 18925174802) (lf 123154631360608) (lf 18925174802) (lf 18925174802)) (node (lf 12819226783) (lf 1153057304226037780) (lf 12819226783) (lf 12819226783)) (node (lf 1108012517094375590) (lf 114359142055956) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3178813)) (node (node (lf 15369412777) (lf 102265856147496) (lf 15369412777) (lf 15369412777)) (node (lf 1035945575395639430) (lf 7231754255613330292744) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2007157) (lf 122057602613296) (lf 2007157) (lf 2007157)) (lf 3506547))) (node (node (node (lf 13355786375) (lf 116558702665812) (lf 13355786375) (lf 13355786375)) (node (lf 105564995961000) (lf 864793393506025530) (lf 105564995961000) (lf 105564995961000)) (node (lf 1761367) (lf 9445399575458545303564) (lf 1761367) (lf 1761367)) (lf 141304358756543)) (node (node (lf 99516071190661) (lf 1144021520219095098) (lf 99516071190661) (lf 99516071190661)) (node (lf 516155) (lf 1144030862041284692) (lf 516155) (lf 516155)) (node (lf 6510338081) (lf 7231970431693979353102) (lf 6510338081) (lf 6510338081)) (lf 3293453)) (node (node (lf 6375596047) (lf 1135033563021803622) (lf 6375596047) (lf 6375596047)) (node (lf 141300197744817) (lf 135805525164080) (lf 141300197744817) (lf 141300197744817)) (node (lf 16980484301) (lf 96767761055776) (lf 16980484301) (lf 16980484301)) (lf 3211591)) (node (node (lf 15503581351) (lf 138550545711156) (lf 15503581351) (lf 15503581351)) (node (lf 936859236700815496) (lf 7305577260705321746440) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16980549845) (lf 140750105870396) (lf 16980549845) (lf 16980549845)) (lf 3408255)))) (node (node (node (node (lf 548883) (lf 13087752250) (lf 548883) (lf 548883)) (node (lf 1342130966965370914) (lf 136354475212896) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 5436465223) (lf 96766150443016) (lf 5436465223) (lf 5436465223)) (node (lf 16712114361) (lf 1071986466840494148) (lf 16712114361) (lf 16712114361))) (node (node (lf 7379454317793297612932) (lf 878297596123529256) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16443154581) (lf 1144030864054665300) (lf 16443154581) (lf 16443154581)) (node (lf 16711950549) (lf 7305793435686459179020) (lf 16711950549) (lf 16711950549)) (lf 70926889590897)) (node (node (lf 14429642887) (lf 1008916280780783688) (lf 14429642887) (lf 14429642887)) (node (lf 106115557138589) (lf 1153019920025387016) (lf 106115557138589) (lf 106115557138589)) (node (lf 6913040483) (lf 15838855182) (lf 6913040483) (lf 6913040483)) (lf 3277083)) (node (node (lf 1297089473536073758) (lf 136349643374616) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 1614019) (lf 1153030364848906310) (lf 1614019) (lf 1614019)) (node (lf 131407344877742) (lf 114359947362336) (lf 131407344877742) (lf 131407344877742)) (lf 3195229))) (node (node (node (lf 1597587) (lf 16644595832) (lf 1597587) (lf 1597587)) (node (lf 3154436111) (lf 837756402578964510) (lf 3154436111) (lf 3154436111)) (node (lf 1513271053890756686) (lf 9445624753240890982408) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16846119099) (lf 122059750096976) (lf 16846119099) (lf 16846119099))) (node (node (lf 9961593105864873598982) (lf 95666840666158) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1368215) (lf 139648446742640) (lf 1368215) (lf 1368215)) (node (lf 16846151899) (lf 9445669791436188024844) (lf 16846151899) (lf 16846151899)) (lf 141304358772929)) (node (node (lf 101715631349909) (lf 1144030862913814612) (lf 101715631349909) (lf 101715631349909)) (node (lf 4228341791) (lf 12013649934) (lf 4228341791) (lf 4228341791)) (node (lf 16443613413) (lf 1062946279015186452) (lf 16443613413) (lf 16443613413)) (lf 3178801)) (node (node (lf 1008911880453062808) (lf 16644276344) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 98531217821735768226848834) (lf 16577839214) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 2007267) (lf 8191237171017337569328) (lf 2007267) (lf 2007267)) (lf 3408231))) (node (node (node (lf 13221601413) (lf 107212585173016) (lf 13221601413) (lf 13221601413)) (node (lf 62125695688745) (lf 864786796436258862) (lf 62125695688745) (lf 62125695688745)) (node (lf 5704933445) (lf 7674485122781442850828) (lf 5704933445) (lf 5704933445)) (node (lf 1153060609606910140) (lf 140753461313646) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10182836929063844724740) (lf 1144013270727770164) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416622761) (lf 900825486107148352) (lf 12416622761) (lf 12416622761)) (node (lf 140202833862875) (lf 1062930885449515022) (lf 140202833862875) (lf 140202833862875)) (lf 3514795)) (node (node (lf 103914654638221) (lf 1135030260728823904) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738356162593) (lf 10737836064) (lf 35738356162593) (lf 35738356162593)) (node (lf 7449960547) (lf 1062971567783002132) (lf 7449960547) (lf 7449960547)) (lf 3350935)) (node (node (lf 1876101) (lf 11275206696) (lf 1876101) (lf 1876101)) (node (lf 44535120453641) (lf 76974940848136) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121131061) (lf 130853695766576) (lf 8121131061) (lf 8121131061)) (lf 3424633))) (node (node (node (lf 13355901063) (lf 126454307315814) (lf 13355901063) (lf 13355901063)) (node (lf 417827) (lf 1116994972639232058) (lf 417827) (lf 417827)) (node (lf 14430134471) (lf 7674566187574735667212) (lf 14430134471) (lf 14430134471)) (lf 9445881521099734106334)) (node (node (lf 7822122132367603810436) (lf 963875882702389312) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1126004373065261234) (lf 1144037459111051360) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8657838161) (lf 107761669537806) (lf 8657838161) (lf 8657838161)) (lf 3244303)) (node (node (lf 105014166282383) (lf 138547794247792) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557105825) (lf 12617932860) (lf 106115557105825) (lf 106115557105825)) (node (lf 69826572574827) (lf 103364830920736) (lf 69826572574827) (lf 69826572574827)) (lf 3195211)) (node (node (lf 31339370061833) (lf 12483166266) (lf 31339370061833) (lf 31339370061833)) (node (lf 1679555) (lf 1062930885046861832) (lf 1679555) (lf 1679555)) (node (lf 16443416757) (lf 108864805060676) (lf 16443416757) (lf 16443416757)) (lf 3277185)))) (node (node (node (node (lf 1138821) (lf 13423370312) (lf 1138821) (lf 1138821)) (node (lf 12685025421) (lf 16643981424) (lf 12685025421) (lf 12685025421)) (node (lf 6375989319) (lf 7305793433487435923464) (lf 6375989319) (lf 6375989319)) (node (lf 8523849851) (lf 1062963874556936262) (lf 8523849851) (lf 8523849851))) (node (node (lf 1171595) (lf 878307491728326696) (lf 1171595) (lf 1171595)) (node (lf 93696104730989123072213014) (lf 1026943870812586080) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711852185) (lf 1062957273594757132) (lf 16711852185) (lf 16711852185)) (lf 70926889525313)) (node (node (lf 18143619751945) (lf 1117002668079775816) (lf 18143619751945) (lf 18143619751945)) (node (lf 139101174472861) (lf 891811141905858572) (lf 139101174472861) (lf 139101174472861)) (node (lf 15504023779) (lf 1153051256509431822) (lf 15504023779) (lf 15504023779)) (lf 3211553)) (node (node (lf 106113677910169) (lf 11275567144) (lf 106113677910169) (lf 106113677910169)) (node (lf 1613893) (lf 129756332187728) (lf 1613893) (lf 1613893)) (node (lf 70926084202577) (lf 1062971568588308512) (lf 70926084202577) (lf 70926084202577)) (lf 3211615))) (node (node (node (lf 872488965) (lf 17047249022) (lf 872488965) (lf 872488965)) (node (lf 105015240155279) (lf 1026907586928869406) (lf 105015240155279) (lf 105015240155279)) (node (lf 123159329734856) (lf 9445669789237164769288) (lf 123159329734856) (lf 123159329734856)) (node (lf 8658067573) (lf 130855843250256) (lf 8658067573) (lf 8658067573))) (node (node (lf 95668115988618) (lf 878307492533633076) (lf 95668115988618) (lf 95668115988618)) (node (lf 1515577) (lf 8264952088618760306734) (lf 1515577) (lf 1515577)) (node (lf 23354671188) (lf 15838838796) (lf 23354671188) (lf 23354671188)) (lf 141303956119745)) (node (node (lf 12416393365) (lf 117657073221718) (lf 12416393365) (lf 12416393365)) (node (lf 8523341855) (lf 891794094777851924) (lf 8523341855) (lf 8523341855)) (node (lf 1892455) (lf 107762072190996) (lf 1892455) (lf 1892455)) (lf 3391797)) (node (node (lf 1859747) (lf 95668115193886) (lf 1859747) (lf 1859747)) (node (lf 98531217821735768159698950) (lf 17181892736) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023603) (lf 7674737344151785357360) (lf 2023603) (lf 2023603)) (lf 3260783))) (node (node (node (lf 1105927) (lf 1144021517937393688) (lf 1105927) (lf 1105927)) (node (lf 1369155862660497448) (lf 1116988375569465390) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 14295916741) (lf 5903624713299868942348) (lf 14295916741) (lf 14295916741)) (lf 70927023726687)) (node (node (lf 86321931657363) (lf 954865384912748602) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953526425) (lf 9371954901322555981888) (lf 12953526425) (lf 12953526425)) (node (lf 1144037465621479638) (lf 1062937482519379982) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3211529)) (node (node (lf 103364831715476) (lf 125353654616164) (lf 103364831715476) (lf 103364831715476)) (node (lf 35737953509409) (lf 135805525032992) (lf 35737953509409) (lf 35737953509409)) (node (lf 1007723) (lf 130851816718356) (lf 1007723) (lf 1007723)) (lf 3522881)) (node (node (lf 6912548903) (lf 105564793733166) (lf 6912548903) (lf 6912548903)) (node (lf 110514274869385) (lf 5460875831733246869512) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852564565) (lf 7305793462074738245692) (lf 7852564565) (lf 7852564565)) (lf 3539321))) (node (node (node (lf 40134926082057) (lf 810734803673841694) (lf 40134926082057) (lf 40134926082057)) (node (lf 1466531) (lf 105563586166848) (lf 1466531) (lf 1466531)) (node (lf 9076798001593970114710) (lf 8781370831999322030092) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9408965512754617893054)) (node (node (lf 7822230220957885309060) (lf 1035933476740448320) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35738222026805) (lf 1144052852273938544) (lf 35738222026805) (lf 35738222026805)) (node (lf 15101321425) (lf 7674737325460087685134) (lf 15101321425) (lf 15101321425)) (lf 3178773)) (node (node (lf 122608365592719) (lf 1135043458626453624) (lf 122608365592719) (lf 122608365592719)) (node (lf 141300197695649) (lf 1112503470323793988) (lf 141300197695649) (lf 141300197695649)) (node (lf 69826572574767) (lf 8191237162221244547104) (lf 69826572574767) (lf 69826572574767)) (lf 3211601)) (node (node (lf 11879653543) (lf 12885819456) (lf 11879653543) (lf 11879653543)) (node (lf 1794243) (lf 7231844327605877866504) (lf 1794243) (lf 1794243)) (node (lf 974951) (lf 8191291225207982391364) (lf 974951) (lf 974951)) (lf 1278091)))) (node (node (node (node (lf 1138823) (lf 15033524320) (lf 1138823) (lf 1138823)) (node (lf 1941693) (lf 139654620758136) (lf 1941693) (lf 1941693)) (node (lf 6375989263) (lf 1062957273326321672) (lf 6375989263) (lf 6375989263)) (node (lf 17114833147) (lf 1062971571138445382) (lf 17114833147) (lf 17114833147))) (node (node (lf 2195469) (lf 107213658914856) (lf 2195469) (lf 2195469)) (node (lf 1515671) (lf 1144037461124431968) (lf 1515671) (lf 1515671)) (node (lf 16711753881) (lf 108861046964236) (lf 16711753881) (lf 16711753881)) (lf 70926620958785)) (node (node (lf 10330428900450345598984) (lf 963886877818667092) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16980091037) (lf 12013633548) (lf 16980091037) (lf 16980091037)) (node (lf 1876069) (lf 7674566191972782178324) (lf 1876069) (lf 1876069)) (lf 3408169)) (node (node (lf 123705863938201) (lf 12886179904) (lf 123705863938201) (lf 123705863938201)) (node (lf 11953940559313576148996) (lf 129757271711838) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1657395039200722992) (lf 140748226822176) (lf 1657395039200722992) (lf 1657395039200722992)) (lf 3514795))) (node (node (node (lf 4630618117) (lf 837753102903230488) (lf 4630618117) (lf 4630618117)) (node (lf 855780697969049742) (lf 1144001177240715294) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5839167571) (lf 9445732839631948070920) (lf 5839167571) (lf 5839167571)) (node (lf 141304224768189) (lf 15839510622) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 172051) (lf 1008905281906409524) (lf 172051) (lf 172051)) (node (lf 8120639541) (lf 8486529190285791756334) (lf 8120639541) (lf 8120639541)) (node (lf 1826911) (lf 1153051256375214092) (lf 1826911) (lf 1826911)) (lf 1157564759124213952)) (node (node (lf 12416393353) (lf 1135024766928781398) (lf 12416393353) (lf 12416393353)) (node (lf 17114341567) (lf 12013699092) (lf 17114341567) (lf 17114341567)) (node (lf 131407143526567) (lf 1062958373643272212) (lf 131407143526567) (lf 131407143526567)) (lf 3522869)) (node (node (lf 1876131) (lf 123155906297886) (lf 1876131) (lf 1876131)) (node (lf 1035945575462789314) (lf 5460866824533992112136) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1859795) (lf 8191291214212866113584) (lf 1859795) (lf 1859795)) (lf 3482023))) (node (node (node (lf 4765048839) (lf 98966516621364) (lf 4765048839) (lf 4765048839)) (node (lf 11879702697) (lf 864790094971142196) (lf 11879702697) (lf 11879702697)) (node (lf 14295802005) (lf 8191020978444014092300) (lf 14295802005) (lf 14295802005)) (lf 141304358985967)) (node (node (lf 117110136283283) (lf 107214866874426) (lf 117110136283283) (lf 117110136283283)) (node (lf 16711622809) (lf 9298276011418640646208) (lf 16711622809) (lf 16711622809)) (node (lf 1144036915530088606) (lf 8191147080333092323342) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3178765)) (node (node (lf 1302559) (lf 1144039662764933220) (lf 1302559) (lf 1302559)) (node (lf 96718788228421268288241696) (lf 12013928496) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040943843) (lf 7231916398394055458848) (lf 16040943843) (lf 16040943843)) (lf 3227973)) (node (node (lf 15503532199) (lf 105565196386356) (lf 15503532199) (lf 15503532199)) (node (lf 14027399365) (lf 1062927586511929352) (lf 14027399365) (lf 14027399365)) (node (lf 16712114405) (lf 114361826410556) (lf 16712114405) (lf 16712114405)) (lf 3416479))) (node (node (node (lf 9740205152083657170950) (lf 963857191004717086) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11363716799950966136882) (lf 954873082634993736) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14430150809) (lf 7674638245168773726220) (lf 14430150809) (lf 14430150809)) (lf 70927023841377)) (node (node (lf 5838725143) (lf 1116999922857476160) (lf 5838725143) (lf 5838725143)) (node (lf 1423172670715281460) (lf 806225706286743560) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 123710025113761) (lf 8781541969884674048014) (lf 123710025113761) (lf 123710025113761)) (lf 3375385)) (node (node (lf 999903581619609742) (lf 1144052856904466556) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 9445602264933595545760) (lf 936857586157355078) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 69826438291503) (lf 9445615759235775758368) (lf 69826438291503) (lf 69826438291503)) (lf 3342673)) (node (node (lf 11879653513) (lf 13422690376) (lf 11879653513) (lf 11879653513)) (node (lf 1925259) (lf 87970057289736) (lf 1925259) (lf 1925259)) (node (lf 2023655) (lf 9445669822222513602628) (lf 2023655) (lf 2023655)) (lf 11275427880))))))
set_option maxRecDepth 524288 in
private def p30455 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22f61928296915b03f413585f90bb6033408e86ff0e021b4c36687830e6e39a414082f505ee139457988da90fb17e447588f11082033407e811d0dfe1b4c3c184e51cd121de40a84990c1e0b6414e827b0bf600a400b81d1119e145c1ea85350ac63b0c4b78ebf11f1205616f82d9053a09ec12484670bf61ffc0158029003e005c04783c1102a123c43b887d00ee22ac45e88ad11ed22f603b801f00560f0414e88bc919f145c2a348bd87ea00ac00b8435117a1a844a28c291866151c1e58517074a307245ec27b0052005c4b088ad927a151a455c3ad185121f6474890d0d42244a43bc911108120561248467003e005c16f808f05b21ffc13d85fb004e03cc25188150fe51d4e3a988538fbe1cda40ac02b08ce007c1e0829d05360aec13585f901fa205448488eb00ee211c424811f0dfe1b4c3a0829706560c94194892f11ae21f4269884b8c5619ca424c29f0536025c0c1818502f221f2423c1d703aa248c45585490b162494345892e902b033476b88148e0b1b4c3a08296849317ec3ff8027003e005c425861305be0b4c124848f09061264079891f117a211c485808f11c909262fd884b0c260b6412484870e0909262fd884b0c26092416f82d90ffe007c00b808f109211f438247218fa21c82424c5fb0c260b4c16f8027002e03cc42988bf12422124472890c90a717ec30982df09460b4c16c829f0536025c42988ad116a20f434680fb119e3aec43b48ad802e009c2fd861305a60b7c07982d9115a23ac42088e911cb033476b48ad802e009c2fd861305a60b7c079829f0536025c346893501f622b443e8ebb125d23563f287ac915b03ec06688ad1dae246a456c61f0ce6135476b887a90a7025c42980fb110612cc48088890d1a060426a897c910724ac34c88ea909700a42f180170e7b177c0e8424985b2092423e848f0e0b23bc49986a1126d092638282d90492247c475848312421a84492470585a60b6445a88bd090622fc15bc6a111890926013801705a60b7c0798249126a03345a0424985b20a7414d87ff012e1cf415b88ef11063b540ea88ad0492162c49b868b12810ade3ff8935019a009c00b82d305be03cc16c801f090e023c76c8017003e0b7c243808f09061ffc39e8935019a176c01382d301e60adc14f829d053617ec04b802b0e0a16e42a38ea70302212c3508699107e187c4b7484b921a2f5c440483f8d321a34367862512f91cf641f8027002e0b4c16f80f3053e0a6c04b88d50302212a382c29b05320bcc2418935019a176c15b8edb0d9e254c34589468d9f09ac346818b11ca046c17b870505021b3c39e4edb85360a6400b82d30c1e17ec014867308da171449ec51703a124d616f82d91082211c241891190921a84426483f804e005c16982df01e60b6414d829903ae3b6c76a883f11070a6c14c88d905e618ac31289410d0224f2425c01f002e212c49a8883019a121c047891117af01dc5eb48d5804e005c16982df01e6007c46a884b126a0334243808f1dae244246ac027002e0b4c16f80f305b20a6c14c81d71db63b5476e883f8906235441f88530c4a0bca46ac0cd11a93b7614f829b05320ff404b88d905e618ac26b84df09f605e246ac2df05360a6400f8017090e120c0478ed7121a235434682f30c56246a76dc2df05b2007c00b88ef1082121c066808f1db323a476bc07717d93b562ed826b056e0c9417b82970e821b4c39a827e9da7046c14b8e810dfd3b462ee86129d9f0c5c0ac4ecd8c3e1712765c3fd012e00ac014801f002e136474e819702f13b2604a8027002e0c3c079815497af025c5eb816717d53b1e24e882c9d8b04ec0474ec39d861a8434a89009d8723c434b894e9d83187c32582190c99252e47e86a112953afe34c89469d7b1b3c3824ebb89aa0602732c2751cc93ae613a85fd0c561712429c84910a61a644204eb7826a023a732c62b1cc93ad63d687e50dfd3ace3d687e50e393ac63f28782848b187c338424384860aa412246fb8ec2194e3dc86fa8c9f194c2d6864e95e709d417543858bfe078c28d854487030e1414d838095b32b64579868115e93abe357833f0ce53ab616d82049d57052c754c0950096028a1bac37506ce0ad2753c47107811d7e3e4875e9d4b0b541028ea385520df2730c04f1cc10f0e1c883c29d430b5416d81ac9d3f077c2a44e9d8206040426c83fd00653a6e04b80b49d33079c28b85449d2f095c398c6e10fb61cc274ac097016602d4046808b021a0d1c16d8e668e4b1f6439246c9813a1b8c364875f073d3a4e372872b8f721e42365c6cb0e553a462ac84009d1f04b40764e8d895a1712393c7db0e4d3a2e11680aa9d13154c11582089d0f0b5c1c14e8588d21e162d487851d071f7c3e147658fb21d92740c7e50e8139fe0ff808c9cfb045c0c64e7b8e4a1f6436f4e7980ba02aa73bc405087103861a5861f01c139d61f482089ce71b7c738c7d90dd539be09382b49cdb1f643844e6b8e161f6c3764e69887e11a2070c5fd09a61a9c33940d781ae03840194e678bfe077c15a4e65868a0bca177c3450c560bba0e4c1bb039200ca731c5f9087e175c1cc846b0a4a1e0c3f287a29cc3102c1d24e5f865206241b04e5d8bfa162c72dc1e70a9539660ef85449caf143c2904e5585720bdc1ae4e538a1e14ea728c1b9038600ca302c5f30c09) (ReplayFast.packedGroup 6 0x16bc2e385e70bd2179447588b5075223d415f86090f961b4c3c184910ce6218c154854707561b344778481090a23a442080f3073221460668d368d9b03fc21f846a892312fc268849111dd0d6e41f885a85e7067c08f869d0d9a17f430f8e6510ce238419288ad091a126c240892910a224ec16180fd0bf210fc179867310c60aa41a58349110e22cc0c288af04a216bc2f4854711920eac17b835b08d50bce04a84fb05e622aa457c61f117522b62fe88670c3e22b427d86730696221c45788bb8c9a087c32548af922e0fd404b802b002e179c2f289290746256c1cc8cef02ce3802456c871012a229a431c61f0bfa0ffc43148ab82aa21c2453c31f02b11b36345869d023e21ac4bc419f823e067c43586cc913b0774131823e833f067c08f48958b3a166471d4891803e005c442c13b0115067e16a8829033e220e2fd8ed0833f067c416484984d6173c424487f88e2136243bc13b035121262f982bf109121be09880ec90d717ec433c2dd1da1218e339832f10bf0d242c746cd8d9a251c456896a8d9b252c366869b11e11b3634e869f128d184e154829b04090a062fd82dd0c2509262fd8612833f1a6c40f411f823e067c45e86cc833f047c36686850d360a04460819f04920b5c44e8973067e0dfc17a831111551cfe2f985cd1cd2182443087828e6f07c414b8e810e390a0614086cd833e207a140c11f050222f2248c0ff1cd10a06124819d0fed067e124811f012a1fdc0cf8155033e124406580e3050217342e788ba8503217c404826b0be6025430487cd0d9a1cdc14082f502b11b46368873e90bf0b2415f889090b709ac140432f8bfa187c337424984920cbc41a484d8faa0472197c11f065e19ec418432f917e0cbc41ec7f70f5b06843d6483984e60c4416685e905211eb604a8ece8e8317fc467432f9022092408f832d8d0e20d2179c095004e005c07780f3063a0562124c11f117e230404a874109f61eb4124889505e6056442d42f3862e216a124c11f117e23043a084fb09a612fc26887ad04920cb41798882865b02540aa886285e70bcc45a831d10c50bce17a88768493187c17988c304910bce04a82f302b220e2179c2f5062221dc41e424985e6179c124864d05ea21dc40442f38c3e17f419f86710ad60bcc1648027002e213418b831101de217c196826b0b9e162c197886e909b187c2f9809502b219342e386090f961b4c3c188671cd221aa196c09502aa0c4419647ad8d3a20a23a0c61f0bfa3abc3398323068a0d2c1a4874110fe1eb4420869d109921fe44a869d11391eb607d82cb0f5a17942b1864a8f5b17cc43f869d11a6229c3d688f490ff17cc46e88af12ae1eb613681d50b9623123a0c8790d3a2212197c5f303ae18243e586d30e821e0c3d682970a76169c23488d9065e21fa430c7e50f9507d616485f303e91c8e3df872290bb025c269817a85e709d431582f2865b217c16585f304d6173c42e886110b2075419680fb118b0a5c3a086d30f961822460c8c1023d230e07e80fb10fd2306418868f105122fe40f811f0d361a144b9811f0d2220c445f8029002e187c18a864f0c9a158c2f481d08eab1d543e7c7d10f9d22fe08f88bd8d3622b634f88f8915721dc45f869b1189220e01380170c3e19342f385e901e51f5675e87d4856f09d415b41f583ea18243e9c7230f7e1f4a43ec273059a0a4243bc2c90be609ac2e788498c1209fc41fc8530f9905fe19e817882f705ec155817e902b06343e0c6e10f671f6c38b473d8bd219321adc78b06b61b3e3688756856f0ce417542498bde0c44326411f905a17ec08f860f049217842478613056e22fa124c11f04921ffc367873c8f0f187c325473d8c1e22fc2fd873d0c260ade16c82b711691cf62ee88cb0d2a2312380c7870f7e1eca367c60f1176119c1fa802b003e005c24e8499011e0f041d1883d117201dc45588c30dfe1b3c46046ff8bf6177c467829d0c251b3e1cc8c1c8c1f17ec2f182d30c25047e2fd8029002e09ec08f873d0c2514363ef8700823f1ffc15d827b049217e423385fb07fa025c013801705360a7c16c860f05be205424c849301e6047c28688eb11e2210406680fd0d9e24143e0861f0ce612fc26c8e6902f21e0c0c186d30dfe046a3e0c8eb11e212cc48046cf88ce0ff432a84c109ae3532286c4670056009c1fe844b002e09ec079829f05360a642fc891101fa1b3c490843f0bb6033428685b90f82236c3128eb9129e1a044a947c18bb60aec13585f9012e0bdc1408ccd0e6a1b4c3c18e69097e059c0c088808a1b0aec13582f30b8a236c28682f705021cd417486d30f8216a2367c0fd053a0a6c14c82bb0bf2119c0c586a10d1a20fc42482f3124a062c07e85f90bb6033408d86cf0dfe19cc36984bf0f0639a2424c0fd0bf216e443b8547087e03341d5811b08d6211e75886fe907f1a34015802707fa112c15d88470b7221dc2ed80cd10923ae441f48779106187c49748498d32062c15d826b0bb6033408d86cf0dfe187c369896511c61d040eb88bc908f00ac00f83c7004e0ff422583ff0052171428e869900ea20c41fa864b0a4e10ec1f3411f8492119c01588150926126416f82d90ffe0aec2fd801f10ee0f1c43e8911053a0a6c14c82bb04d617e407e88ad1242211c42488830d1a047c49786ff0c3e1b4c179874111ae)) (q (ReplayFast.packedGroup 6 0x10b2049cde109d2377a048c091002a024a3a1c05b11c90a5e14b85a91d061d0a05ac09700d608ec05a4ef98bca194249ec93d082e10647194ef78e2a063a77ac6cb0e211d1614b87590e8924de35f89370d811c2e3ed870a8f670b541bd47918fd21f3c302478f8f661e3a36dc6db0f213bce1c7840307453bc636b86e18fb61b82777c4f708693bb61c7805507493bae1ac8de685df09d41774ee98f221ee43b04ee78c5219ca772cd5508a63822771c34904813b8639882589dab03cc0ad4ebb9d763b547114edf80c23b7602280889db7199411e85909db30b5c76bc96f02813b5620b8e3e9da3184409b84a49d97101c490c09512413aee4bc84f71d753b2631c89fa9d7725e47618eba9d8f0b944f44ec3880e10ea75fc9fd13ea1a144fc4ebd8c7213cc25c4ebb8496089274ec4f315a91c2638480d10fb21bda740c14b0262069a3d8c7d10f6139960d581a705ae0df2710c147001a08325ebc4410b8925f6100813301111f0e3e185a892f3388c2078e3492e7089c0af80b68db71ee436d4081896e242c3bb407f8102000403f496f85560dea4b5c6e50e3206424b2c6bf0d720b641bd46f98f921be24b0c0bf028d256e38487d90eb5255e0ee824085db09d417649538e121f6438a494f85be0ad2482c6631209252e030804301191c6e3a7871a8abf15842af85c4928f05c446e40b7812e02da480c351031d1ca648082e50e521c3c0a24945871e01241f183a49283074414382b4927b1e0470c841d1c251e0620984111c411436286878091bb140446e493b8cc6164249bc5dd0ca124d631282ec92670e542e247498fb61d22497c2d706f524ae27284b892030fa44804929919606b2492c5090875248e096808a92430134051491f80c23a6a48dc44d01e5245e27e843a8e971ee43a546e98e9e1ba2489c15f11c52446089807a8e331ee438c490b8fb61e3a484c2e50601241627c84da92030b9410548f9812a23e247ec09711f3018405948f7806e027247ac6010bfa137a478c3f111df18042fe84d691d7080404748e987aa3a9a472c03700f922ce44580bf11651c3e3dc870e91c70b940a248e182e2136a46ec66309b51916024808e8c7f18fc32285c491b7019c1eb83c291b3184425448d783ce0902465c36906ee0ad2464c3ef07ea22d613c827700651cce3cd8732915b1e4c25b489d807e22b2445c03d013522260b5816f056922060eb8e5290f313c4218486380aa0e9a430c3fb09b1212e2fe8345109519ce2fe867290bb01241f183a690b70b7410248418c2e17d433e85770cb120d613980e305a20a42175c27505d51bae03d86eb0fb21b52416c131035d206604b87f3853e0a6c0c047738ee60fb23f2c75d0eed1f7601f87ad813a10ac3a9c6e90e9e1dfa175c34305d51b6619f837c8d7b0274371807d05e71f2436c419f847e079c2c640298d7a20c43fb802903060c5c1c0819f0052060c35487dd0fc9067e35e8831033e00a40c186b5116a1fea0cfc7f7119200a435e819f03061f7441883170d520e020cfc0290d7a1eb44184029833e060c01482f307fe16443a947e390c21f8a3a9c183033e0bcc40180970fe50bce04b889c833f00a435e82f31ba21d4c40c819f120120666e886bd07fa206446484df090a210240cc19f11111d4e1798dd100520ff426d88c9110221e4346888a85e700a41fe82f309b61f92179c811108219e435e8183012a1fec3fb8831065205540ac830b0d62032c07280e305ea2034416881910120b142e68e550ea6216a014c6bd005220a441886a705e637423f9cce10466373a014c02910211f761fe809709b6135c239817e8d7b1f740c1881f0d7a1fdc41a87f3030e1fec46b833d06260dea41ac7e50d7a1f7440f883508fe12cc40c483587fa3b2c19f84d68fcb060c04b817b11951af63ee80970306207c31983fd10221a6401488630316374435e817b0fe6122c26b47dd90ba20443f288c90fba23640c183fd106a0e0c19f84df11b60e043fb84791d91236e46c83fd0fca23243ee8183106a0e0c19f848509bd20d63ee8dd105aa047a3f2c8d90ff51f7642e88110d6e1abc33c88d9030602543fd8835105a058c2fa83370c2e172432d87e30fca1f7446d81590fed236e17a863a91b3060c04b817b09f2060c42e88b51021235e04b88cf853e0a6c0bc48b5812e22d242ec18311ae374434088cf10ba20d2467c8cf0ff5235e4678183012e1fec27c817a91a71f943f148cf830602540af8329119e19e442087f702b2055417a80cb01c6039440488190572176c42d875306b9233e6e8869302be3b1c42048cb8ff6232604b816302c2337a462c1670285230e1558382918306841c048bf817e050a45ec8ab013922ee04d800302851d763ed875c916b0cf41c1829f02f122ce0a188af9cda1b7a456c09b073a22ae374874f0ec522761a3823f055e05e2443c7690f921bba433c7950fb21dd23abc7570eb21f82014c183005600a400b801f012e218c0bd84d5069605e474e881f03161fca431c7fb0312207a420c7fb030a1fca41ec13501151ce63e887388f07033442d460b8be6182a369c347047d1b366e08db9079636c2196c811065a20b22e3c1df0a8d067e0cf882889230cec44e419f85e620f40cf42f385e6067c08f83f50056009c00b886b11fa17cc34189050bfa187c0708879115e) (ReplayFast.packedGroup 6 0x1c03d5019817e3fe280bc05900823c667e28f191ef701047bd50158ee2132a7efc16509ce3f7a809c5270a5a1712808c90b1ff9403e7fe8fd1201b1bd43c946d7807201647e286d70e163f52805c3d5074504fe15a81331dbd04ae09f812b056940267fc84e71cda3cc2803c41d0d8d3c5e0598f171d35401622585c4a0070b441485001847608f415a4e5580c239527ffc17502ee0ad278bc3471e2d3ff627384b69ff71b8447b4ff982c6050a7c9cf931f893fde23a82b49feb01a403582b49fe73ecc2004ff188123d427f7c0531fdb102422f83a29fd705840a1895303193fa60b08f4302853f9e01181d09fcb04dc09282b49fc70e447484fe182ca06327efcfd1031a3f7638c86f09d6f011475b4fdb808e022a7ecc12305693f5e03882b49fa3107c7e84fd582c222fa7e9c0bf01a13f460b280a89f9f11b42254fcd80ba106c7e5c1611f933ed40544fc780b201ea7e2c11700f50ba602180a285cf0b9c1748296915722ac1d04fc38ca61b927e0c16711653efe7da8e789f7b107c0b380ac9f7705c447e4fb9816a222447e4fb791560e7a7dacefb0dd93ece2ae855b0b893ec605f88c49f5f0ecc7d6c2270a6e163a7d5c55311ee3ea637487729f4f154c3b64fa58eda1e5a7d1c38f08121002443c409110d3e3620f8f8c9ddb11bc063844a910f14c477640f78766221c73c40f181ee00640784fa18aae082a7cfc8f71de223927cec13d035d3e6e02d80370dbe1b8c3b282f30ebe0ecc7ccc7431f2f0e7c1ce87af8a1e075c29d85d70f5e1e6c2904f9586821e027c7cf8f01353e4e778809a9f23114c44e4f8f8dc60bcc03d4f8d82ce02a27c5ce711ed93e261d283a30802149c2968443095e17127c3c45301a13c8e0af8f229f0b39cc73c4f4b80923d2a7c1c3e301153e0632185c48f8b1b9c36f86cb1ce21f127bfc40907ae14c47904e7b9cf63a227bec04902763d2a7bdc45307393de67b68f778dda3dd6370809e9ee718cc2b44f7180aa14c41d4462b8d861b0430f8676868b0d1431586769edf145c2a2476f8a421ea43b74f6d845239e273ace750fe13dae352864c9ed3108411987f09ecf02cc03482b49ecb117c1d44f638c6612ea794c4211e510fb638783ec9ec304ec0444f5f88ae11742e24e6f827239ba7aec6e901353d6e1e488849eb31b7c04d4f5787620e743b2875a9eab11d40884f5387ba02327a8c04908be3cf27a7cefb0ecd3d362f3864c9e970f5c033808a9e93198c26b4f47856a042e083810b00653d1673880a89e871c3c37880a89e8307ac1334f3f8042022a79ec3e307453cee03380329e7311c41df4f378022082279ac3cd07393cce09d80909e5b3cb41044f318f1a12da797cf0901113cb639687729e57102c02780a29e5301647454f2789f61362792c467076d3c8e11380b89e2306d40194f0188b6171276ec053075114ce29585330b890e8622983a09d2b198c35f4e838092019c1eb808c9cd339b40a3800f0d8d395602381ff0111394e1b28f10927b04b476e493584723a6a097c05901510486090812f0569220611c80b68fe3016405547ef80da02e23efc22d1cf11f6e0b388c50fb3001c05447d1805a03b2004c209001202ba3e4c1fb04060ad23e3c06d01651f16055800904111cde01b87368f87018474a46c9807e1b223dfc40f1e011ee62078e828f4f17dc440465b8bee394a29dc5f70a750e761c4839c87430e241d0439b87120e6a1cfc389073d11a62fc84688c0f17e473445f38be6181a304c5f30c1111ae2fc846a8beb17d432d465d8bea197232cc5f50cb10ede1c583b6875f0e2c1d743b587160ed21d9c38b076509f6135827c84ff09ac13f428384d60a0a1d8c38b07611e7e1928e548f0309d449a4759927a103c3c047078eb21c1a3a7c7d10f4d1cb63a7872c8e271d3c38946fd8e9e1bf237ac74f0de91db63ed876c8f131e7c3c447a98f7e1ea23d2c7df0f851e6e3ef87a48a2b1e6c28a47a18f361fc23a6c79b0e991e563dc87ee80271f2400947698f921da2363c7d90d8d1b163ec86c48ee31f643ca45a98f8e16a23b7c7c50b5114563d0851487db1dc41f6476d8ede0fb2363c76d07d9004e36380128d8b1b140094e79883639e2790c049074921761c7885c90830cd442045c78bfe171a122c5fd0489218e1c788629d5f17f47574e998bfe3a6274fc5ff1d3d0f1e1c883c6877f0e441df40b9812e02e2337c5fd0cdd0bc613a82f08cef17f433b46718bfa19c2225c39308950e8e1c783a28ceb17f433a40c984f20322148c2730521151e2ff85469cb717fc72d454b8bfe152a2a1c5ff0a8539662ff8e588a8b17fc2a245498bfe15221e2c39107890f061c883c08a3b0e5428e43a9871e0ea21d3c38f074d0e961c783a48167025c05940a3812a028a23bc60108ed047e33c811e9cc30e3c7304f1f8b0613343db87998f721e6278ec067025a011478dc3dd01153c663ae86d69e2f08d415a47bb8f361eea78ac6570b053c4e11c858e9e230dcc7844f0f80ba0e2c36b86ed0ece01ec03e80a901560ec407e833303aa1cda786c6d70dda01ec05481131e17057c0d34f0980c6019415a473791ca01ec16387369d673acc0f84eff889a3bfa783c3cb1e0b00fc781cefd08593c0601b8f008dbb1d3c36e4f019dfa3a0a77fc4670226128a77ec7771df71b8404d4e83879e))) (q (q (ReplayFast.packedGroup 6 0x43343ba46a386a618e4351425784ae0b0412c51ab89e639f28d4c0c101f6050a8d3c06d0065469623a85410569468e8b490ef9ce243ba882c41f22091cbe8b4872f04ad46861148256a33f101c755519d89e210ba8a9c2e522de00348a9459587f216528cdc06b04810c061a983008417154c105505b80b60f3c82d519980da1f1c1e0919782be465623384caa327141421b519189fe10da82dd05b0f7123ae02388ea8b0b01b42c2518f88ce0f1a8c6d08b07cd39a617285531cd1462e08981909da71fc40ea8059015200dc03d80fb06663b4a8c4c2392115461e82f8428a30b04d40485183885a46067fd8776870b008c1c283c2a2ff1a342c1517d883245228bdc067078545e63ce86f5015145de08984e10359416e82d807ca2eb05840a25173845a3a5e74b809e860318e418043eb801e0fac8b782e50e2245c6365820ca2df0b940a3516d82c2063c38b87150e1639c40538007028545ae062812301e545a611480aaa2cf14bc29485c49e3f02cc74d815f044e3c7a8b2d0a1111516163be87750f761dc426684c902be119c05c83c7044e14dc2c25163832a1f1a8b0c4e322bf1044217515d88261044702515b80920e9a8acc4131ef61f9438f5157862a193a8aac06d0a7a0f0a866c41b219915462a8876e9f5f017473887651f5e02aa8a1c3e5008612148a14f3d8086102c79e51539cda1c940a28973040d454601d83d10739453e48f90332165453601f839ca05f1dc473884e71fa2059402b902ea19b1d94738805d215e02a423390cca2970f6421b514980b60eca8a3c0b3035a01a403588caa28b140c21e5143880e0f6c21b5141897244fe7ae8792a27b101427e8434a27705c43e348e9872223a285dc7c71d3611c485d83c6a27322bc04d513780da3a9e1c88ea6a18b431404f513581fe181a899c40705d13f5e0378fd6a23b102c1d14d71a23a35c2898c2af040944be16d8140a25b38d4895c3cb1c4544a61e88059082a1b7c3718e7105e602ac054807d21ea03ec19981d51da70b1c76943a9809e0ea2836d06d00f5449e09a84aaa2430f64890512580b60f3403d51238fa61822890c471094144761aa911ca23f1dec215511d86a635a26b8cd7106b236a288dc3910801446603683c0a22f0f44620511585ae0dfa889c3d10855444600a8fe6a21f104c2cd842ca21b0144079910b805a0742884c41b215d441e20a842aa20b059c09751039342268c1cc89a8a203134c87fc34b0ce943f629990fc93cb27944fb82f713dd43f602a83a8a0d70164835807c96372c6c0b38b10a1f70f2c5c350f985de164287bc103030143d61e8803b00f543ce20a80aa8dd7105402c86eb015543c658383d116f143be3ba842ca1db1dd421747db9cda39c420f87daa1d7016402e8bc8a1d3042401950e780b2029a872c4150159438e02e841b015d438620a842ca1bf0fec1f88568a1bb173c81147e18da21f8245ec03f117a0e7286dc40f085943661fd90d78bfe17f42c650d580b201f2869cb2f173a434459f505580a203b2364c3890d9125e612c89790e664152868c0bf1f7a231673588c4a08f014407880ef04e6411a867c019002a04421dcc477077212aa7a2c0591e8a1b7a866c15f09b11f663ec8142a1971b8484b50c98086022a863c88b218b3a4c25b501582c6405436f50c388221db2860c47d078142fe02e83b2a17b42544d750bb83ce42e61a38240a16f101c05150b5880e10e2859c08b011a077409550b18cae1332857c05d076142b602483d70f85034e4b080d305f612ea855c50706e206ba854c7130f25429e1ce8ee99dd212da852c657153d428e2068ea8a1431d4c217509f8796417284ec28501d9426e02d83b0a1331f941ce5097807e026a7eac117017e034437b8e6d1fa942562e586049d5f079c2a244d18c3e13447574623806622d40f082b48c43188431184009fdb014c1ea8feca12708f40b780b6841708ac1055091879610aa847c5cf0c1142360d0830f06fd422e0368e9a890b019c1e0848501151f562e6811b0faa17ca844c32906bd421e2018f20a10b0c7441a5083882a10b483180aaa103187c339507f880a10d283ec001013541ee2718428a0f3415c3dc50779dfa417283ac34b0ced1c7e2778597085106c60d981b103e21c7c290507382e206b2838c6630d811c7e3cd871e9f8b17cc3aa835c9e0300e47e2446388c63c02837c8f70ea64172836d05b085504a609e8129056941ae7a286d48027004c371506982e202ca833ce731ed141967a28774a0c71bd43bf5061a0ba417e3638774a0bb13c4215505b8dba1dfa82cc66309b93e4e02d80371f25415e3b48778a0ab1df4216505382e22202397ce710e5d23ae09988eaa0a3107c0b280aca09f39c481d504d8042023a825c5590b21412610081f91ca2411e06282b487db0fb40a35045822603ca821c1351dbd410620c8fa6a07f05d4059503d804203ca809c4af095a404a81dc05d083602a281cd0250006402281bc60f094940d63ce86f51fa1402e22f900aa06723e41a3891ea06305dc47c502f8996119c1e0502d845a02b2815c3dd0f854096812839c8f87019c1e187c3078140a6033839107ba3a9a745c4211d15409e2298f7b204b3ba47fe5023857e17ca810c2331cf1407e1578240a03b11c42a283c6a037406c0684f198082016c1e68f18a037) (ReplayFast.packedGroup 6 0x15e647c8d9b1c46453c6e6840f00860e24936922b13fe1dd427a927b1d3e28543b8840f02be38fc72586c709d615e4266527b93fe0184044849b141a1f4e2758e3e89eb49b40308043012e20ac45a8397206240fc03a9275011249ec4e7849b093e074c5068a1709ea0b240f987d30c15453e6e69283229e40cc05a804300c20e5c93d808702be05f40839287000638fc80d87770e16050a943c39d089a38fc275901b0eee1dfc385871b203224046aa8de3250b0a2c0795283a06602d40308097207e4a0a8a7c04300c2025c8a7881711694a0e1cb927ca503022493fcba7025549f6021927b24ea09d445a880f043a0b945b9527b811204ac93cc27304ee16cc2e0853503a149de0228123018a03ba93ac20103f20ad248dc4b70176246a935c17524d549ce08182b4a4e30a1c82a526f82c6240287dc39124ae43ec1ee914ea4db166c725526ba43205f24bec2e51add05d6023806102ea25f287dcc7500c21f0c1ee9029078232cc233841109d6406c3ba877124c116062a9858092fb25f415a4b0582ee2c0e11e87ee8f871f0c87d924b16062c141e68b8096070f441e58b02a1f71f0c5ca86010bfe0f2403083c521f53e1e01d8117017e3e1a934c3cb193d1f0e3e18b93072e0f2c8788b8300c2025c1c888b500862c7a933c22b0b05499611e81770171498e1ac84ed031d3cc627384531e611c2608b9019017e1c22930c1630995497e32b8adca467114c7fe50b98f8e42e48454581845616023e1c7c32465497619e837aa4670f249198ca9229e496e70a83cd186548ce1e483d1079630a464f914f80c2010c8a747c3a4b60f24036908b0f8e0d1c1e0810d0f8648ca92dc3c9222e1f0e02387c2a46748cc0be525989e60d540c75257812e018402388b4a4ab00fc8a0503f80d240fa929c5fd0c0205c426f525187220f9c40b4f1780d63c5a927c237016d493603687c702d63c5a925c5ff0c0201b41e34ee988a63ba47bd5171807e0b948b880a0a49308dc0b780b8a48f3dec4ad88be9dbf04b476f524589de3012921c4d309aa1292920c06902ea11cc06281250221366627184ef1b3148fe2ff83c6a47b106484d523b847248e62ac893aa413482480d523797d24064618523588221b1a919c3c918660f3489b8e14a463154c803522f82c60512916c10702064152915c3cb08591d2e1e590da85ff02843a582fea453080404452278792464a12dc22704b548960308922a2bf13ac8af522382be13c44805221873a1f963f28430a143428404d521f82e202da90ec3390f013d9e4448f66a437180408682b49e2b107478a521982463b7a90bc657143548568f58774a4270e7c3f291dea4230f9473b457d87d215f21afc69306bd427e207909e8fab0b2c3ea448587ba121238fc4130e3d033e01c80cea15f106c857483f857e20fa8e3c407124946ce28091b287d700441f551218082026a846c4f722413f5601c8fd49f230b34846451587123e421c6c38d0a290e8602083a0a2d701148b550bf883642fa198c331238d423e15f908e9f9f12b47e7500b80a6402a8dfc30f237d4476027911c8753102c1d450858bd24212907c5df0501288650f89fd0d262882906d2090859482e03383db1cfd48263f2839ea2e31b9c2a99170a40f13fc8f852058676091a901c233015542c62bb84cc8afb138c2b8857d22c2219c26650a589ca4292457c4e52161051e84b88af04e209b40a3401384e209bc01f8013212d217e42f858ca403145c72c509d824242728ffc3dd1d6d22ae01f88ab111509ae277842e819f09c41358117019d47f61eb8f20a10f0f8484350f580b643d28fdc40f079e45228fcc4e7218d248e02289229cff011c73f4f258a6e3c9426c51f7a33a47d63a9809e910b018444251f380ce3c6a8f8c40508753c3602c8f0ca3df036401951df8822138c215501b8822477a499c0591fa122b61c989328dfb0f6421c46dd89e20f4401d8453022e22b436e86fd203547b603688e8a3d70e2c20b86c6a3d3163c2c9834b0ac2134c3394f6580a63d928f3c5372291447e25b84110e56447a8f2c41f205d3dc62048f70a3c701241eb83a28ec71d6c3b1875f1ce21b743bc80ab00fa093c21651e19ef6046a8efc4eb085542be1e690aea2f3059420f84e722f1477623884a2a3ab105482e50b38a0a10f27cac3e1080610e247ec06111fa42cc48f430986123e5241fd1d5107e43721f6c2e50aa60fb2788c39100e23c422c4c5890801400e261913481d317bc0749002a373038c8dc51db83b215d432d51d9859217ca8e1c2c90c150ffe19891c2833f0ffc04b819f0485475e0868180a047141421d4757892e03b21aec35d0b9e408a1afc2c50b920be430d835f0eae18ea8eac5cf04fd474e0718152a3a30d2433a51cf8636193a8e6c3410b21408e3aa90229e8b3d1447b47258e4a39b4103800d028d472e1a49080a393050c457809ea38f18742fa51c5806e016435e51c38c3a13142fa4e758dbe39c437386cb1ce9470616982909f5f106c7d7474b8e961b928dfc5ef01d621f28dec72103e146ee1a08af2a37302540ad51b7801602aa40fc823103e00ca76bc2d7033a3b5a8dac3d9087942ce1a390b28e63096439880a0907b011441e51b38cce05cc26d5179a2f2132a77ac6f50f39082e172916f1dea082a8d8c2db056946be1898380a35b)) (q (ReplayFast.packedGroup 6 0x1d94179875f073e175c93d8e229d770b3415a4b0582ea00fc5828e9f813a1b843bb8eba8af315e47824b059b5205d474f924b0ad600fc1cb8d9b013a22f4370877720362c1471f4e9f9d3e05d2783c40f1e0d3a7e2b58c411c46103c7cd88f69b5336a474f83dd16c53a7e0ba8da91f76388c20787dd1b77138c71f4da99b7640a40ba8e3f082236a26eac59d1c9936ee0ba8e23081e366c27887dc9b53366c71f84eb0fb9357677e90da9a9f01b41e18b9fa116079c85c4285850a03c20bac1751c692d8e023888491f30fcc75547b982e202e20bac175196e23e43dc4979974242a445f48f987a20f24620804311091ee60ba8cb70f7223e2488c48b03591ee66e68979122249b4208842d0eea1dc427187b900da2d8a3dcc411085a1dd41c492310f7238a25b1c7c7211642e40af81e7231e132a488c97900760e245b1926d02e244ec27d9069243e15e402b806b048210b419d8779035a0bcc4884b639c8a2d16209910f0aa6417a4bcc04d016a424c1c4897916ce2d8c0948f67168a372420884e3173e1d6c3b08e6d0eca1dc4363872b0a9a2e84697814b1a9e057c26686550b1a14dc8fd8dbb23324a4c8a98da89a9f02cc01080ed059a06925d0c453096d24a62838928973f02d45b1909316ce3d9c8a88f7b089a4a846974b45816a2d8c8498b671ece04a40b884fb035a0ddc1b58dd50c9e36a4579929892f302d4849856b071225e42ce8b45173e138c8ef87770eea3a7c3ae8771016645440af844d2536393428390c30a9a435c44481290c2212942089194973f02d48498ba1173e391c0948f670a0e0ddc0d681af02be052c9238d4e968b02d40b8913b09f641a481f8057168a388c207907a968b00ec36a875b00f63dec08981ad034e052c5a28b431196357283dc1711cda1d9484d846709b213741f886630146053c8a98de69d3f00ec3bb87750ef21d743b282f322a23dec1cf844d08a249ec95249798ad600ec3dc89791c7e1044271907b24423a7c3ba8779089a1dc417992a3254b008402b806d00f634fc089814b01dd4a8e22680b302be4a6c26592a30166057c26680b52126060c9259199025228344c6819b093203f44fb8a170d0e1f52951c0b521262e2c69f812911124a860a59291850e03c24bcc0b5212605c489d84fb243e2e245c58227025206b41a689788f731ebc3dc48f982ea32dc6e6929111f20e249518c2b188e44ec2cd92a118754a8e1c48fbb0086221493683dd1c3e38a4950d07b24621dd247cc8f918814a7e30085fd09b94a7605a909304e60b347b352978eee477a948d29718820e2447c926d1c9641ec820877691f3018409d80430112221447c815f25362eac9238fb91aaa0b3c16a9290a53723249238eab16854a460a59290a53313bc31c82e515914a5e6208fbb1c7d48a63b687b48b1701b42c551e19072074275ac17124511e9e3d38eb523c1162e238817109f613741e3858b0171154607e86068a9f153c2a85295878e162c26e507b882241ea914c66308e21372122c6a9048904e6023813924514a4e0a6836b050a4a460d7848d01e14a3e19d837ca51b17ec254528b9f7632c2944c33b048105d60ba8e3492a73f3c4a9926ea50f1c2c7fc513587121b1a2d4c5a90f1244d2742c451089e3a1237dcf7b0df63e1a6f4c33f0ce91f4e03d807d022607ac88647c388b237a20bac1750f861f4c65b4eb38826373a08cc7a703ae046475951e7a3ce1632316c62d05e149f60b184cc8fa71f4c6e6522f8a820f1a7e7c2e5245d1ebe02d840f00761ddc3ba87790eba1d941799151073e45243d7807c9bd3031c7e747d38fa6366a582c44d00da11c45d38e4b1dca0f1c43c8b05248215042ce82b51bd2393212dc15f030a096a768c1b70a3937a627c8ed08fa731043e98de924da21e26f4d26d1bd1096e12d87ee9bd3087401d87770eba0e7c8a885d70efe1c6c3bc82f30eea1d943be87331bd2104c1c48fa69bd337a41a884f11202057c12c927b044e1fbc7144ebba21e392a3e9cc4124fa1f4c80d859d1c7e08747268de30cc613e482e8ebb08e23d2426e83fb02be16441138728a5071134886522388da3d223e9c59d007615ac3ba87650ef20bcc3bb875d073e45442eb927b0efe1c6c726821d1bc61f4c33184f9244549f643c927d0efe1c6c10e8e3f09d64a069378de2a4fb49f433c8359043a0e043278de30c722b6a93ec7770eba454401d839f0bae1dfc38d877905e61dd43b2856b043a49ec726866309f2378c911ce2308e2488c26e47d38fa649bc71f527b881e016c8a4807d24d707b43d150fb80da11c41e3504583a200b407a5039850e4432818c5d70f47395c32d88d50f45407e0c680bb208905d65d5817489eb0fc426b417589ea1f0c93d903102ea247c80f90faa063247c47c815f206205d412081dd208649f20bacd8f02ea4a045c99033016a23e487d926b038245ac22690391c5d4a066a390271c5d05d681980b511f24a045c98174a50323e40af927da48e351a938c13324e10c6618c81d0a4f713d4654501f8556407a915c22b13b5453e139827703a143ee819817d11f13a7e0208453244113d665b90fb0f8613d250ac59b105515e6209840f1c5113d66cd85790ebe1de427a901b1c7d13d627a8397123e077481f903100c2025c93e44f5923e40c4021806112964a0411d84f51b99) (ReplayFast.packedGroup 6 0xa641538b069673132c73e846722322ce2997c03d0f593cee13b827907223cea996c39104ee09e40228f3a94f7018491a4a6794f60bec53349ed93da278c17b89f4a65726744cd82f7133d4ca605f8fe8a2e300fc05091710dbe0034736916ea64f1b7c84b53258e2a0632991ce6d200e003c7fc53018a321512315c3750c5544e689c821b20c2366a89cd061046e2ffc8309139260231ca98dc6df0bae113c2a786c6a60300dc1e784190716027478186df0eca47ec2b686c6a273363c830d1390436418411b8c40a2734c048309139046e4c846205301a0c208dc980930725da3072980d30120c34c6c83091391c6a37e4990c531263310247b25061879a106498c9060a63f41043bb5061a0c2088471a50cfa19e4172830d31f0aa60f3420c838b20c14c7e2a98419195244d684b91350dbd4c761e59218a6370f3c20c931987164c5e2a99060a0830e2c8205315842e055a985c44d223944e6109930b227232a2989cf5f074544e698583ab046e4c4c92d9138a6274c2c1d582371bf238d444383c922714c461e5930d8a2a3482985c23726164c445e78c61079e016c20c930ca62331cc985c237261e4c2c10a8c40897b18cc25e530f842a366a986cf0105e61de482e530b879e106483753098f9e4252978c16325e24062983c237179d4c161e78df8a6070f347c95301846e30ca97fc2c903e14bf602483e311094bee91886dea3330f248cc5235871e012445a50cf9cd21dd22b7c163083a433c04d800f0dbe1b843b892350eee13342b7915ea5f30f8c41e52f782ae3caa97ac04907c604ac0454a2585ca2892979c3cb1c494bc63858797099949fe1c49231196149a69348ca898e313c42718c70a43313c4774438d87ca0e3272ac601094908de72a8215123e08dc11a927e827f486409f52ef8d7e126435d52ed8ea6427a93fcbab24fd20b64d6899f0d1626ca0fec14d105907de0fe81f705694bae0b087d881f3085407c51779ef61d84395865308a6491c05f8ba102be45dc06852e98a2a351a96ac3db1ced4a962748d94a4ef019c1ed83c081f303e428a8d54a3e740a47115091881e4242311c62303ca0ad23d7c40f007e1ddc3ba875d0f5e0e7c1ce91350bae113c2a751dd82c202b2491c06707b6248a1f4c2e507d2388273ac04524ee03d413c82b4931714148f840f9842a03e2495c03f227e0cca1b7c14d06de06ba35ec70702350cce31c892a852f13ec8ee420d917a113c01f809d0dc61d7c1cf85d705e61b7c73686e70d961c948b782e5001a001c0608145041a01ec35e83330aae144416381d5052d1cde2a6856881f300fc07c80451a1e04d439b8e3507ca4b54045805700ce388c20d90b31b3602744c586df04ca39c44f9818501511cde38091f31c451c0601f809d0dc61d7c1cf86e10eee1b7c3b28e71117a4aac3809106846339c43b287008363154c95240f9807e0e241258ba51752343c6208fc711ee016436f86e3117a0bcc3af90d5073e0b1c2eb81b10d8a39d407c822f04621cda097c8f7007e04bc89452e789ee21fa972c16102851c069678700a5c704d407647e58fca0e7a970c5151a794b7e0ff92d4a5bb00fc7e651ff80ce47fa380d0bf221240ec73c81d90cb61c0480152db867e164296cc3e508714a9601f92a4a5af057c81d52d587ca4612969c3e51ddd4b468ea87538ea6425a967ce790aea42fa4a0c051229e008c0348940a59b13dc21e51539cda454a965c50323694b26281843a9d7709cc75d52c789f23d22097c09d0dc21ddc36f8e71082a3f1c0978187220d4b1633d883ea587195475f86870d1a283a61bd2c31c360f3461b52c387960f4461752c197260f2c5c152bf8a2a2cfa914d2311eb13c569148f14a0e7487c11b84fb02e24a7c834806b02523d9c1b99072a57b13a421452bb988a4ae61e68e26a56f107c3634b098c1e07421e2c06707892c1e5848b07056920b6282882ca56b17f42c9401b805a006c07a52b389c2441a958c4ff08793f1e47b8ef11f8d4abe0ff8f32a55b17ec2fe86c0a557105478151a58d861afc30886651fae0f048d283c2a54f4a9c0d752a99fae3a9a953c10303554a9621082330f8b1f1404e5099a13210b23e8c1310fa14a8e0af887e8e4b0b943928f58a5430fbc21d529b82c6498a80fcff902c6407a1c6c04511f906ce0d9838ca507147c94152998142147c7db529789ce12e281cd03905694a5617287249f73018409c8fb8a39302ec8e452938a0e1afa93dc0c502f90c161828780a27344e46a35221879a1d0a8cac4670949463e4598d46a27338546c78f931865445e37387bb0b01433e89c8ff8a153057c4595015872a06dc0194dd589f241626d4c3c90a2915e60f3854888e711cc867417582ea38d2212c56f099105d62bc83d1188215e41e48b631baa15e41e48da9205238fc212842702ea00fc03083c108ce366c80a809ca0f71f8c32c4da98af236a41e48b63222d3a7e1e583d11851375689585789b5315e41e583d102ea00fc620809d0dc21ddc71190291c7e457c6cd4b058a2a34ba3dccedb056915e66e68b0502ea15e43dc803f1d3d1ee63dc8dd51b5238fc7cdc03f1d6b027437092969b53141c75a47b980da00fc04e8f050dc210443bb843109c238fc0b88471252a1ee22bcc1751b5249b42bc4da982ea36a4620856b007e027445e86df0dc6)))) (q (q (q (ReplayFast.packedGroup 6 0x4d2e02e866301ef16442c682270a6e03da9a4c4ff1d85002e20f8e710d8e002c7e8534781223cfc9a2c1c101d94d0e05a90931ecd3e761bb8f9ca6830f6489b52f587961c02819c0b520664bd299fc22115f94cf60b08a349e0306dc29e8f00a6770f54443506d881e0f3c836533790be08fa99ac58d10be3b9a999c50320fd3d760298f5ca327100c8c9502d884240b2996c3cb22993e0e0248f82a2ef01048bb4f3f80323cfa7c7c453218d2bde763824095bf0cec1a381ac95b32b7c56c8af71f1d2b7e341868b0cfa2b7a57bc69d0d0e1a4c57b531b87ca42ca7aec3df1eb9464e1ef9192a62b059c45f8e6b20753d7622f8ef28b0f161c0f393008edf3ff4807879300023d72288c5110edd4bae40a888aa583059427184b70f1a1e4c3958e710e361dec056818f04a2458295fc47709494a6628388cb234948d628b8f5e9f130e3c00a801f1f1146ee2cd8e710eea4672770c22b013e0d6477051a78e6609628c6c6ed0ece1ddc96790e09d53054475451218e261dca87cd1bb21f143c673891689d2b140474a50d389e60d64114916c8c33144430c876ea18b166c209842ea183018405c451b83c6146c2a3507982c240ea44ec389212e2274827d31b0d91407615e80cd05053f9e5578aab0d0a2a62082c103020a02ca7c7c67b13f53cee9618a129e03156c28e4efb89264302763ce9b068e02ca747c0471fce023a73ac4cf080138860a582e8977313dc8da4109888e042406449cf87e2408a4e2c9cf139209444e247138e261cb47104ba3a0f247ea5c4c3f307e22dd619f83390c612dce03683c296df102c7554b6b8a6e1602422c803108a2de2437c27304f221ba5a1d10f0b361ddc7818727000b00147444b39882a1fc243dc0451d1d21165d3884504322dbc5a18803174e211443d8b39007e108c13a80f905ca1c944f5822723192d0e4018ba7108a21ec59c8891846e03e243dcb39079205e421190f1258208dc448932d20522cbc43d8b3e908b2e9c4228b3984422c7a422c845054a0a8c14c82a7160e21141e88b39054a0a641028277257d2ce601f929896670a9414c820504ef09dc139805103a12cae2068eaa9637418c81048b980b2468a454c09704ee09e41c891a6908b011c422487b9f822e72422cba7108a09d45979257101e087c1728b6e908b2e9c110817904e609e4422812d01da05345af8b1f007e2dbc1148724908b2e9c1108845163e2cfc43d91210dbe39c473c8b8290f708a45af484596560a9405282a3047e08841c48179054e09cc79d88a916660f74814813b1172060442280cd10f6227458d4b3384522cca454cf3b07ba22a2595c0a508464b045af82292052434a57ec23702e9200e5d3805510060a9414c8b2b042a0812401cafd00aa200a594c9eb13c20bdc4f94803814a0a941518215110e2cac11f8b5f010a08a4401923495fb2ca4597805515fa2e9a595c27704e614c40e84afd84ee29ec152829904e614c457e4b29842a2e9a53dc09714f51ce639c87e882f305e45d34b118452276a0bcc21f02f22d445b7835116212c5602c9168825f0f440974b1386a2204a588c24b05460a641bd82751d8d2c061e78f0093bf277c4f482fb13f52bf610281d082f305e45d349b988be44723ecce710fb109a61e580f8841b102c7958f51262905e65a8820d16be2c041348b1102c20a8c153817904ea26e41728219162909a6134841515fa00040018fe895fb026c2dbc6df1ce239b4975426989e22c4c59490c5089a09a410c815884d30a9415182990b6e09cc13c80f51cea014c57e826916592c4e05f888b0dbe39b48b7821916552c3634b818e9617413c36f4b0184362d7a4c3c2e5130d2bfe20a8afba3aa28963bb87750e1639c4975488185ca45d236dc6db097102a60548e710eea4752134c3d101f108365a88b5f11022c341068b9d23da09a499a83cf170509a61c78237012e108c1348053116a015c51293331602103c1c5905d0eee1dd43b687650a9a0ecc57cc5371e252896134838f012e014c45a8057163e014c1398279006e117c07981131f1d09a65c1826900b628945898f0116ea1b52512c40f20dd09a611b8afb15fe2c0420784f1265d08365868b5f041a085411b82a70532050413a8b0b1686045c1088153144a2dca106cb0d11022d7c58f8b79046e0a941518299054e2c1c1c4826907a213c4976909720de22743728413089a1c6459c8af9171208641068b6a967309cc0368b3904721fbc0af818d022603c40ac8219174d2ce62e082a5203a2e8a58bc66309f21afa586c21316bd22065af82a3054e12fc0be823708462ce44408bb9162e1fbc11c8391012e09dc13c806d006600d411b8163161a4cdc1c884eb082241bc1e48efa961b13ac586856f15f52ee621182a3054e12fc0be8881046e4cc41d58411079e477c837877516eb1d9499d4b1789d610441398b01162e41bc47b83d10dbe1b945ba8e6d0e32014c22f901e910322043e3821b171241845dc5333846e2c348308b00967308dc9988213046e13ac20893330e2e1ddc3cb901b07920f3c0b18b38a6671b84385933320322c4a99dc423162e2c9483091fb164e14dc99cc2390ab2163a99bc09704ee09e41c8806d0066012c58f5335846e4cc2999c88b11ee2bfa77dc09704ee09e488c806d08ce00cc26580351df61e5a998c2a50546) (ReplayFast.packedGroup 6 0x13142fa87e90f9e42548e18a6b038e290a073d085038226bc2e68999136628ec4d68a35132d01360a9804d0702067407489a3070206740d189a7096626c2041c6910cfe2aca026c27310e20ab4465804d01ce03a450483a9067a4e440e68291010628244de80a2810703a450483a92146020a2f6ca9d147a131455a4083810612245198e3e8523126c8518083a2063822026c2d104e621c415688cb14121e9419e8873056e050449083ef0522013404a8083037a00ca148c2d10282247c14885ed01d20ea45364a3f89ce138c6b14a3b934e265426289b294172a6c5348a9f138718143f1c7e306610ea60e683a8937b0fc426d44c7898e282c4e184c11379024e0498de69417130c2628a0a90e30b440a9887090e7054c168833b10e30dec9c78eba906b02cc11f47eb839600ca3f3c0370e49079619d81e51d751e9616880d927151e2633d8a9e86cf01c4917417f9c1a224465d415384ca054c3018a3f049603a41b34153906a28fc0a980e9093e2a340bf85d70f1105fe51f8153093e126c244817f27220adc53787a5067a0b949c947a5856e28fc0a9849f14de05fc9c88ab30c3a126c54d84891526130413680e9151a10fc2fc8131222a3aec33c85ff06622aa43f387a50a1e1e260e68aa282ff0adc51f8153093e29bc439887101d22a342448a9309362a6c09882a9036a44548f7867900d605fc51d900309861e243f5833115661aa42598ab0906b28fc07482d104e60a442d585e3150205041b281f710692a0616882910bc6054c51f80e9010e20d251fc19d1413038c0ab49bf98e632a46588fb1193d219611b8c51112233ba41ac24b06cf09841b3415382a646e43fb4367932e268c4cc89af03aa4bfc16485cd224508d689c8bf882a70d9c2f682b701d20b44147886302a608d40d18a08846b0d9c14785b101920b4407482b706ce16ac2f6828f147e0d9475d8153046a39fc0da843d039600cc4df8864846b0b4415b83670b5617b414785e90bc6054c0748a3f032e0d9475d8379087a044c00a8065042a20d411a4a3f82a6218c504c141046e05fc5364153833a084c0a9436785a20a440988366906b4e444df8834846b193c11a89bf1d7625f45db49bf9e222a440e683a6846b084c65b8bab1d7608d40e6886301f228fc60e44c79426282426389be94ff2f3c1e88ca894db440c6ec8d79272a33ba1bac5fb0bfa1ae21b3c2d1052204d41b3837492fb3f9c4be86950cfa2a7a4becab10d362a7241aca7f150a12cc540437584260b441249115067e0adc41a834d02260dd4536897d05ca35bc645896b182529b65368a6f0d0629ca4bec4e109e625f47e343759b3e311465d896b09c213c421e8e3886cf0d9c168829101d20d341ba813516aa17ec158860102262c1c25084e112d62eac1108b2286eb0b44148813505a20a4406c883501ce09cc1ba8f1101d20734431914513422a4674f8a91260a37ba9cac2e502c228ba9c9c4dd146637829c8c5fd067e3aea9c7c5ab271b04c4148538b852216c40644fc794d229bc3428a72947f28fc54ac0f919dd2a4674f8c1c947f00dc7e34a3585920cd2519ca33146a2a442638a9e946b13142618a94946728d451984c1147d4e2603580b2846b01ac11a80b8a70f26c44d384b313451cfe164873ea70b15d43d151ef81ce47ba985c3c926153b4e01d841f238a145404d86e305e61b7c7388ed2a70704ec1f180909e37019c09d8f1aa703138c7c750c98276019c1ee90c8a6ff15842005011a02242c60b2841509e21bb43bb8797015a42c48ce537da4661e4c38d818ca6f71bd44994e739ce63f427dac03f1f6a3f42884c41b22124d2c23383fb1e9115b62b691489f6f00ec7db88f6a6f3156405a823926721d0405b859101c215a207bc05d083603da4b5c96b11ed40b60b2902ca363018405a808b011a3b1c08291b0a6ef10543ad875f1ce21d943bc9375a0764424261842aa6e7182c4d745f38b9617ca19ac5770d060cd42f987e30cb9449e313866e9f1323a41ea8f8900e24c0479c4f3388be449a748c3892461394e27290c68f9318e46e8424783ba091a239c0971d21080e1ef843883f704ec799820303f611cc0b9816d24364a343e444739e6604ec94f81ad1ca60d9404584730f914dc618b864ea6df0f948a2536d85ca37622dfc5bf0b7212c29b5c7e321b94da61728de69fe70e3c8098ff2a6cf101c9695365a076418c8484f4f806e3d3c85f53638ab23e8a9b0c5910b1a079c2a3535f8812478a9aec467205f107c817535ba3ca4d6636f88f68adf13ac01f856ea49b1f6c993481582c6205484b4fb180ba4932735cfb11cd6441292dc40307be3bba836c05b20d946462039190846308c436f520188a647e27a5c091011a019409545cf82be22fa1adc5cf06b643721e2c06707ae01247a5808d08fe48041e2524da036418c7e850ad80920f5c033808e9f3b141c7ce4ad98caa2b62815c8a9205541860c190609d3f3a7c92d470980721c226ccc4f11b314076925924c86bf0c941af4f018a523c022edc5db2039155653d90ac836715540d94b4d82f22d325cbc845172d3c3e20d8f0e9e3f107478f42e784da0b9a2c2c41d0b094d5e3138400a6ab140c21a502fa05e45e436f907ca6a7102c80551bb881e46ec3ef53518f8614ca9a7c3dd1079419620a805920ca444a9a6c4c31bc1)) (q (ReplayFast.packedGroup 6 0x32a42988c9509c63c7464f816726c926fe4df934780ce0f747ed51858a62461481483a9080a4b4a8c2c531230a4c6c78e83a8a30b32c41e4813500a231cc8c281c7268e314448d80571fb54d1e1e48b23163e23f248dc4e700a23f44376890b0e16246c7fc51858792461281ed03d1d6d4cc6033883ca57b104495e5309959e1d042c65305895a459a97fc4af22cd4a363648c9ea4f336d4939c22919e512862fd84a0952b2a54670525d8552151c42f4fd59faa10241d2522f863e3d32910c06703d2151a739ce73111513d621e843b090e13d28e9c3890ee53fae16d8fea9513094c0f8829506c121361a6825313891436312865085970b2c426850c8c130cf419d80b68a1b17343044455887e2a242868454a38707649c24fa58d662a9a77ccfa509990d0e2b18ef886170d0c18551c18a0e183a183c30705d546f60229346a3730b54132837ca2470674497511f85aa09941bd5117859a0c341bd4755858a0d843aa85f28c8b0f8c32251158bc22a9a00bc027002e03b27facff5017125864b085ad154d440e166830d06f926fe1d489be919f233c92e4acf8b1a079c2c84ac7959e2b8c17c8ac69e93198c7a484870d810e8e20483a2a1d3146c2a383950065289677a84cc8b471054512842e8a4b102c75445238a46168c29250bd845236c2851c3e5087942560248ef2a08b011c78d50038c024a327f9c3f1086d2a7e271841104722a7c266815f0172015c1d9905723bd2a7e3cc8a9e9fd7077454e41a982e206a2576c41521412bae5758aed0d262b421dfc6010bfe0efa7f3c2db05ba12a27ead01326c5194e16682d503a10d6e2d68534857f0afc1ad46498c7a190c45646418c82192445640d3817e114c7bd875b0ec239b4329872b01a53f1e20783cf20b93f0e0ec857f0cb53bb67808eed0b8902a620a80a89f6313dc8f841fb89f607ea559c4e3223d2a7e3bd91de9537133411386550b211d8e02c841500760f443b149618d5a19c24adc31306fd0e864b0895b074129f61ef888694f32a6c53c8a7d0d0a29d254dca9f15661a3454d4a9f8d0e1a7c54f46198ba2186255ac03f15693d1e763817c9e2f01c42a083c29de3443c3d191fa9d77445c04e4ab59f5e3d62558c17d0696164c28cc5910a32151a556c40523e208e48459378800b001404e4aa9932e26b4129899e954f0b641244aa5867e3b9a551c28b00a24112550c3471e8d2a761a39272952f175417e827e952712bc26b431d863a1cf2547c6a906220df2546c05101e52a2e2f191c0821f043c8744a8981fa0472543c0fd087e0334235884702390c2e1858780950b104c2cb826a950303bc079828b02b129ce4018a6f948e2de2536c3cd229129ae2a984190ee5296608b80bf1fd5291e4f88a4714a313dc8f88ba6948f291c5af85c1054a29441e483d90a8e29645d38b9d01f24ce45d68a699d224d6252ccb5f04262c7a528ce77174d29268f286de948f28f49984a439f5e1b7a51fc3e5259928f64018b5f042a07fc0239278947711343b74a3789fe10ea101c403040528d62719140926f198c49b4a338926123436146d78dae4c2c7ea49e7854a0a644f34a31880e4b62517c15b034d282e27384ca941300dc504809c8e5f08b4210872e94133bc4910487b84e609e443d49f1908a2e4a4f3c20524f127560ff938290e7053c795487193ce0bdc4f8452d8a5a3fca431ca0f142219ec509460b8d22182a3d2ca3f1ac91e461c9838f08c9039e0738ab10d2a2aaa3c4c63111591ade33d89d48bdb0cfc33945cb867e1ab41c140d5807a03522bbc1751b650ea69348c948647059c4bc415382a626ba15bc2b11e2d0a46273937c82a7269c073c691136103564458fc301a90136186804c810720ac403824f100101361688153009a0aa41bd819d01d2268c1688153009a0aa41bd819d0346020c25989a68107020c0a9804d056e0b44154837b032e0df40ce81a301d226c435489a707521e92041c2d102a60134154837b0bc64e32026c153010620e41918291009a039c07483a9934617344d743238d660ea2148c15301060c8c148804d01ce21c419e9391056e269c51d879113390c8e0d186b507010a4602680e7135d020e02680e710e20cf49c882b701d207341918577010629ac51b8aa715122a8c54b84c50522270a041c577064601340738871067a4e4415b80e90b961adc7e385ed01061e2454d46b781d2013407385770d6e172e2e585d715191ade07482b7272221c419e804d01ce0c8c2bb86b70f4b267451d89af0f23270c4d946b7950e175c51d8a0a8bdb2ad42f68a9d13862ac22bbc323039a01340738871067a4e44074849f0916218c26e8a3322063802191c04d01ce21c4439939102a60adc0d183810cf21adc4cc80e9064607342bb87a5154e2a245508aa310820a443c847a5935a0c8c0e68577136621043f487cf217915de5388ab514b22a945568ab10c3a15dc3d2865893871a144e147a5a6121fa21ffc9b1136619ec4d743a982620e02148c5cd0ba62ac2073c19d23a50136438833d064621cc9c882b701d201342f490850442193c32886790d6a1acc30a81c107520a440738a3114a22a3c5468a8b148e0ffc0ea82c9049e46f43f443a9953e294c5438a9b153229242e6857720f64762073c04d0442193c35986b510e20cf4439939101cd0a465178a7314de) (ReplayFast.packedGroup 6 0x9242ef8568921f0fe41fb82d916ea0dfa1c6c38d12e225b434988fa870f0e1c4154907920e25344a8868f1291241e48389710d3625da483c6950d2225b247ec13101e5205640a868b0d3a25ea47ac8f50d161a5c4bf48f592ea1a044b84815920e1a0c47f438d871a240c34788fe871b1a7434b8976870f20bc3478832863305947e4425f807e05fe1148fbe824b00c400e8025005e207a03fca7f19760494226890f212e1b8c3af914d07921b9439583ef096e138421b890f00fe425c371875f265a38e2092c12514fe05fc0aa87f8824b0074017825f250a04d448790970dd21b9438c8afb137e01fc01f86e305e6044c892881509c20fdc273831911de0e1c0128125026e3a6c587838c902b044c1fb8387004a063440a815f01720c6447a8135161e049409b838da00229ac6254319826a30fa03fc391121e26fc03f83c917222e3400e88fd25750ba65d08fd3030e22fa03fc39105d2386c487803f212e1b8c3af839f0a3e22f42268b91171a26fc179825f006200740178f7b1a864a141c68113185e01fc0f5831915450ba6487803f212e1b8c3af839f0a3e26fc0528afb07f20fbc21184f122822be4319856905d126fe4df8d1315f64b7448747018b363c0a12fc38f1c1a1c041f7882b1c562f8421c83c9072a097c1c88e5b2542482401280f90166440461b8e4e97c31c041f792d9004a3a6c12f9209105626fc1c78be1079230146118cf51c2223dc36f8c799ce21d949674c058792482407c8e2a97c300943808e2b1d3648244df817f07de10d46028be101f130161f7843502fe0e3c6bf425fa41238ac1c78e0d180a08e412f8c7901f130161c78e0d07f20e5401283911d36163c07c85c718f12f861e684f7180a2f8461f805d1f6935fe6bf8c2319ea362c02d86df1ce213dc7e88e069c5705fc1c08dd11bce2c4c57d4d8b91ee425c6114c79803a00941c883c9011a4aea2a5c1df0a9530de4138573106d1c061c88e271c7230dc38091d51ba20e3c7068a7f04d232ea380ca7f02fe0e3c1c88c791b1635fc7ad870119a930de0bf8d9f1c7248240bf8de715f23ecc6e84af9813e1b7c3b283f9071e0e4411b8c371bea308c83091fb15f2384261bc09f0dc61d7c1c8803f186e0e7c28f809f0dca1cac1fc83ef072213c497684b91ee638aa904ca7f197547566f3817f04963eca8d6c3ef003a028c10d91aea30b02fc20d805d1fd1406e17b8de694ff29fc1098dd09f670e0458945a389e2168a7adc17f071e0e446c583cb1afd29fe7268a7f15f705fc6cf4a7f82fe092c11183811626379a533c81310660bf440549bf8722389a174c1751a2d05fe48782e91ba2084c53f8a6705d2374448d838f02fe26fa53fc91b1c71299e48d838f0722299c61b8df5079e308a533c01d004a3d6a492c38f0722230a174c91b071e0e4449282e911872a4492842e992360fbc1c8890f1c7232ec71382e91c420f2c0a788c31ab124961c78e0d12360e3c1c8892500ea4ae492849bf871e0e4461b9250924b31141ca8391123600740128f610b8e2ecc7138bb7007e24941fc858f044e3ee47df8d12924b38e4415859b1c9d246e28291f11c99243e1c78e0c921b3a4c25d48c39bce034e02080d290f3025c257937e8a5b102429647eb837a1faa3f2c29f1185137e2cb8dd28743299c17b82fd14e102ee10f80bb18c214c464a851f19160b941d04139880a249205dcb230a62325458f851f02722f3c01d80bb18e6137c3f28ca9073e48243af8cb10ef21f0c8b384af23aa21e482e8fc718a2104c64f8cb908e219a482584d7047213e4641859d19751f963f28cbb0a0647c23f2c40509be14c464a8139179e00ec28f839f0ec21cac21d84f71962087c1998c8a8a73101437e44df82722f3c2988c9514fe0f3420286fd193d0e6e22684b6817714c464a813102722f3c01d851f073632ec29c84df073e320c3ad87611cda1cac05d844d0422322c31c84ba817701443f280ef01e202ec145916f19151f960a68c8b0c720ccc25c8cb109de481c6544539979e29fc1e684050a0a452c64f44df8a6232541cd8cbb02722f3c01d851f09be32c49038ca909de16743f244df8852262c654439b873632c409c8bcf0a623254283851f085247c4654442980760f44909439b843e141c5918b1f0a5e1f0c7d99167095e18f433086310d7e0da4579413996462c7c29781390f8640a47d99167193e12bc8c2839b09f64c6c7dd8ca918a2103c21484ef19760854641934b19721f7c831910e88533eec62891ad220d0e6e58f8b23027246143e19167095e14bc7d98531192a31cc1cd8ca9080a0f9427b913d197613cc486890f08010e6e8148c9f0a3e0e6c628841b15f631ca1cdcc73095e18548148c9f097e2c8c5908b1d163e0e34654840f213e1ddc3ba870b0eba1d941cf839b0002000c1d883b308ce050c0af80ff09be3a143348539197104e65918531192a2c7c28f8cb1230a246c09c844d07361d7c3bc842918e60e3480d8ca8885308dc6418cb116462c7c912931b1f720f746548cb90eb2138c2cd84288273246c0308cb1230a14c464a8b23163e26fc76f8139038e07e48b58ec7056926fe5918b1f0a3e31cc1c68ca92412000c208905d250e1dda48dccb1026a31444df931b07ca4cc46398c9f00ba02440e3891aa6630f9499849bf98a232c409a8531137e))) (q (q (ReplayFast.packedGroup 6 0xa4e4198825060617442b5812507f200c400e8025005e163441386ad0d5e395c417881f0f461e6c14987cd0c15172661b882a8aeb20cc43481248a9741ec86e416987f205a42c88327106620dc403882b104e21043f487b10a9505a6419812502d21ab4403882b105e15d41fc83950722205a2bac5c9024a19e419388270c0a1f2c46a854ba3b607144124327872a0e442a54169906604940ea83f900620074012802f1026201c415825102d2178419383030d56163c41392a1103e15d46e284eb1b950c9e403882b04a20c9c1fc8395072220bc3ea88178b8e163a3eac2c50b92049433c834510a2203a2f0c1d5071e204c41582510c6204942fe8395072617820b4c1d5071e201c409882b04a218c441981250bfa0e541c981690bc319842e284f9024a00c400e8025005e1b0c40f85e1113505a640388131056094409280251d3607541fc8031003a00bc0b485090faa207c181858f104e15d46e284e31b951f56283812482d3335443481d51aca00c400e8025005e358c0b487a5103d05a61c88d61071e357c1e5881726ee19e427086ab091a126c9b2882f10361fd40b48f7b0fa9229610e815691470a7c898410d87260e440868476914300c400e8025005e204c40f818b0fe9227e1f78391079210e474f486d871e0e44436485185f23f12284c50925410756419812503aa180e434892483ab07fc0ea426183fe24920eac1d510a220ba0fac01d004a09820eac83303aa0494400824b0c06172436186bb0a06227c492807503e9075642881d5105d214600e802510a22494130c96d0119075609286791002092c2e491d90f96234c130882b100e075442081f5106e01d435792a11249227e1ca839103aa075c4038e5d104d226e259881a911b0bbc35d486d87ce21a628192a090af00ec89244df8b3a137a42ac33f151d213e1c58a6a8f5f0f8c7994783880a452a3abc03f073d1bfe35a93708d2317747d243e187c24252122c33f048918c65238b5a824b18cc09245e3879a1eba2e5c0371e1d165695691a487ef00ec89443ad88364d2a1c3c19502ad0dfe2cc8ee086cb01ac4a040138712004a19cd2f31c6d0c0e1ca83910b8d049603f83870672123c19282d90bf604942ca838d0606243c1bf82a3067e22b42ef849911fd0c0e19c84990672123c1928595071a0e441b28303140a23fc49888d1241e1bfc241849d114a25a44a1885705760eb21b2c125064a0ce416c85cb071a086424788a1104a205c1cc881a86730c9488a8125064a0b6403f8595109e0cfc19c895b10d90ce634a84b3124d04961928783024909962ca8836824b1a442ca83f707260e4409282ab05460cfc19e83390c620d8c4aa88e7111a136c2f1847711a2250c17d934c824b099434882d906fa0074017831322061d5c189869111360494259886884cb01fc2ca884f06ca1a444b0869107220fe4130858f0dfe00c413288f2909f25d434a8954864b0c944094691864a204c417807f0d221e220ecc1d9100d1e26092878383421fe22cac595106601fc33d882e8c630fe41fb82ad06721e222cac65500fe1654318848f0f060c0c42788cd071a0e442418499093a24fc48c885507320af44ae920f0dfe228c1d689668607123c1398302909f01fc33e8631091e1e0c1c68391118e120c24c849d1272245442788c3057a483c37f889f12c60eb603b83ad150d1e0e496867d124d18c6318867d0cfe2522318c9710d122542181c5fb07f20fdc00e802f093a178c456863106720c0c7c880ef15151656192807f120619f447d4325906601fc45b8595091e0c9403f8697071a230c476432580fe1a5c1ca83930722483c2ef86ff093a23d4493889f109e258c2418eb90ba60b042fb81d71272237c07e826d064a0be438287350f06183c46348ff923a257c1cc893091e7007458448ed89322452461c9590732249a2cac59500fd1d5e3ab80f4916f22dc4b886a112a122de34b8699129122861ca838f0bbe14d23c3c5dd0f0d226e2f0879091330fe444bc33b25b5224e19d823e90a30fbc950883b893210e21c6c38d071e38221c6c83b071a07ac10a8851111f087c1c0485187de408c1c7801d004a0e44421cf61118520ee4098215071e36c41c7807f06a6205610f8dd88c8349e4119822b19b515fe2bf8da506b235b22bfc35306aa357a1c6c07f0afe19041c6834d05b20b5440a88a111450e3603f838d137e227c44b8697114519062bf8af9042a0e3c6d88b7916f601fc1fc801d005e19046ec8353102a1664705858d0c3e1cf47a6883b112e22dc47682db10a2210a41dc38f003a00bc16a82d71126226441d885181e6214240ac89f05aa23ea2cac693105d15fe57c857f00fe08541c78db116f22dec3208dd906a6220c2ca88fb11fe16742cc88150d3637e4705861f11e629fc4bf4595871e376410a8db100fe0fe4947837d0b1e0ce4705859905ca237a2bfcaf9042a0e3c6d8807f07f20fbc4a68569120e0e342ca81c50afd165610a838f1b620e446f7802507060df40cd8223016632547bc8cee8aff226c1c7802506760cfc19e888f114a165405c857f24e5228634788a095f30e541c885c70a8e079c447838f042a009485e8e9b19dd2a5e14e8ea294ff0fe41ca839124b926fe16e894c92ff13dc339497b8bfa187c456497785722a5a4b6c49f011125361fc83ef1106) (ReplayFast.packedGroup 6 0x9c62a9822b1e2909be13782710d890c9e0ef8740864b059c20f8fc8862f17bc43e430f8bd62f5a185cdaf02ea337a092c1251b6e0f44604430980ba106c7f480031f990c16831902c860713ac85042cd85f626c20f4c5b906b5078e00e81e303d200ca164c01d0692188a162c01d1dce4d5c33942c18bbe11748ad42bd82fa3fd214ac40307be4d5213ac3d92231099617e807e84c703d424a80ec84c31804250424789c64d92122c40f2122415c1d941f5a3be0766748877483ab07742c74169853e25ba066c4f11b0d020e07e82ca80ff17544bb802f8fc218ea015c22d007e3efa012c55322690076015807f004a05a4041801d005e0764409882b1016075434e80e1105e1ff424785dd093a206c4bd87f501e60a8c0668185210213ec59841d9810609cc2f4897b03ab00ac03f8169102620ac34588368057009404183f9072a0e4c33c86a703ea00ac29b858d048a0b140ec82730bd220ac41b8c3706562ebc2e286150cb21fa43e785f303a9076601280830d4e20dc122802b0a6e07d401280830d4e19e419581d904ea1874415880b186e152a0ecc2450cf2091c405936b03ea0cac122802b0a6e009404186a70cf220ac61b880f0cb243742d287cb11aa14ec18481d8848f07d419582450cf2202c16282f706b9091601280830d6220ba015c02501061a9c0158826821b17ec72a40318c3e17747b54025848a0434018802f003a009440f816910260fbc0518083254220ac350807f255a091c405908503820224492424782d2204c41586a100fe020c00e83ef01460c7c13082950bba091a130c083003a0fbc051831f04ea0bdc131424782d2204c0418395071e0e4c3188da70b8a0bdc312880e848b0914086d2a104c204320eac1cd104904361c98083048e17740ea807f0bf60e541258a730c7e1924352883702d2204c2e2861506561894407826510160b4c018802f003a009440f810d0bea1fb436787e90e42200413382c11cbe0d840f887fd1142074c54e4247806200bc00e8025103e05a4409824b010620bc34f807f052a202c13985e9048d0a560b48813105e0b1434f808321ba1f5c3678e5f0f3e1ff4407830b0ff1099617b8de2848b05a4409816903aa01fc95692a10ff2020c18f824504c7377c6f188450c91091604187f902d2075403f92ad04c6060c12282650c9209d4041831f101e1894185850d06861ff42ee882506521d5441742758106203c415830904a2201a132c275101d09160b481d500fe4ab404182f7048a099432482731015099604187f9063e194430f882b03aa020c3fc82f704c6060c018801d004a00bc40f8837021a202c198908503821fa43f687f510021c8436782c31511098e13181d583aa208a131c7f901060c7c950826302d20e3c3188179169a2c4c6ef426382d201fc95680830c920892123c97b0d81091604185e9101507d60b4881283ab05a440986a1105505a63fc808303ea07540b486ff235a3b3a0b4c169104507560b480830d6a208a0b4c1f501060c5c0b491bf0bce091490e81d5106d09163548ec10701075641586891016043440787e303a905a60b4881a83eb064c0ce818301060c5c0b4881b0f121fd43fe882b237e179c3c880fb1016032c15e811b0e0e1f5c0ea86790d123d3430f883683ab020c03f90dd0d6620ba015c395072200ac2a1416981060e54018801d0726009401781d500fe07d42fe861f067e05a440f882b048a1a6c2e285dd105d05a604181f501c21ff4268881d01fe0cfc0ea9081097e187c2fe8169072a0e4c12285c50bba1cfc4174245871a020c14c8a4704960c541be41f583aa01fc041883710561a0c348882e83ab05a40418031003a009401786a90d6a1acc4158837103e20bc16485cd021a0cd44e18807101e0cec182410d821a13120b4c083072a0e3c018801d004a00bc4008169048a0c9c41b882b186e075433c86b50d66207c41785cd0c0a1f2c46a88d303ea20942f28bad175e192429a41f5864e209c0418245106e00947e1865b100e0a54131833b048e197408680b283ab020c03f868310d620ba0b4c801005622640b482d501060fe41ca802507221aa4840838320d2124440b416987f20e541c88263102d049e9368dcc824b0f34092410d897e1304086881c810715d44928083064a05a400e8025011a02240fa849a8107020c093830f0ff1049e04182cd03aa0c0c1328509024d099636c82648607020c16681d507020dec155804d0c15049e0b48083124a00740128089024e0132149c1a31d0d04961e58c0a810705a40418031003a0742041c833024a0a4c3fc816906060074012860301120b5c2e481d506260dec19d80828b930e3c00e8025072214244214293852605a428f81d5071e08746418db1003a009401f80a10dc61d7c3ab83c9011a227a149c29303aa172409285e110e9172630585c90ff1126e24d86c28b9307546d3839114ce448c15488991b9e1d04891833f0b91182e0b483ef003a0094044886d087224922f0c07f064a230448344c5898a1ff2015c3f9003a00ac012802f07222b3c874858c86072004415825310250a4e4198169024a21a40fa892482d30714419816906060a4a2e8c5fb0bfa1aea149c813104a209c2e88e570f561b444bb81c1101505a61fc83ef0ad215d40b481dd03aa0e3c149920502ea36cc7078a151bf5)) (q (ReplayFast.packedGroup 6 0x10c206822302ae028a1adc22106b61246069821d1bc50d6e07d8d5486870174268433d8d661bb2165c0d31b4d04b63ad8f7a81f702641d580fb0792017c0a582cb025a46f2165c3c908460eac4dc8a9081f703ec04c83ab00be2cac5b78e08848b15d48ef40fb81f6108c1228343024f2bf468740fb884609141a18afd00ea02641d5805f0296388409683f3042646f407d84e11d0206bc0af833d20761bbc73887690eea42fc3a58537024e163c11f849100ca24f207dc0cb26ca0d6c0af81271d022634246849901f6281c1658a1686b7103c2158faf0ee90d0e122809907561034710805e848b02641d5824500bd0cc69489046848b084c1ad842302ea343c0a5835b08460e5c1d583e7188209140938a82848b37342b58183068616741988e4d23be091471f435b87560264595805e866300ec3bb87750eba39c43b2833122a20e7c73c90bf08a2470a1a1c40f085a1dd43b2909b17461de417987770eba00ec87a905b01fa07bc1a1424591f20eb20f9d21523bd0466257839480fb0d6c5d1405f8c16046403e805f03230f8c08ec887196d017e03e82310c16046421183a900be2bfc432405f992a427c3ba8e711906017c7b68c5080bf320c211817500c201d402f821f1915017e84f877f0e361df4399931d09e224041a8819102be03ec05c822704aa0b1c08e87030e4607cc02f81d7048901f630581190ad608c45e7805b1f8e1de41798b0118c201f464a86ff196d192611380b68c434d447b24119846204643248231023208843108e088a2712bc2b083948233144c1108d0e80fb427c3bc82f30eea1d943bb875d079613c402d8119007645448fd839f00fa11449354513846205e4362821304422eac6e6851318820184819451397522e9420584f1081e0e2c1e7805b1f8e1ddc3ba87790efe1d94179871b23f6426c5808d551d52378c48083510a251b1621186c50da34cfc36746c5846213c42b5840f08462a4482e87770eea1de43ae876505e61b4410d8e090d8a3102368c221084616a60ba8e088a271d24485876d096e058c48485130aae10fc2e985a88c171b4420782310e021c1c65b8cb918a2221c1e4860a8e0f1b443808231197232546288b1b213d1c0611882211c96343c8dd82131b991bfe05d93188da308c427886d1084632e489c86d98db2320a362c4230d8a05d2368c23109e2084c36882211b9a1b6698f90c48da30884725435b80760f3c207905b03ae0d6a367c2211c111b1612581188d7b08dc64146b38e160512358c1751a1d1aae275895286ab17fc6e883551b4d196e3408a1a8c9313c457f930b20f2403425b463b8bee17e41d746318c9e18e4508462fa1b223ba311c5570ed904661e5805b007641b48fd807d02320e7a310c3cb15fd185600c904c8c172c6c82e46059ce24082301c3f90bd117fe1a88eea8be71f246d345efa0f205847ee92588bd3435c74683948a230e7c1ce85d7089e1442118c2311b09071e1f18049038d178e8bf82588bc31584989436186c224ea2efc4ef2141071e22f813510ba024479f81c701e5007600e87ea8b9b007443c410b803a042a2e4c01d1541043e00e810e8b6300748f74473803a11ca2c4c01d1ce9152e00e9256898300742c44401803a22d21fcc01d0c41072600e81c8872b007420040d7803a035a19ac01d1ca100ce00e8032846308c419a8bff07c6221c6cd423587c6221a118c335084613041188235072a35ea11acd7909820f2c118889107960cd411a80f90796156401f9339047214dc2c88655153e2ff491d92451dfa4242118cd9b066a08c42608bff0a9635e478385b11ace103c2ce86c9117a1f749868d9f0a3e11342718045026a191c86f8d95120a4a140af91c8846335e419a84c107f208c21cacc0115fa09a211ac3cb066a108c11a80f88463366c11885b12622359c2ac803f079605e46ae90970b3a1b2445e92f50dc2147c226877719aa2d546cf83951db64904331813524ea2b3c81c45b1807e0f2c2078d9d0e02359a118c03f0796103c5fa8d5d117a1f7484b86c904621b7c8a98bd887f30f2c44883f889831304639420f801a1cb410742078b36081a268c8c51f19052611481488983130410d8d9a8983366c6c28d67044613442604207845a420a0a4c2e502ce3ef4376870b0e4e081c0a445759f161dd2260c4c119a9152e1e58d788a87103c8778f6c8a1b15641d644d184523db4376870b0e4e35bc17284d0848f059c12345098aa608ac10583eb001a3cb2268d16f040f003410344c59e860512260c21d098104fe00e8061209204fa260c4c11e56055c260840b1ea20fe2260c42307f2088499f8d7a85e318bc17844a189c612e224dc2211b350fe619a8bfe87df154c1728713109d0e568ef8d94872717fc95a4335a61e0cd21c8c4e3265d0e3e3319308871b3ffc7fa436187f624121aed02120821bb21add20d2062426219ac3351b350d0e3d3920c866b359c6c28221066a0d0c2ac840918e614c47b888f7089a1b942b4872b1ec50d0e1a1803718e50d0e20783cf1b3a1c0463943359ace3614110805b079e31cc6bc8b53169e425c7db85e30dbe3e7c45e85d70eca07b477843318076103c1e7874b20b6483484c8ba30eea1de42eb84530a1e1d9417985212136215c3d580fd058e1af2195c5b109610ca6255830f095108d611b82351805) (q (ReplayFast.packedGroup 6 0x390404b85311ee210242ad81191ebd075e1b081d708560eac0f8932107960d841e7840f00be41bc11888f700f61b7c8c0859d0eca477c726909b08ce14ea215c3ab06c20f3c207805f20de08c40f8842b085a222c1c8932f0dbe1b9427787650e56426c233851108d214ee71f87911a1d144672684699ee210242268510885b017c0f88361085635547b88409089a23dc372872b0a2110ae1d583cf081e41bc11885311aaa0e449978e3f1a1e13bc0b88e4d11ba198c1fd93088797017c3df836183e20d841e4888707950d8602f853b06c23dd48c6436188560d8403e8543188d10ae1b0842d0a7601f402f842b21b611a444586df18f20854623442b80be1ddc3ba86e11ce2222c29d836100fa40845f84361885a085403e853b00be103c7ba86ed0eee1d5473c903b085630ec113815f09de0d846244543a64207c229dc1f1085a200c03e840f075614ec3bb855717be41748ef85430461155e10a842c8a773dd402f442d80fa310403e8c0f03e23dc422684090a6210b437087770dca1cac03e910f188614462ac8f630ad111a603e8bec885b027c02f426f80be00dc02d83cf081e0e2c36f86e30dc239c43b2826f05e61ddc73c863b11ca10b412785ca879701f462041f18a220f2c0ebc3cf00be23dc3df807b0e06471203dc05f006e016c1e7840f11ee1efc36f86e30dc21d94179877721364524472807b23be075c16380fd03e21c7446a8eb108d2169c2b6853a8a8741cc61d43cb80be14441e7840f11ee1b843bb842b09c21b7c3b2909b08ce1efc1e583ab20de477c27782310a860f3c207856c8a8733bc7008e0d0e26382a288c5430797017c1e5838b081e425c36f86c7007e1d9431d86e30ebe051c2ab85108a8701f460e44b58a020d6a193c3c907961aca134c03d0136181436f407d80fa017c207838b0aa63ea404f407d84d201f40ff83ab064e4e0c118432780fa08dc10a83271a1d09a602f807d046e08541348e08873708dc43283cb19dd0c9e184805e80fb01f411a8dcd096a01f411a8dcd064e01f411a8e4a864f01f411a83271bc6017c4228047081e0eac04f86e70dca1b8439987190eee2eac68780611f7208c482e84f1233a0f2438883b2864f01f411a8327108a017c20783ab07922eac68780611f7208c404f86df0dca47dc736872b0b3a39341cd8d5505163d4422f8eb711d645ac1f981f90f710e6e4228bab1f7208c427880470a860e6c42e4543975614ac2a1930907e617822a1c663203238fa193c07d046a150c6aa828b108a01f402383ab1ea20f8c22f813507e62174079916b0a56185419390d710be49d22a1c84500be103c1d5803d1756343c83b8fb904610ebe57b8e9a8287097c6e6407d875e050c03e44b59ef2017a1d7c07d25ea017a0a1c05f1ef236c203ec3ab00fa08c40a18e0b00be103c1e583af0fb9050e4228423096a050c5bd8fb919dd050e2ac805f081e0f2c01f850d0a862a542ce809d0fba1b7c73687650285150e783805e8a1b435c7dc407d884601f425ac6b11c1101f6023805f081e01f46778db109e2018404f86e70dca1b848fb87330e321ddc82e83c90e2220541d9c90106a20ea60af864904a901f6976805f875601f40c1805e86bb15642c6424782be192412c4245910e12347b841f39ebe19a4549407d80fa08541d941918cd203da07dc4e3096901f607d807d0322320c0f980fb196e0f3c07d840f1eda39c41228775196209ac2868cba832303ec641819100fa03ec1ae81f30752167465b8c95048e32ea1d4c0fb0a860d7621183ab0751064607d8191179d0c9e19392210c8901f607d8cb7108a0d7437983cf03e615642b580fb081e0e2c5908b1d1906325403e859d19761c8c8ef855d19621d9c33191e68e470f3c207838b0aba1dda379c35d01f631440f980971ee21174443847b089a10241d58531079e156411880fb0ad2087c1fc864d15661e4465846d9956632c21aec6f301f631440f983ab046203ec5918fb883e71c8c0f980fb06ba314200cc0192215157601d875d0c4614443b641198aba04622adc55b1da107ce36c80fb197203ec1e7855303e632c442283ab0462103c1c590731906417c88746d987561b64118479b8aa6499a36cc0fb0db24a2c37946d98de6138c11b80fb0db232e20f1c1e321d11e460b88dd48f1310244a2475b97a608dc62a4755881e1bb43b3877726e91d361258a7320e51d2e2cb8a0c876f17e41db4749889a0e8a39fcf250b1d15b61c5856c848f14341238cb0876703ec65b414389c20f2c2078d1309c6342c33181430b190ebe6888fbb09c639020a1c53707660ebc00384670286057c26e44bd8e5612f22b6c6c70eca15b225ec4bd0ad10016370872700091cb627890a08e4703ec65c4721818a4002389c17120b11c460f582532316023a135c59d04d51c1e36f888a8e07093c7c2470189c61eb2379c0fb179d1b163798229234d03ee36280fb07961b3a362c09907561b1407d83c9079e1bfe4438c408d8b182c02f46b3910a33ba2bbd1df1b8d15d62bb8ce286b7144c49b40fb842603ec1ad80990756017c2ba82211b9915d611085748c170f8c9c181c51cc115d605f8e09108a21cc6f1916f05ca0fbc388870f0e9a1bc43bd83011eda477c6878bab1c96393471f81710a0e02d48498129228d03ee07d82211aa9134612790d48147) (ReplayFast.packedGroup 6 0x3c042048f71075215a422d87f5033e1642091c8a303aa081200dc017050e09cc2ac90d70ad6006c06280df056a268c0e98541135240c44d5401b850e09cc7eb8051037a1fdc01940178036005a088c3991bf103b64cd82cd1339005e10a855921ae03b415c81111146060c0918ddf00a23c044378131002e41540788021018e3bec57987fd0fda159c2f383f90b89044602887d081db014407681f90402044415a827925c50446033811081db01448a781d1005a06d407692711fb10ae62ac90d70fc208543d982b88fc301448a787e090030da4947833f867e412a3f1d28f0b211f463e881d08247048c00dc29b0552085430a801a80ff266c4ce89b1133e0e8430d807e868f0d2c1a3859080370144102911103a200b400d87e301d9048e09188450ab20144098905501e2008401680c503a21ff40d787ff88f212341e047fda1ae46e41bb88cb03ab399c0ea47f98d86369c6f3859d09d22baa3fac5e71d991fb61d08a6314be29941af8a5c824721142ac90d70fda447c15c806724ea04460628475024648b408842b9819608544d6899b1352267c2ec82b905061cec42987a90f9a395c4d5854110b626bc34e93728fdb21142ac90d700a21f860e8802d036a1f823f5cff707811fa633185010d811f5e3eb8c128fc711fc13183c08fc33f9407647cb88220e42235cad9144103f607e87cb1d6211aa3ecd21b1fae0f023ebc3d11bb11f5608b80591fbd1f4e2298d2c81f703ec8ef45e198262f742f08bfe8f9f2f740a48c3885db0bbc8e682ec8f93156476d89648f7f05cc33684dc8f73338469690d11b8d1ec64e389cb07a24db23d5c34b21011e9e36f8d030fb638ba1d4c409075215a23d1d0f10dbd1e7e0a6909c8f2344146704701882a00dc1e887008eab01641924723941a1a3c5074285829a0a1200fc8e907aa005400f8fd48e3b0fdc47b471380b20c62388c16709c64192381cf4701651bce0f58ede8db746648ef46c589e2167421646b38ee24662355c161083e139c93786498e2e1c5438587d88c8b39c432246358782119c31a879d0dea191611490e48c770f741e04635882a059427584ca8c2b019c9a745b78b6e425a302c16525d5180e1aa899e8bc308a42f045e98d5638722f0c35109e245b22e6ce39125638ba2e5d24d1b8d16c631c8a348b4f167420a84e90fb643b2040c4e3010245822c7c15b0fed15b6208841519f11576114854385ca150a2adc0b521263d9c0ad8f9c8aaf1394774454b827642aa1aec5010ab224ec331835d03ce2b7c11f40fb8eee242c07d454386024a543a3453f8b76032229dd2691921147601f872489433a4c25045118ace0fe439e42cb85963312262c453199107c620d805d03e10d0e1a187db00063d62234c3811375118e552859088a313cc31a84b88857228c89743a99dba0fe423142558a2617a2123c35909e6063a0f8c161098904fe09f805f042a370209fc221027e3de40f8423b8d8a45a209fc23b0792221c11d83c9027e017c1d58a911a0637e401f806100be2e4c5ca85591f72011c6c7809d0dce1b7c37186e50e6639b437c87190e56091c71c821f1bbe0ea412a8d468753114c17442479b1e0184123835909e6063c38883a884ab3adc0f582548477017c1d58d03047610ac09f805f186600dc2ac84090a623dc42b4844d013a18cc486442b80920f8c3c483a308ae11a211dc13f00be15ac1d58df9007e14546a3823b18660f9c02d809d117a28247db86df0dc6113422881ed0a3e1d9417987d30f46215c8a483b50226105c2338e2f0946129c27c860e8477017c09f8df90a2a351c09a80451a0601845c98b95013215641d58fb91b1e22f4226821f1bbe144471c8edb076608ec215451189e618e492a4469881215642398a7b21ae4c24314901309610ece76d809708d1095676d809700be0eac1d9835109ce0954113858f127602e40f1927b1a8911a62c7893b017249ec0f1442d813e1b9c37287330e320d6412c8f23031d091e6c784f306b2091c0c7440f8b7616b423243cb8e8206da1c3c0c709610d9630f86a70c990cae3ff882904a62042137c6a7210104b67d7812c836f4cdc2c7413f827e06dc687421787f20cac32641b78442314409fc13f042e0d840db8cb70096101c8cf90b71d524b241e54217827e09bc11c81b71d3602dc00a8cb7080e42dc21d8217070d09be09f81b7196e09bc10e83651e56464c14a83cba35e193c7268de31ae23b221b2c21d1bc638246208d55079a034a137d31b114a44ca0dbc05f1c6904fe1e5826f044207c47ae8b1f07561014239813f139e087c2ac90d7012e103c2b483f9190632545e78c8b18e60f3402d803b085a3b6c321850308d206dc28e853f0662216c756911f0d8210ac331844d204a32c2198c1b700a2025c1b2901503a216c406d80df066111a63018cb109ce254a216c6330e7a3d3465d87d309e61b6a215c1590661103e0288559261207343149167018e110c0ac80f4827f156486b80970a96018405a8ec7027d0f2e11083ca879f0fe432643cb83e229f420284732422273c64a8c61179e3c646394361842632da137caad00be086c65441f180be32a20ebc4730b9a4c1203dc2a90e82217a02fc05f06c200dc03d826f013501ee42281d706c20f3c207805f03e223dc03d86df2302443c3b291df229214dc6888e4b175e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd9423582ef073104460c2854107821f6424182e081d30e040ae8aa9133e0d546b3404d809a03a400b8f7f008e0a3c0438067078204ec0ae847f134212144d489ad134e268c2138110851f01340ccc067008e3d4a080caa9051e369a026c0e9042a15640268ead05b6184c1528122809b15ac10a80170cf203a4215855921ae06640cb836906ee1f1c4f88fd7009a1aa419f404d8ad619e421581971dae156486f88dd08fa0374080804c88fb15642b48409030643e44d8899b133a0bec07ec4d501f9066600b815b0ad6085400b867901d210ac780855908fa190c2b3819903560d1c25889f121ee163c12a44b18ab218f407480170ace15ac10a86790856435c89d84730962170c2ad419983321a9c28087c70b22089c55487b888fb15ac10a80170cf203a4215855921ae27c428386c3254e16242458366885705744d48ed9085626b45548c0f1ace3704696859f0dba1ef43a7852281d34d1c00b815b096603a410a85590b1606bc0d386910d522b3c2c8856708fa1b4a2c5c507096703a431e8679002e08542ac815d13e22604259861302460b7416782d5135e266c4cf883f05ee0bb44ce44b3935a1fdc3218f010ab2265c2598aa9049e20e4354816913324444567833b0ace08fc12a87028967303c6b381171a5903a69a380e886bb2b0c56082fb15b503a600b815b01d103f66f08c131bb2322c5b88b6d1da633a2074c0fd042a005c03f85590ad2102486b81af034e0da41bb89f103020d7416383c9134e03a44d842c79e2e1f6207ec215002e141c03fc5590ad2102409f815d130226b44f8807f132e03f44d382c7134212cc24993868967269c4d886b90cc603a625980e8858f01dc2138c3280ff19e40e081c30c26447c1de807f10b6223207ec679058e162c4d0848d090212644d189a526e610fc07e458b89c201dc60e8bcf1f1e2fb22c4c6bf0d8619944a744d58fae377a06cc0d91bbd11f604b83f90ab2446c78090d708fa162c10b447d8c8627c42e28507088a110c2524461821200ca22dc3471605116622c8a771496093452a445988b209441278a4488b329041298a4e87732bac1dc8af10d3a2b521b2ce0d188a38e41e8836487731a5c34a868f15a50ea6350868915c10e8633e869515ad0d7e6f3835f06cb3564706851519750d7e15c832d9c1a0f44622428f8742297453282f914bd09be4e986b713a107564ce89af13620d7c4cf4185878e12041e1416d86960b12076ca010cf62812075c0ed1bcd039623080f081c7180491f40c79b3238e200bc615002d00b66ef8de11bce169c6744017802e156486b82151666031c15582a905360d1c01680eb01c63dc40ac8801035a47040728591044e24a40ea832d0a2211aa07fc9f713f21a0c4fe40e58ab20d1c14d828f21ae19ac07f856907e23bb2016c215018e15641a386130536005c028911103a200b40c2880111fa03943ff81ac81b713c495240c7842a2ccc00b855921ae05b4063828f050e036c0718fd702b2037407f81d3959e20d42c840ff90aa0d940d640dd8ad20fd400e40c7842a2ccc2ac8051030a04c41de80c710b603fc88640c78ab208540288b33077a005c0c28af303a6435c098816d018e03743e3823f209609bc1ae86691e9a15a41f8887f0342123413c8ddf1b4e1f5c6f3859d13fd09be3e3844d15e609bc1dc83a8877b0a740da812303a10ee60378f54875306b457982b511963a840f280d907921f5c00d87cf0f6201dc4c3426f889a068413782791bbe1f5c06c41d583aa379a063c051030a2bcc10a8b330ab2435c098818302da3c04079910d0042009c063812305aa0a74750883520960e642b3858904dd0e662f882790b8a377c6d3865f1bce16744f78a1714320d7c4fb41e58572377a0eacc451c1a32ec01d872482db085459980170ab2435c0b6828f050e03ac0718159032a06040ea8367094a08fc307904b0cbe00c486f8eec83ab486c8eb84d5159d060605a8f6682db08545998185026208540ea816d08fa0d9c07f416d83aa061400b819315e608542ac818102da05c41ae81e5067f2b3c19ac23f0b21079606e81d30ab2435c26a866906ce3d3415a81b70ad209e417083f51bbe369c3eb8de7066a16741dd89fe8303005c0ea80dd042a06140c9819515e615640f288a30246060440c806d06690796028855921ae3c040e882e1036a222411f845920961fd40f241d5842a005c0c280510ab203cc88680c5018e048c14e82dd03aa08fc0c09243209507560c98195227607541dc84a483ab2bcc2ac90d7042a3c042c681d5210207960f282791bbd0ae665485cd1bf107960f2827993be21c417c82fd13b907963fc8de083ab1b0c32f8f80830b056400b40ff90b6444477d40178c2a005a074c0d9195222f46fc40d98db222f45598e008037320c6d885cb19c1005e00d8559068e005c143828f04e6435c10a8f0101d2061406380d90b8a069407f8b890ad1061600b855900360d1c10a80e9030a075409881a483ab0aac2ac90d703ca0cfa0c2c559050e0a3c00e83f50ad204c407fc1a7034a1ad41b287e281d3085400d86130ab20d1c42f8017051e09cc86b8f01027e03a406380d90b8a26044ca866b0b220cec4cf8aa9030a359a074c7c70fee26a44cb8995003a0eec1de89a1134a03fc73189a301d2260403b8c330bc2303a0e9c55921ae) (ReplayFast.packedGroup 6 0x18c2b48409002e01fc09f8221042a087c6ee82ef0792435c023802f04f2070419d818085df156417786650d7e1aec2c8849d068202440e0827885df08542ac90d7008e087c017827903823d2a136d0152009060636184e11c2a327c6f7856d0fb9018e00b8215043e04fc6ee80631c2a0bf46dc406383a601fc0e28063008e0da41bb850702760dd47974065802e04fc5c3837706d2011c7848f6080c704fc00b821f1bba07340e9806304f20bbc35f86bb09320992031c1d30ba2071403f8047079202340488f4b00ca018c2c48665093a1aea03fc21f042a074c00b813f0ab201fc30981c1009a048c6ee82dd06ba1aea03fc017042e087c10a822103a604fc2ac835f073215a4204889707ce37741368181125e445c501807f2222278419680b305f60c1c4f541818ab2225c86b8377030109b600b83e7042e04fc2ac802f13d637bc1368e15193e30a45c28e1d19f615b41c8812e8733005c10b8221027e147c298928d1bdd0d7e09f8017042a085c1af85590ad210241cc43a1842e0e661f3836593e6272c4ff82531b710d7e00b8217043e04fc29881cd07ce3774132835d85de09e219dc49f0c223cba159c06101663b1c04b8047053e0acc082810b03723cba17ec5e91b09024e049835305fa2b6c425867f15b90cd62ce8e1483a708840e9432b8ab214320e9c32b03a61e24155c13f002e0aaa196c01920a90cae00b813f0a620aaa17ec35306b90b862fe86290b8a111422184a6859b111c0dd42bb993e37bc4558d3c83a7005c2ac81d305760f9c2048568858f13bc70a42bb8442005c09f88870557087c147ce27193e38746f7892b1bb90a0e2498f7084cb280c4f08a0513e6185c3408264842f0f244438a9081db03b450141d3827e005c28f85311c2a30a470e84291bdd073e5018a0113fe1a3c71341bb821e11da0d2c897067d038e02380db80ce0f7476240c7818e036c27284f31b1901be14d829d008e019c46483f501c60f740374017843e005a074c0e9034a1a5c34e8a1c834b27e434789fa834712b497f419f9e2e0efc06c419b9d7e4b0c79d869f143d06664d889a70d32267a0b4c32d1c7104ae27284ef1b7d044627887a481d7266c41f89ae804f03ac013410181ea04044fb86991431040635083a1075103d64fa8a0d0d16284a075c0e1143619fc50c40e18d361a2450f40d99fae1faa013c7231421005e1108027002e019c02383dd038a0232037c12b00ce038c023808f078206ec0879274805f0bbc19f4027805e156400b852f0a62085478081bf039a073c2b2856313e205640ad90f901c206740c981a1112e1f1c01380d91fc60954075889721ae00cc788806f047e232c23140d9901a202417d8830804f135401383fd04aa036422680f301d700841c3862903a5009e26a911b004e03cc226887f01b103862ac801721f2158c0e682790ab23c0400b852f0a6227c42b2802f02b605642b181cf039a071410a8ddf1b4e13541958fe304aa036422688fd070e18a49498de70b3a03264fb865b1431013630982d5024500be2ac80170a6208540e281bf039a073c2b2856313e243e4017858f1fc604040268f11006601b40db899b133a0eec16684d5134101362ac90d708920424064916706ce0a7c15581690c524d0c19a402f9e02005c29785590aca27c410a802f01c22a5c3fb8fe304aa0134231806d1125013601780170a5e03845538215152e07140e685631e0215642b289f121f201347f1825508c62a9419d8835033625f407540e1805e156400b90f90ac6073c0e6821501c2008407a9055092e09e407e40e1842a005c0e281cd0ac615644f890f9005e01342ac90d7026206bc0d280f1091a0d1c088404d87020402017c0cb0ab2005c87c8563039a071433c899b1362265c4ce82bb0baa0a0c17d861b005d005e070801700ce011c0e08f52802f0384023804d002e08540cc82010346067c78d815c83470e0440091b8833f156487c89ad133e067c34e8697105a26bc01889b0833f4cac6f34199833203820cbc99f135e1a1c4d940e1802e056c07040ff81fe068c34e868b143d038607082150c26067c3c081968347285c3438a1a832f03842ac821513e2184c09182cf009a065c75289ad133e26bc4cd899d0d3a406a0cfc01702b6085402680e1032e3a940cf846b05de180c0ea419f9bce267c4d881c105fa266a0cbc85b06ce121c78b40fd9bbe369c6f3859d01d3286450b869313ed03860268017042a03a407080fd1dae065c0d182d71002399207ec01702b6038410a8017009a03a407e81ab093a2aa44cf89ad135e1a746e840fd81c2085400b804d01d227c42ac8103027a0a3a070c01702b6038400b804d01fa20e434885671302266c4d787f7211e0fe43e68f4d10a6176c4d140fd81c2085400b804d01d2060c2ac856908120b1c3e381a709f626b40cf80fd042e0d7a163c0e9068e066c1be82d902a60d92147d0d7068e0ad4163848906cd038600b815b01c1085e2ce82b8833f369c6e88c0f1b82320c6968dc7007216c2070c215002e01340748559035e06941a3828f01c216440cf8215002e013407484fb0ace085c7f1428f8ab215a42048215002e01340748183051e2a2c1b2846b05de0752147c0170ab215a420483f113e2085402680e9034a0d1c0d7818321ae3c0400c91110222123424084990896)) (q (ReplayFast.packedGroup 6 0x88410f8093039a038c00b8de9004e06120f1ccad04be341a0e9c05f1c4d07361108093043e005c07181cd0a6210242b4912708d606160c28e26839b0a3c074818580be38e207ec59d0b2e373a071c169051e038c02f82b881c7377c02f8ddc812708848228017043e024c07182151bd20d340138dd11c8638e47278d13188a10442cd80590475038e3078aa70b5e14bc10a80e3152e3a942a2911103c5024e822809281c7038c14083dd0b5e39648bd4093842a087c0e681c10c26024c07e8af304f1024e00b82150c2619d442d816903be01c40c28092839b085400b8243043e07340e980e91ba238e47278d130b3608b44ed41d3842a005c307911103a605a404980f58cea19bc14d85ad0491024e307809301e905a6141888681eb183c6f3827902d2099424f82eb0359024e04980f483a7120c24c83c08127074c049812a839b147c29881cd01d205a405d86c91c1907360e6852f0a62087c00b8249053619d414d82df0fe62bcc0d682790932135413241e3878e121c1e1402787fe068401341d789f2488a06fc46d01bd03860eb80e1142e1a1450d41d79426283c3418a0c83ab18b487c41d38d2a0ea20e7c601061d0196152806483870f8c16041b78a061e0a09fc04105d1048e0288a80803f007c7c4411f8bf23a12043c4f91e9101fe27b84f480cb0abc15b406385620ab411f8392809b093c4eb402f93ca443424789ed0d421a244fe401982b620b200bc13f002e018c2ac802f0032085403286a900fe0154298858d046a4c8428d804d23c101fe03f8019027e005c031802f00ca1aa410a86470ab23b6c86b93090b1a146c04380471f72194c1bd4087802e006409f8063005e01943548559159e16342a393090442435c76d8215042e013419882fc80ff006409f801700c600bc03286a9042a15640d24065827e005c031802f0032191c0328235044201fc09f801700c600bc1108065046a047a032c0650032088410a813f002e018c0178217036e021c0328559042a184c09f801700c6006409182cf005e191c31e82ed042e0f9c5948ddc836f184c45186a505ba216c73381dd0b25021e7b88887264212343608663038501960328087039e1e240db41cf827e005c031802f042a00640e782210c8e1fa40ac8aa91b71021e0e78019042a04fc00b8063005e18cc10b83a106ca3dc4043848d20e1073e0e7813f002e018c01780190442191c11a81b700ff01fc91c41b7827e005c11081b6839f04fc00b8215042e0e841418364836f018c017811f8c66385470e8def193e037601f8a34803308840e7813f002e08540e980dd03a6085409f801700c600bc2ac801903f2087c0db81810b8d006609f801700c600bc032821503a6011c713811f043e1564288801883a7085409f8017042e38546148e271b72327c163859d230210c20e7c221055604fc00b888707924c840e1ce151c3a327c3e58d3c830316bc2dc864c821f0d2405b40fb808e183c441911105be0222043c88707923dc42268e1501f63872032c017027e018c2b1802e80c721145bf402f802e1564017806300ca198c44b930921be087c10a833f128e13e43e440658ab20194043856880cb021c10a806500c600bc08780611f76075c93282a10705043e0318017042a156410f8a970795021e0328063005e08540438fbb111d021e2b283f500ca011c0318017042a156444b9103043e46e400c406580ca15642b48017042e018c09f85310a5e0f9c0434065802e10241f38217027e019206fc1711e4d021e55381ce80c700bc58b813f002e00bc1108215010e018c06ec0611f76389c64f8db91b0a0b1c19a842c810f08542ac8063002e04fc713808703f206dc2a380e90b5e0a02043c13f002e15640438569042a389c03183f5008e006430780e8810f00bc00b813f0ab2435c984866922ce1f0c294852f010e14c428f82ba810f156404a840d04a902161188d8080ff089c6ee8c9f0a3a37ba032c215043e389c6ee8db9066a18e45714063802e018c1f38f712642091424984950442087c2c7815b26c626044d3899f05e2062c0ea406380c6005c10b813f0ab2019410a81c30382184c0e783bd10b501960318017042e04fc90781ce80c7005c09f8217042a0d92017c017027e15640e98221043e01fc0318569081200bc44b80850656447c0328e15193e38746f783c91f3502162ac81d300c615a4017889721ae0fd403f8047043e08541108017067e1abc08780dd037249d40428087223e00cc08580c5145d03762ac8569112e0fd4023821501ba445c00cd111003103762ac82150ad2225c19f86af0d5a435c1fa8047043e0ddc09d8f09003206f406e82cd094a037c18b4019803207440f181b5036d043e01781d30ab208540318569112e0cfc35786ad043e435c1fa807f008e01940fc81b924ea447c737810f0951019610f821500ca445c4978e8e805f074c2ac90d700fe00bc76d8181056649d20c0c1d30ab2018c2b48409002e060451983c900fe00bc195806121ae0fd486f8047043e0854110813f05f61aec361865f090209b406e82fd050e0bba17ecc9f25c237ba136c0190be209b217dc5590ad2435c1fa90df090e183430884990f92197c136801915160bbe39083b2830301fc017855921ae011c8d8402f827e005c10f81d31bba01fc177802f0cca4bba017c1d30ab2) (ReplayFast.packedGroup 6 0x38fc12b926d196e393412c80d91aa909661b887cb0792141c13542579c6a38fc2088283085e1dd43b8877d0f761ccc3bb872707aa2dcc29b85812232119c0c182f504f2132c2648227066e096412b90890ea2234c32c861d1f410a0e6dd8e348503017c64f4279a232465c3f7426ba55a09aa138c4e3141903661ea85072016117c0988f1707e612ac76d861101b109b697e8f791a09018e03185c50abe197c1fc81a50d7d091692588a9048909ae2ca911922aa11bc31f424580da44645b98efb08f211fc28b82450651093620591e307ae26e48fe80950499097e1f18e61038a252a12ac0c71419093603383c10393019c23f8109039242b2037c06707c60f0423a846f077e01bc22e847f0abe42b422d927480df0f8c1df8f1723c621741f9806f08b60362122c3f908f21ae431382e1072906161218aba81f710248fe83c526bd00b601784e901f6085400b802c81f70914506402f805e38bc01780190cf2031c28580170e963902017c0fb005e06146ef83330f1a39b47e74185844600bc07d80190cf2142c10c801704aa097c32b84ed049a06141ac80fd18fd093612f841d0cae13b42cc824c84cb028474886de849b31fc865824c84bf005c6e28223195a097684b86e50e324a6a12ac4ed0cf236b46fe859906b2195c0c2424d8f2e49f207ece91264d03ee00c802f1b1d03d6893866f0c520e5206ec0171b3900be017859d09d2006433c850b141900be00c86790a1600bc2748a0c805f006433c850b005e13a400b859701ba025c07a80fb190e35ac20682231b4e0e041aa863915aa0cbc0cd85dd079d03ee2cb80a5043203ec109875a81f713a420891130eee242c10d8333191903d62cb80f481bb165c07d8c8719ca35ac0b2822301ba369a07dc59701f6165c10c821b18aa32340b280dd81ba496207dc21b18ed03d664c821b1b6900be27480190cf2005c285802f0cae165c5778de9065e03d41dc402f882213a400c8017005e03f407d803f0343104427490a081f736d411b80fb184103f600b8e0b005a08dc00b8d9d007e104483b83d1188500be00b802e81bb1e3c199402f9c16425c36f87db1a21006601780191bee03741108ca681bb087c6f0801722e238ca00cc02f002e037400c824d01fa3784115854281fb088465a4019802e006401780dd1bc2093412a80fd0b2e13bc00b8de101fa088420981a1190103f66e58cb5046e2cac07e4255a2ba38142778639097239a43c6424d813e1b843bb8a851c810376017822301ba32c20d0c389046e2f342a983d1230d0376017801701ba16740d0803f0b3a027437386e10e661eec3bb8e410826154c11585e3218906868ae84ef22ca34d40a689ac81bb03742a980dd082600bc10c91351b5d037601780170432372a017c1a1071203740fc802e847f0e240fcc599083a09c20ecc0050f6900be01781f9047e04ac0ec80dd003236dc20e86570aa641043cb87b5099a25cc2c1423f83f2076401780dd0cae006433c8017046e08646ef83e715222b941a28de9065e2b1a0fcc1d901ba195c00c806d03f204ac2a98f1e83f301b432b8679002e492433a8a1a83b300bc0ec80171952086c01641d983420e2406e803f245106860178df88107165c27486570b0900be017808301ba13a40ec90c4805f020c27480dd083a195c00c8679002e00bc33a91d102de1fbc2cb805f04d61ddc3be87a10d46375c1118005191d04961ee8d4e805f00bc06e4083824a020c06e85970cae006433c8017044206845e1823f143506861109306824b087c04180dd0442085463d83d10b2e4af43bb890b0666369a041c1f90342037420e84e90b2e03ec10a8da701ba006433c8017010619d48e8816f2182303a041c59709d2195c5778125049a2d8c09d8499091a12045168af515ce020c57441258b2e13a432b8aef06661cac557877b22c6049438f423f8cea47440b790c083f3006406e841d09d2165c07d821503f2301a0d0c1a1047e0372126cb630792456211fc03f0b2e13a420e90a0834303742cb84e9083a006407d81a103f308dc6d841a18432301a07dc0372141037607d80dd0032005c10f841109d207e427484110b3a06841108cb883f316746ed83530442326421787770efa1b8439988f71116097461086f31a71068601f90a081bb03ec00c81a1002e382c0fc8da701ba088464340dd8c7203720fcc1f90477084c65c41f9846e104427481e5125630520f2d1812225068600b82111b9d06165778de915a105a60028776803319e400c40fd987a35441e880d281f7005c71b40e38c724502017c597242d00b607e802d1b81009e2298d4a8033088401382150032011c11a8f1b01c5009e00c8027005e005c197823b004e00640178017065e03fa017c56310d603ea016c5991c6d006610a80270032087c2b19321002e090c19781f9005e1a4407081a1003600b44d680fd057100be07f85dd10d6220c307864d009a04f4312802f1b4d006610a8017004e0cbc10f8019110e05a412280e107aa061200cc32f03f20064348823f03c907e61218dd103f238e211fc0e101fa06844d6423b81c206844d789ad0d0626ca0fcc1f9047648aa0f1ce1903c637f211dc59b03f333047248d191c221c0462541cd89062442026c9c5039a213402641cd93ee09344ed40e39ba2389c02f8093995e342412f8dfe804f))) (q (q (ReplayFast.packedGroup 6 0x17c12189db045208ac67f408f8056009c00c8fbb1a0600ac1108027003232a41108fbb000a05ba015cdcd00563df401380db0b3a00ac047802701b600ac2ce92fd00be328467e841509de45940e38d3e811f21cc04740db9c2e00ac305802b04da32aa047c6790c9e378c31c8a18805738d41228dcd1c6a009c2ce80470056017c6f8902907ba036c7018b6303d610442748cf1085e1df439991a0805732dc57e8e35004e023c35890290b3a00aa047c05f0b3a33f420a912b1e0900ae01f8aed09d238fa013c1070c16009c083802b2192074a013c027020e010c0158fbb2192053c0478017081a3884121813b030a070c6758ce707de33ca09dc13b00be075c58841c3999a034c8bb837119d106161938cfa82771b3402f8dab1a4e034c8bb83711b4d049602f8e24820f00ac013808f020e08d47dd902900be005c7168ca51bea06c468041078056017c0838125004d041e013802b011e211408383e3081201241d285270746140409d90031ebe198431e86b90d7e18441b48f091f05041e013902900560a04013802b00be023c00b8fbb020e070c0c281d78b3638920e1c05f19d633fc3a9910e830b43843bb86e1030a41f4103418580be425c6f94107804e00ac02f808f002e3eec083800519f5023e015808f004d04968148db8821b0dac1b182b4820f0ce46f9408f80be47ca015c02b1c6a088c00b808f1bbd024e1e0838508c1023e864808e805737046548093004e00ac11a9029002e3eec083888b0dbe39c408681248057024c7f880272052024c00b8fbb00563ddc092402ba0523eec0b790291f76340c0158e1482df005c0f141259bfa05bc6f540939b86009c7dd8093195638ec0028d04820f352c69d8cc9005634ca049c02709f618bc8148fbb012638f4331822506e21fa474a860d0c662e5c083833f071e0d1c3df89bd090e3c840928c4f193a14ec1d6412591161b9439584bb08a637ea083c3fb03ae157a049cd49004e041c0498dc0820f011427d902902760f8c7a8845f0f5e0e9c1f9810703860e3c1244093804e1f0c27d862f205204ec7dd80930cc608941b8814d10ee21ec07281730abe0cfa049c0931c35041e02282d305ba40f2072c28d01c9009e1668221004d023e70a83ef1c6d01f62cd8e0a800b08b42108553000a1f143768278804f0b3411a807d004e32ec1ee82cd002e353c00b8e0d1c9e06c4689407d804e0b340478c8300fa141c00b8125197232c42cd8c5109c60612047c2cd004e023c6d8807d1e3a0adc6e3408f859a009c03e8507002e049401382cd002e023c7058e010b3609c2047c3dd00ce04ec00b8f1d05d2166c0838d0b22e607ac023808e820f00fc2cd8413020d0ba672093811aad01f66548df907ba005c6a7803f0f4e026a013c2cd004e01f40b5c05f1bdd01f60b5807d1b7105ae0b5807d193d05ae00b875900fa00fc70e8e250b36041e27190a0804f0b3471c85070276041c17483710c8e1b0c35f860d004e324469990a90359009e6548dc1004e04ec00b81ad02d641d42dd847708ca128c1e492e8804f005c0138cf7249a384a174c15b05d232446998f0b11650ba60ad8ddf034e057c8c7926901a631720b7cdad0fbe33b2086cca91b823854013d0970dbe39c408688bd098a1f7c013410d86721f7c68141078a0e04ec08681071c5d043658c8b77021a400c22683c91179041e083814d0a95041e02285070276005c08382e9012e410c030840105da06b40b7816b24e90bb61b4819312ae02e2175c6f521c5041e0228507027621ec0d381af1f3a0da47979275008a041c9a242e985d232446f5834319d90ba66ef82e9189e45c468342e9a49a32a2170cb0b013d0b360318dcc858f12dc8f2878c8583010c81542bb80ce18ea15cce710f21053e0a7854a856f138c7c78d2c856704c40a681ae8563017c6dc42ab87a23c3200dc39700350a3e29b8eba850f044c141c4eb0c0906ee275828280e70a9c15280730801018e03181bb1c1106161168184837705d471f8e350822138c0dd8287051e2f7c66b83d1222641bc3bf8c530e360874940428f89c6366c0b2906518810a1e35881bb1c7e38d403783dd00ce366c0b2863485070c14862427980023a2a0ddce3f1c6a05d40dd8d0f0e2231020ddc1bb1c6a0916864806e837738fc71a806f09c632dc7c78f1d1aa9036625584a9088206ea040c41f04d5018e0318e3500df017c711406380de013c20580951c7e38d420883d51cc244742f5844d00c6366c72682452582343a031c06f07aa447473085eb009e102c04a8b971c6a38fc040926d1c9a141c12283d5223a39842f58457012a102c295806281030f5488e844d010101be65b8e3504f203641eb8067172e38fc141926d1b360f04233902f00de343a141c4e300921214506427981b238d45cb8e3f196e0f5c033827924da2eac72683c11e2e141c23a88cb0b2a18cc250809e84f3138c20891f5085d09ae01b871281b338d471f80d9082232dc6208d0f04b3027c02c87a281b338d406c8de305062e5c71f82590f8e366c0af8cb712021f0404f4259a496104412c926d196e3934620803722821eb431983c922323c5c23a929884b3104421787770dc2027c65b40d99c7e036465b8c411a1e095e01b875481b30a0c71f8e35082203646cd8cb7188223dc83786b30dbd03669258e35172e) (ReplayFast.packedGroup 6 0x6c64381f51901006e016801d001e0f4484b86e10eee15da007c00f00be108c0be802d02e2140400d86471b72005c845887f21f60fc40f382b88037003c0be802d003614040b8805f0846005c63e806d08e2422c26e83c70cce235a00dc02d0a02003c0b8805f084605f400b801d07a229cc45e86c9089a147c01884131b7a11c4430801a80630074016909707a21b2428f88bd089e175c22686df02fa051c007805f0846005c1c48a730d8e153400d8b5d0a9e36f200dc50102e24a7c0368471211621fc26e83c707e2199c0f38569025200c4252400f82fa00b400e801b0a02108c00b810707a2003c1b882b3059201c48bb8cc480e30f441c480592306425c36f8e710d8e01c46e7400f87a20e5c0078a951899003e0c18da70846005c08383d10712016400781470a2a425c36f86e107ee39c4363877705962da2007c423002e003c64342cba1e615c4870417d805a00740be842302ea006a0bec01d005a0f44280817d06e20acc58282c9a2ee31620bec01d084600b40ba82c900760f44165815b02fa1f4c1ce42c9805a108c00e8183072e032c642857516ca2d8438e42b99ede161c2b442ab802e32e2138c767213507ce2fe82c882fb105401d83d10ebe1d743bc92b30555020e1e88aff1b4100b6109802c80e315c4879402d803a0f44016807103e603e2038c2e9005b01c400e8a73005a020c0be827104320f4401d809b0dbe39b437386cb05720fa46f242b9a0de3672138c3d102fa41cc8c091df1c8105f620980248107392c1e8841320de366c037908b044e0f4428a8083117a11340be8d548107020c6f1402d80e200740168cb900be327c20983d104e231c417d911284e3104c1c49317057100b6038801d04e2017c5398c9f20e6492c036901d24920be401642fba4fe1dd217cc29d053e141c308862a84e30f4465e82f918ea08441388de285f3017c650913b03ea32ca038c01d07a203e465c801d07a203e400e8413071201c417bcfa70dd90ae689d8c7283af104c2cb90a0805b108c658802d197501c665c81d718a1007600e8071181d0ac602a90fd0a6611ec1d241bf8b2e0b32038c01d056201c400e8db080e3007403882b905d900ce0df8032840f0f541034185859a19e40c242ed87aa353a15cc423051b005c6e641d3a016055a038c01d1b9a08840388c8319c200dc20a80591f9205846b340718846074c00b807119c6095c64241d380e2074c47b82b90dbd074e25f8c4d02ce44143768e710e161dd445f916118b23fb421184df0599041e20a810680e329cc0388dc6803b00740e9828c803f39c400f428d80be30a2144c6e10e1622ea0e9c1d3003a0a220e1c55305ca0fac8904071838601c200fc165003e002a144c3d50dfd0a162718c38824b39c411991b7246104760b088b2803f15f4872401d8426074c00f811d024a29cc108801c848b219c122417da03a04f4142401d8ad6007414687c702be05f465b8d550512366a0bec3d5223211d45b991ed012e05f41548545260216fc7d1428d87aa446423a8b7323da15ac029845f074e145c146817d05521512146c3d516e615ac029845f074e145c75787ee851313c408b92ea84e3104c86740838fce32da00ec06d012e15ac89d901d2492422c1b98af307aa2dcc138815b1f3a00746f38de101062a12138c3d500a6117c74c83a6803b267c4ce829f05ee0be44cd89b10512007410a853f0ca105ce1ea828d11d10476109811c80e30f54474847109f63ce41df801500e23dbc2a283a50b720fc443f84d702e619c4954812911b10476092827107aa0472138c3d5110e08ec7b48d0e84773fec376412594e60494109823b042a32da11dc05f082608ec118906f0792221c711423ba0e6017c47b86df0dc21ddc5428e1d1c4e154c27190070a0e2082092c2ef11ee017c36f8e711ed233ea00fc1d3003e0bb4092823b11ee47b472086e10eee1b7c3b88270824b0bb409242ef84260a02176c1f3003d09c620884e30db5091620884e3099507ce02f9189084609c200fc1d30426007c12281f31972015401b805f00b21054712825507aa13ec4748f3900e23dbc1d28fc907e24a8a12ac3251c8107ce0f9801f006e01645398423002e017c12a8297864a38fa12ace230387070c1ea83be83e7108c00b836083870f5478b84fb08e23ce43df853d025207cc14b401f842629cc122825505da105402f82ef038609ac83783c9003e38a47f78d40803f392c204801e85df016402f8ca3197a10247f68c65022e3f7c00f42ed80b2105417480371f950ba621182b7802e32da146cf3900e23dba13cc3d5223a398420580951e72144c91a4271802e388a136ccff002e33f212acd9d0493108c00b8d9a803f392c5d7801f1c8109162118d11002e343a103d11903c701b423a84710e05003e209855303ae1bb4385876d001e45ba0ebc059046643ca0e9c2151c11070e278811712d60d3444586e305e61b7c738803d00b22ce403c82271e810616285825482df005c037414f8dea4b5a09dd0291b91041e2098ce4811f322c0a48cb08057005c7124027802e382200cc01900563dfc0474019811e00ac01390290031023e0158235011e00ac00b80270032041c1108fbb00be36ac66e8dbd18fa10542cb803f0bbd041e0478dc081b700f4398408f805608d40158017004e00647dd808f0b3a)) (q (ReplayFast.packedGroup 6 0x2bf489580f8821b043402f81111c4604bc00741118222049e084800f0846049a088c109001e48641e48cb7008604440339029011638fc0898165052104be30a8d54822344ac084410d9b360424007842315fa044408680f9079221140fd912d1c7e18549c08d5482230d84086c00f084600646b44109803e3822038c07106f20fc425a40fb803e33ba077c00f00ce007c81483dd23fe38147ed82871a71038e00f8db08153007c64a4093869226f2043c01f02d501c61bc8086803f108c00f8017001e024c05480e301de01c403080fb0d8a018a083c0191b3503ee0498423051a007a054c09300be038c0548423001e006400f80170ad6338c66b826d1a1a04ac1eb80670782119c0b180fa81df003c083855501dd041e02f810681c7003c81480e2820f02a4211800f003e005c2b58c53049a09b207dc24522c103be007828104be017c67d80a98846007c00b800f01c603bc0549029025502a600780e3049a3a0c0f580a901de08a474b40ef801e038c03383d7003e0f0423380930846006400b8d6901de3214817813a81df024c211800f0032007c00b8d690052038c46d853d00ce0f5c1e081790816398488e81cf089a144c08882c71b9100764de801c8127108c00f8017001e08dc687800f01c6019c1eb801f0782119c0498423002e01c481780ee80e3007c038824881df40a471f40e3803e108c0b740cd82c20632049c093001e0834054c423056e007a049c00f00923c6c177401f803e08d40074071801e108c025c9d50031007e037800f003e03ec054401f803e03ec007401f803e012c00780711ba63914095855522be3454041c77502ca1912038c04b003e01c421181be80e3012c0498071003f012c0498083003e367400782371efe019c1eb8d151c8a4d741e0401f801e3dfc00f80a98126366a00fc00f1efe003c11b804b1a1e13c4007806707ae3f6c0898e3f003e05949924083801e020c65c800f0106024c639804b001e020c11b8cb718a2003c9af844d202232c2049cf7d001d020e1eb8e61078a4472038c4230309012e814800e803b136c26e84ad095e0ac200dc0771301003e02f801b1852017c00d8e230442108c00b805f0036389402588870792003c00e805f0036038c64f404b8036003c00e805f0846323c00b8df30826166c10b9182803701c4110804b00364cec007801d0846005c5ed8bc7000a3082025c04b00e3006c620404b8096108c00b80830036003c60e404b803631042118017001e00740548423002e003c00e8bc7184200ce0ec804a8037006c04980710066003c00e884507aa343c20a80cd077e09e40958b151ce21dd48b08e3e819b003c00e801b006601c40498d0f07aa39841258423048649b40b98063045238fc72588b103f1024e007801d006601c46878415162a03343764071a676006a019c01b00e2013c036809707aa26e47309119021200ca038c0710126003c00e824b0846018c0958cb71c7e00dc0d040cd9ff632da041c04f010502a612582ec8127003c00e824b0036108c00b82ec81070f547f6806d012e024a038d1ed0037006c0078e0880370884007801d0036020c64b8cf1045201c2041c00f003a006c21180170106092c3208243192a104c4028faa8107092c3208cf3193201c602c823b21e5006e007801b1c11012e209859b021a2d0a00dc00f0846005c705801b001e0074038841307922dcc0258c9480e3003c00e841316863252025c537006e3aea00dc423002e003c03e801c801f006c620800f0036012c083807101de0f4402c8415234600ec1e8841500be167404180a9049e435483582f302be1de488380cd08e2375472640a980b2105437580ab1ce21dd48838d9b030e02a2025c00f020e006c02580ef882a0f4409588b88097003c083801b00e2017c7118423172e13ec3b19151089a0e5c238812f1c961efc1b38bab02523b94252814b009603bc07880c505a60ad2097c76322a22e945d48cb708a604ba095c24b0846167403141078036003c211824b0d6101c600d81071881006e038805f003630a2086c3c916d62dca00dc2210846005c038801b1885036e1a980da803701c45e7801b00e2043414281692189043601f859b0826038c1e4828f1e7101c6083822100e2108c1554107801e0f441c48b4480e3003c02f8423002e01c40838e2480e3003c038810707a223dc01d86df1ce21b8c179810d2556134459c410d8846005c688407180e204ac01d83d10846005c086412b87a2038c007410d9d6a3902083c3d101c7104c5a140718846003c125806d002e42ea016c771005900c686190b0805b1094803401b801e310410a8c0f001f00b46e68221005a003c00e8c830036108c0ba83d11ace4b44670401b8846005c1e88d671d6641ba007c02d001e006c0188c85005a374400e8397084600ba018c02d0846003c6e8801b025600741cb803103ca108c20a8411061500c600e802d0846003c6e8801b072e00ba00dc02d190600b40078dd1003a0f4428a84ef003634b427d8031029a269a018cdd10c62369a00dc4ef003a00b421180170036041c0f2401b803a0f4428a802d0076006c0188d30803700b400e803b09f605c400d8da7253e017c5398131248205340d4810d06c60dac7fa81e7006243ec6de403189de075a00dc4ef01c5003e00e802d02fa003c211801707a2) (ReplayFast.packedGroup 6 0x124465b412989fe0f241b28f1723222eac5d384711d4e32dc3df819f025222ac7f384a90a3e0d7a1b1c367042e0c641b4851506ca366c238836311160fc437292e7258e1c640af91ab1c990da61b38217063232dc203836306ca0da480b8d8686d33c646cd43679aaa0c647358e3e86cb0f34711436389ee452a1afc2d322210d76282843b080e31821adc167248d0c6618c8c40867f029419f80f8868313dc866833f87920cda18cc3191c110cbe1e48fae865745e47ef8eff201d0c66195832f067e0d0418c4347883e05942738a9b20a10c6618c931b1a410c6669f803f0836017451f83191a990d06197832b06820cfa19bc4f71dde0fc41f9833686830d041a2d31b1b350d0644586e50e560d049198a3f1c3d0d0602e8e73147e38fa19fc231065e0cac19f807d11161b7c7388e790452042219fc32f014a03e4195912c867703bc96e807c865f0cbc10b43398c2212aa19bc05d083639c43b2903b1cf2057c113873e86634c6c639432f946232da196c16524c50cae6208e09065e0cb41958331263640a401f8229013a1b7c7388e3f20a2366a198d029249a3722196c32f0662307c1ec8bcf080e0cd46008bef065a3bbc61d4335880e14148a543318662450c64b433187b640a48a1931b18c632cc1968c74865f0cac083801907ba40a40d081e703ca07e4196d1e51e610cae10b920b188101ee984807b05890bc631682f107290ca600a80210f3e3f5a193cfad14d9053e33184fd029d0c966c18fc11a390c5e36f830f883e39c43b880ad099a089c32a904a86171be47e9430789fa0d6a182c159133d0c0e13e87390cb90bf64e089b504a626ea0f8c2e503e1053e1d6910907f61dac0a784da832315840c840cd82c20a2438b80cc85f73de40c242f983d61cba177d24d01f50bb637a80ac80c72254031401f89ce007a158c60105610496210812480c7092c03142e987f64cd206fc4ad01bd019614e806485972ab400b42c9851e11ca163d07f002d0b068f88016857339dc00b413f88a604fa155d06701350a461c5842101363d3c36f8e710d8e15ec3f8428f880a005a146c243136d0a1e0ff86d703c9003e0079236850b003c5cc4283801e38ea140c00f1c6d09e60078dde84db003c656424f801e364a124c00f179509160078c6e8477003c6574231801e351a10dc00f1735085e0078e3483ff003c61a41fb801e385a0fcc00f1c6107d60078e3c83cf003c6c841e5801e35220ecc00f1b85075e0078dac839f003c65341bf801e36320ddc00f186106a60078c188343003c6fd4185801e37aa0bec00f1bed05e60078dfe82e7003c6fc416f801e35d20b5c00f1a6505a60078d448297003c6a5413b801e2fa2097c00f18b904ae0078d1e824f003c6944111801e37f2086c00f1c6504260078dc0820f003c61940fb801e38ba077c00f1b1d038e0078e3881bb003c70c40a9801e384a043c00f1a75020e0078c2480fb003c70a406f801e3272033c00f1701017e0078bfa8067003c6054031801e3242016c00f195100ae0078d02803f0e2484b802d0dbd003e018842300de005c0198cb9001e00ac68882370032367402f8e25003e382c84b86df20520f743b88e412232104427580a8806700c4211806f002e003c0158d1100be0b0471240318062019c0418033006201f401f80670846003c12580190b36104c3968230810700c403e803f00ce017c211800f049600642cd84130056335467d90290606342a03ec067006200ac00f8cef0066021a033c0310846003c03e8067046e00646b3805f1b7240a42b78dc680cf01f401880990056007c0078ce1152a0e6c1e48cfb255e00ac00790291a1600c42b78cd48063108c007803100ce4cfc211800f0106092c00c859b0062104c0158cd5233a017c3ba8cfb20523a4468540678846003c041824b0032166c209806718e613c402f919d193e1dd481483dd0ee232c488c80a988ce4982041c0310846003c054933f010502a600786bd00cd020e037802b00ce086c670406780563142018c00f0062019c054407d801e00c411b80e280cf0b04043403181f600ae007802b0c2a003c211802b00ce01f41ee8fdb022640a4041803100de005c72082831aad020e211800f01ba092c00c80310105037603e8031084601bc00b800f01ba00ac033902907ba3f6c08980ef09e2425c37287191fc23902077c07d0062108c0378017003e003c6da81ff01dd00ae02f803100550376018800f020e019c1ee8e7f084601bc00b80dd001d041e02f8031084601bc00b82151b79037600c8d6a80fb041c018842300de005c00780dd0212088c03e810d205239043558de4821b00c4211806f002e4bcc57f407d821201bc0838423002e007c03e85a2820f00c4211806f002e037410d8dce81bb0374018c031021a166c2d1403182220e24083810d00be003c6dc90290aa600c46e34111820e043400f800f1b62021c81481bb1c010436007810d0462019c08483dd1fb604d481481111b2a4e046904111821a007c6bc410d80de108c0078215003104260078423020e0064037822118e5041e10a806e8057108c015806e81bb108c155806e81070374037c12700de041c0079029021204ac71f808322bd041e0848423001e092c08341099b9a0434084800f08462bf46878109001e0444814924d1c7d0446084800f0846)))) (q (q (q (ReplayFast.packedGroup 6 0x6207cc7711ce24adc05dc54d068d023e03880a5011e02ec6f7808f01f2085c282843b07e610f41e480a500e202ec094cc1d148623da07cc08f2636085a05dc0f9079242cc896408f80e2023c05d81490252051436f832f1bdd051647b8c1e825301c405281448177023c03880a501f202ec548814f067e4c9a05dc071011e28fc19d408f80e2052404780bb083604a20a7c3651855023e052808f01f1052607b807125be05240b7830903090526052912d01f1051654880f91c1104a66bd8e0304d6307a05dcd731bda020460b408fa12e1b7c738808f0fb630ea047d105079a387a038c07101ee01440478129034a141498d919f0c5e02ec1ec84711e2e0b1c75387bf13ce0ca411240bb811e04a40d2850500e203dc98d919f028a0b1c1e4821f029202ec01d8c948177467c98d8505058e0f240a48c9f0a0a0b1c1e484050ab2467c098832f0322053c36a90d503d602ec2b48f4d0e7a44320a4cbc3178a2f24197814f05ca1d1c1808bd4828b03dc0948317034901c60478129034a141407b919f146e481c21e8211139e0fd403881d50c9e32fc6f182e50c722b245658a710d361a845668ac5090e064c26c408f861e04a40d280f7233e023c64b8c9318f6087c0a48c88811f03dc1878129034a141498d919f062e10148a5821f011e15646408bc31b4e051463e4317a33e32da187c129034a141498d80f7233e04c48f891b506de10ec1f98c9719662f446508de3028b107c1728167028a1c3438787690de20c9c87141a5802e085a094c31706460c5c0948319061e35dc6358d5f04460692187c31704420c6418b8017080a04a463d8c9302ca139c1878715065a4b2464d4319842a0c5e0948e08834b05246b6412982520c8c0948361196e025418b8407014a03dc27b8ea9034a378c18c8bb9065615746d1432b9bc607c471143199ad20c1e2f98318834b198c0d283068633193c1c08dd106aa3a7218bc317043a09e40ec81e702c20b948ba870f0de208a487341a5919e24141fd81a4862f03dc18b9367080e3aa46088c011bc6058411482e50e520cf40564317820e40a410e827903f607c40f34129862e088418b8017080a04a4052817b25921bf46398017080a15640b087fb072a0ba429b8cb1083e24cc377876914da327a18bcd9b196e0c5c71f82131bc605246e64317996e084c18b84071d5203da18bc21d01f609e435581d8825304a400b83170426088c5188319002e0294518822302f6084c1958de1068206dc0f88c26868330346f0835102c211a2195c559002e101404a83950b7e088c10992c90ab2005c202839505d20d5409683d906c50c665fe8bf302922fd218bc12906ee2f3a096c2c709c205941878ef68253085c0948a3117fe28c407b8213014a05ec61d8c1102c21aac20f84e71bc619240a89263267a140c6244129842e04a45e88c7507ca05846428cb3164a139c20f87db0c921e34123818f252e32fc1a686330a061654195805d194104a610b8bcf25be03de094801706ea04b418b8d371cd603da18bc12d1c0103de09480f7025a005c202855909ee3bbc8a583c907ca305c5f28faf0dbe0c5c5fb934911162f1a18bc129002e04b420280f71dde0f9427b914b182e017420d932917c903de0968129002e03dc9088be481ef04b40948017080a156407b831726361414163914b07920c6460b431781ee04b4094834118362fdc0b2831711150d0607b812d0252005c1f28d7902520b1c096888b0dbe0da470040f7825a04a400b80f726360cdc5e340f7825a04a400b80f706820f941ec8c1681ef04b409480170ab2106c02e834107920f9407b8c1b17ee19547e8816509ce28921a0c2b9025104b6094812d06470dd400b412d8252005c0968505058104b60968d4d06820c8c096841f04d63482191c12d0252005c1ae812d1a9a04b41a08129002e101419186fd083e00ec1c48017220a059c37686f112161c2c3ae871906b60d9c59b8d1d16764b943b6839f01860de630c929686cf107c01d816720d6441437787690dda1d742b58f97217d0d6e1e483cd2666347469392631a850c8e20f812d068204a42ac8017080a084c62b893302ca139c37786f10ed21e6426686550b1a14dc53686fd18b504b61b38129002e10141918505066e0b1c8a583c9193e15640964323868204a400b837906f60c8c1e483d906b6360a191c2c709c20c8c6ca437b8ab20f34096437982520d0415c835f87921bea1a0c12906820d7c1bc803f002e101427b8eef06f6452c1f28be71f9a2f8a1bcc129002e101427b8eef07ca3b0c5df435f868204a41af837906f7005c202855926361414163914b07922ad45f343798252005c98d8337177d0d7e1a0812906be0de41bd431789ce0c5a1bdcbeb17c6139c0b28317212d0de60948377a422005a1afc34106be0d045f6435f8252005c1f290b518c10d061af81290682005c2828da9058d0d061af8129002e10142ac931b0a0a0cdc8a582c706822f221afc129002e0d7c1bac4f705810da62708165061d0d9e0948da9002e10142ac82c709c2114c455888b0a3e12f4372435f8252005c1af82b907920f941ec8c27204e2fe21b1d3610a8e0aa4162435f8252156415c8341879204b2094c1291c110cde2039022865f0d0419b83fb065d0c667d78706825335541b3821706320d8c09485150252) (ReplayFast.packedGroup 6 0x75a000c00b00ea012c98d800d01f205940668f5d1b6a1dbc27380810186000438a878d22f23f7c0c8818e801b4c6c00680ad26363d7400280f6801b12fc041800d0016012c3b7809f089a1b7c1f080c31a7100360068f5d07ca002c0b2809f05c21b7c8f28df2801b08b481686ed0e161c9c2a98209001a3fe207ccd1b1eba357a066c04b1a4a28ec1f040ad80963482041c0ad006e0aac04140ad819a06ec041816703fe154c119804b0276108405686f52642474c0d440cd824a020c21080f9184e0f6406690b30b6e2ff2092d24d019b033407c80831eba307c60d8c1707b204948598bf6824b06dc611811d8cae10840b284ed01021334000903481f303e40668f5d183903e607c811d0dda1b8484b8a7d183904768108082819b012c5f640838106002c01b805904a902a60258d568103033404d404b823a0494040804b015229f46bc40a9872e020420280a90096050c8a540a98016012c08e80a91b3903de0138d7c815302a408e80f700962fe4025800b04d2300a07bc0f70102421c08e804b025a050e2708f8f1af104b6851808081ef02041f280f707c2113421e84e1218d03de005811d0096367404080f7071604740258125080a4b4c0968d7725f6222a096c51f115504960258d9a81ef147c08e804b01ee22ac6b940f780960474040840301ee4b4c6c140f78096047444586df001604946c440cd8dbe030e738823320a103062fb83b68103002c1408081009603ba040c88b0dbe39c4210823323b9012e040800b00960a0205dc00b0501020604090b28097012c054d0671115029e2028eee811f002c71240858016373a040c3df004e36a41e4804b007a0f646f782911c15012e025931b010a020460e4085810a29f4025c1070102012c0b94085810a02040ff804b0341021698d8c408107002c6214081836202041cb802726360a02040c397004e310a039c283227207ea02fc6e9109d000e115820b00061c92029c037083a3eac04e80111cf5002e013800b006b464c0d2400f935a0c7c50c400b804e002c92d80ef001e00d400b800b004e014c0ec81fb02c211c4459828903ca1c5c805824707e24b1c0fa4053806a3de40078108806b002c013925b0069013e69786d7182100d60778053056e009c795840b043a074c04a800b004e102c28980a5009e01cc795821d04f2055c01a862080a7002c814807d004e0f8c15b80170836017401389b926520792007c0270016496c077800f004e002c92d8017050a05841848289116607ec376871703ca0f54474902908e23ce4029845f2016015c0ff8537074e0fc405388f70a3e4b1c37386df0dca07d411781b31cda1cac27992e522ea12e4066818f0186030431b82c305cd003e013800b24b6003c92d80ee801f009c401800b005a02542058513001e4bdc22f87c3201609e420590fd006b07c4033400f804e083400b8525050d002e013800f07be002c01a82b91b2d00d6005805f004e003c7ae8035014a05ec013800f1eba017c04c815502ce2164005808106860c92040c3e1210e3d740e482ba806b107c0b387db1e8a1b7c4458be28017003c013840307be10d42708f9500be026414a8f5d014a05ec0aa800b006a020447b86e50e321cac0b084b9161a28e2040c11d17d500d608e8d528017009c3b7800b089a1b7c77980350135017e02f8027001e0f7c15c8d9a80bf009c00782951eba0f7c052817b004e100c7ca90b5086a05840aa84e11472017c62f8a591799017e20f805f025a020449987d50de2319c3cc868b24f902065ea8bbf0d164bc202fcbd10faa318a005ce710ee202ec005400f81de03ec007805f002e02040ff405f801e005c18481fb004e0f8c9ae82ba801f005c013800f005a102c80581e7004e149413c801703e207ea007c00f00be03bc03a8017050e009a02fc12f048a1f540e7400f804e020c1ea80850492017c0dd911d089a3ff43c68e6d001d0216013824d056d020e04281bb02764c540414085804e0adc79e844d011e04ac0429315037d023e047900f000e4022047c169230a02a2038c41f26f6474a013c08f004e2ee40a4402782863804038825701ee009c0a48505011e0f6416389230286307a0a4c1730287023c0a18bb90349050e0388027011e050c1ec8505058e052402c803f052d052607b80270286023c1ec8505058e248c03880f9a49a30ea013c08f0292009c5dc8172804f05247008071011e052407c802707b24d6c6bc40f980e203e40a4808f01ee032c0d48bf718360f640b284e70ede40bc8f287150f1a063c0c68191a52e0b0c2e98454829303e40478071034a0f645dc8191057238fc0ea841f04b205220eacc011876292484b419180e2023c0d28bb9007e064404d86df1ce2441471f8d95007e026c36f8e71220a39b410c88811bc1064604781a500e22ee407c819118762ff40db8161051230fc38b9259043237820c8d24d00e1050e17780708253266c42489ae81f3023c30a80f6811f03e46f78071028603e4047855905720f24094414f91ee307207cc08f002e262c047801706ea053c0478071028e050c15c83c9032203e470e419197f22d2c7698d8281f30e2407c414f811e01c40a783c90571053e2ac8ab482870ddc04740f981f24c9a047c143011e01c46f88f791b65050e04780710286388a0a4cdc9182209ac6b44145a636)) (q (ReplayFast.packedGroup 6 0x1b8c0c3830a82cb05cc052810700562bf4051802c814b05cc03a80a504621c2437d83c91d3e00ac89b80fa814b02940b9400180022a520b0c00119f905460008cf08293000466b414380022cb209dc00119a504b60008cce824f000466541258002330a08fc00119b104760008cc68237000466641198002334207cc00119d103de0008cf281bb000467c40d1800233ea066c0011a2902ee0008d10815f00045ee40ad800233ba055c0011a2d02560008b2e810b01640158085010102463928f2311c5020601582370212020401680950aa60164040800304f200ac055809f0dce1b7c3658e890022401c048817c815740a402c809f0dd202ac42781848157024401540a588a608c204ac0590102000c13c802b0222024610f8afc811f44dc086400380060444136809f007e1b7c736802b11c61c940af82272181000e00180fb083a1422001d02900060fbc0374085802e2bf40b9408180b21b4401540599ee2085a02ac1e709ce07e2015c001005500e601c808e809f0004689404b80023142013c0011a1d00360008cd480170004685400999c20006000821300aa013c004804b0a060242004c04b0102002c04280591e521bbc3b48ba5004e0bcc37680090842003492d8e0881230004203914b1c450216000804b26ce3102040c0091c7d013e0278059001608b401380091c8e13cc1ac916c809f012c00084f71d85002e00580910002012c0429367004e013c6e884f300b210840b08649182239f4697400b814a002c0138183009e012c04284f701220c1c000824302a23744279808100b10246000804b010a13dc013804f1ba213cc0c18407012a04641118da706aa0e0431c8ad51e9a19342ee908d0bde36e2047c11701a1013e042804b00024d9c048808f1b62012c7ae8027009e0002048c04b015602446e640ab9b9a0e240008059044602b46d34091836e36e2047c04b227a0f7c6d840858012371a040c23314a50026013800900b2059411684bf0016060c05280cc8013012c052800b0486009c0b284e700b210842a9823313b2140c6e888af0f2e1e7439386f5001101660408085009601640478027001600042038ea903e2379202cc08f0836024402c80272652002c6ab408f8016012c055808f036e392a055c02721a6002c72740918016310c02580910a060294005824b0486009c0009367045227642738e4081230294005824b04860244000804b2266092c0138183235e08a44eb821d0bfd0246005802721a6312a02ec4af0c4e0e52013c05d004e0004038c2211881009e013805501023732013c071004e3ca437a822d0496108400580a5048620142a98772804f00040258335004e002c000804b233e08846ad8e29262a3912040c213000101c624d800080bb01541a2804a80ab0884000c001010100a602a8ef2800b166492f4001800202441198421009610140008005097e00a427b92d324b6452c87580ab0dda1bbc179876918e6327c2108001179e2c740068c94800b00140008cb0801b1d741c5803b079a020c53690af10ae188c1ce850f022a047a002c553001a01743ea8071009600040028f5d18c1017602c855304661084025800102ce02bc37a91d3192a00048c98c72801b012c000800d02ca0cc402e400d8176012c00080dd26de00345e440dd846602ec06e8001001a329206ec421115e0bb43ce40bb8aa608cc210804b00020f640db92d5216603745e08bd502ca02ea06ec04b036e1084000805901561bc437a879923a631cc210804b000205943ea88af18ce3d7464d40bb915e02ec3ce40cd82f60a3205dc6f520a1020e1e6839e8053009c0418028804f009c0418213021102b621082330aa6213c1f682e5041d009e041800b050202ec0138389015902ee041824b028a041a056c42105ee3ca2041d349010502a63038847023502460058cb88107481c040c001196d01760008bce804f009c92d804b805200ce11082168053000401640278d9e001664a8001805200040258bed000a06c40134005800a3d740008c1c800b00040148027084200140e18033042209e2014c0370556009e0058001010602ec27b91f11c95000600580270502000421080270422070c13c4027a6360f94005804b004e00a4814861524ee35449ae8d228053009c98d800b1c4a0c246ce402780024b7c013802925a610140258d548053012c0148d4d005238041f2883d00ae108484b86df1ce2480a014c05d26de4c6c0258029023a348430a8d8480bb00049b7931b00960174014808125be3482040c42102ca3f4477a88ae805338346cf803f0101009e98d804b1eba34847ae925b07c21134025876f1a99003611982eb109d000600681b1000100360068001007e0e5c0138e2502fe373a006c615000206c41cb802701510006025800101224c6c0568f5d210e0f8422b800d147a34ac07c8b35005214b469740c39af20d6470640ad9b620036002800c8123012c048816b015a075a048c04b00c7071c11a81e4801b002c000800d021a0064814824f06120372006c00b009600340318405001600049698e0480c7002c707800b009600367ae8d56800312fc025800b0002006400680c302de04ac1278f5125f20f8c09a840900ae024403182f88187000402580c302d61dbc2268f7103c9030e0068001038e02b630a82fa801b00040258127038e) (ReplayFast.packedGroup 6 0x12c203835f1ddd0156015925b015a4c0c5dc80d0805300a4056809f0056024c025805500ae004498d83e50572029c01583e5057204b202bc09f0156024c025806f00561414160805702350156049804b0156049c06e8055011e004202ac02b2636049c04980548157024c025802b07b2027c01480ad00de14141638026813f002c014809f023602b4109804b0056000498d936f1f1e1394273811e813f002c014809f025a0544000802b07ca4c6c053804b080e02bc5d0878d1d220332053d2010291027e110804b001600a404f811d01fa046204fc2210096027c07b888b0dce1b7c36586410aa63cdc918409f800200ac1f2931b0442012c01e8453014d01560258055212d00a6005809f005200ac1ef8295089a02a405f8505058e02ac729812c817f02fc09d91f9023d02fe27290c7110e04b204fc09f005102be2708436813f027c054c0930095027e015809f2636000204fc44d013e052427390c70259027e015840307be027c29883a4814f00ac02f8125218e1394999811e813f0124000402980560f7c014409da6463d62037c00d0016480408d4001804e00ac00880bb0126012c000806f01a2213c37488f680df01bc1e98e7680df29a40564001804e002c015801d0126012c05d80a700020034037837f009d025692384c31dd1024e110802681031b7c3728e6d0e32407a03dc0bf268500460088c4080e3245c0328239087602dc8f484d30a3100460498bff00060854008806f010100460388bcf01262ffc001821500f629f460e8c0f080a027c00880810dbe30f404e81b7012a0f243648c2d0c66147c39b91ea8023027c37386cb0dbe3a240089231187102764438c1d01262ffc001807117a630f4999825d1895024e4c58106810301ec6078081188a024c4c58bfe8127310c1ac859913ed02064c5888e80f702bc16480970ab2101437e82c1016a4b2427b807b0ad2087c0404087807e028439286df044e39b448980b680df101448b405983de46a40544057811e058200ec01d00ae481c0134057805600763a6801d243e13fc0b88057012628da01ac03b079a3d5a00ec03502e200743a693891dc6487a00ec03502e213ec26e88e1095e26f43a680df00b20074158806f044208749c4921f02ea193c9448179039a11aa037c4fb11c212bc0b884dd01be26f402c82b107f64a7c3a6801d0b52068c0378569063a0c7c917815b00a204c4079802120d101be01a84fb02e21d349c48087243d0166539824b0546015a00ec1710a024a7c09e801d271240fc0029147119606ac02c91b30242015c8e3821102b501662448ff280af487c0b89389006a090200ec05700b204f401a845d08e211040b88501253e27c400e86610cce0ac429985c507e63b442bc8549053a3fd202cc05900af1d3402b82210b51015e7dd906900da015c09e8467006a05cc083809d04da01bc20c83cd208209c204ec03b013a1b7c371876505e61d7c03e816580760f3491e8f99076904f63a690690a0205c426e8667006a466c90f4035806a04f400b8164827b04f41f88a36827b41a400a802102e2494c0b5816709fe3b0c0029343027a069c0d6929d06d63b520b5c4fb02e2136423d92b102cf0b240b2d0530b51043e00289f0817f0dac0fe40b982ee493a052c67102ee043a04ac09f1d264a5a002ca51000a02e404a843907ca0f641e48203017e02945bc803f02ca1b8c04e4165854a0a64125820505460a9c3af87570a3e2c1c5a88b831f2609dc59f4143a1be0b2205fc505000a10ec05cc28f174d02960528337163d029658f8095049600142e085bd0b660a8c14c8ec3080e10e496486fd093219cc1c193610ab2192c2358bb2812b00142e082a510062d7c52381430472422c2a38b5f000a200c5238143047216f41518f130b260fcc9648672800b29cc152824b054609040028095123e0a9414c824b040a17042d98273087610142018e9b0a6a4442002c203054616f433b8b9d000a140c5d940058a0a00145398b59047e2d22002ca6f0a061414151829904960d641c1800516fa029412e8b26814b101c031c83b01fd00061e483df00010066031801881470a0402980fa811f0f3428a4087a51206aa042c3490589020696481810a8e0ba2031c23700550156372872b001a48cc0054003800609e4083802b00aa088c57e808080bf44fc7fe4055805a021c02f8107010a00ac57e817308be0214226818303ca0154863405f805a018c083802b010e2bf40b9808508be40a40f2828303f6017c44540878006019e10f827880c7041c015801715fa05cc031825f0059018e03381070056005c57e806302e5019e083808511161b8c37c86e50e5600f42268fd3096e061c45940038006041a020d24b00cd000e020808508be00ac11b8173267e0424001802a8083060c0438041005608dc17a82350449021e015933f0101000e0b98afd002e000a040c25f02e501060b98081005608c422980bf2012010408380871f0e1bec03686f71cda22fc0af80b9011e005c11c8174811f0f24047404188a62bf400b80a3008209b2043c1071d3e1bea040c56b02e60294083802b01022bf422680a3010e139c7fe81630f2625e43749097025d021e0528107005605cc57e80a302ca04bc0b4909720521ba4427808682cb029408381730ad6020422681650083010484b88b3218e))) (q (q (ReplayFast.packedGroup 6 0x4e409e84e5003a101401480310076429c22680a10262053415980e501e22a9c188897c81430284018408f80de00c404780a1801a053a047c0d7026202cc282801d14e60534159807b215637a407e90a5027901be07c806f0166101404792c90279024647b86e50e561b7c1bc91ea811f023c10f814e811f23dc372872b1d7901f687f91d1013d01b6018807d011e02ac1e6806c811f01f405580cb016600c40478f19012200ac06f407d803a03dc059807d080e489c01880d322ee155c0a78371027901f601880ab011e0212036c0311ef61d84395923300dd00c605b8203016500be10b802f00fa01b40288031002e01cc0968181023e05ec93d811a8067000c0774031806200b400b801981660064008801d014500c6110812102e64d4c03e802f806600b401881a5016600bc0778003006e016c03a83ab02e60f341f3809b117a1b7c371844d0eca0bcc3af885702ca0a0408984671d220dfc25180fb09f2038a018d321042d00be01780190022007410b8b2b2642028406e817d00a600c2050c01726420442017c397024200bc098839702422cac00e83ab002e1d6400c8011079a00ec02d8507043e09e40c283e70946119c1d887670dc202841f7826c830b006400883cd089a048459588bd005900be00e802f01c505260b08148814b3b2c9648119044208740c381851d8642d427b8499005211ac09e8d9f0bfe02920c3d2c90c9d02969b489e880030294000414384b60002004c009075e000203dc07b000101760a180008017002c02e4145801205120c2c00b05e103d600580f4830300245cf800081b3002c06c417f80120b320bdd0fb000105e6381800082ef00241aa4175801607ca0b8c275000105be004829282db00242bf416b8012255a0b3c0090fc9058e004910282c31824000410b8016042a0adc00b0b9105461648000829f00246d34149801224ba09ec0091ba104ee9a18000820b0414000412d9d8e0002093d03f000104968008000824300040048174823f002485c8000823b002c260411b80163c4208cc009235d04260058400816b02d400041079db6000207ec0091ba501ae035800080d301a400040f98012373207bc0091b8d037e0048d6481bb00240eb40d780122d9a068c00b01ad03360048d2c818308f400040b18162000205fc009070102ee0048382817300241be40b7801236c2059c009021102b60048224815700246dc40a780120812030c0610001027e05b8000813b02cc00040979d360002049c177000102460048c68810b0024641406d80da0002038c98913e601dc4e4406f8012359a032c009070217fc1824057800200240e89111036a0eba02ac00100d6077474d404f80120a7415483828083017c65f4029801600040b68085016d002601480091316007471f80090052262c0278e4b000201041c48071046e004401b922880830024014898b23263822014c215042d002600480ef0012010400b8029050101060048216805301540148207000100a6004856b0082092c5398057005203ea02ac00100de00261018008805300040388237002200dc2a9809c8027269c02a8980801301c40048013014e025c7048e3f01fa392a012c4e71c7d00260008013014e01c411b8011059610149648025001238945348dee8013000403882cb0012382c00682191bc900260008071059600940048d7922e208646b74009882e00a436f877100ca0024706406581fa01c2014c00100e208dc84b814e804b3874720841900e200947004013814e092c53984bf00523ec427b925b00ae23c49648b7b17762e2c0098b5680af019402b8217000201b40388237002200dc04d86df1cda024410c827880af0194014821500ad01960008fb1268240fc05c8065056a388c27b843d07923ec47048d9b000201c401484bf046e004401b809b117a1b7c371844d0eca0bcc42b81131c96004c91e86112329004e0008419046e004403883cd00b600dc04d88bd00261b2436f86e30dca175c3b282f30e5645f491e80c110ae3934287843f0aa211443c24029800200a4165821680e3000403882cb06c101c603882131962024c7d8836080e3084c0498071013e3284054c0a707b242ca04fc071013e024c8f884e11cee101420e83d92592408c1018ca518da323c2a9865702c60e2477c409f812632f429c8ca280e332e420b838b012632dc20291f113164b242708c731976154c0b1809e809f00041258a7304720e4c49a9093268601a41b9804e8053000449a806904720e4c053800500ca025c03880b9071a0fcc0fb8028814f00040f18274813f195c77c40978002019411c8935016e01a45584093842600b2043c2bd000101ce3e3800080830104000405f806e017a037d13900f9010602091390435015e03980008037268400d899680ab062c4cf404f83ee099a025ccb11b2a380470e93031a9900ae2038921003a2292014c00100ca08e449a802904ce005401187410ca500a67898000804f26344c482531305003604380008017025c000400982c622ba000c0a9005200ac7ae80ad0096013c013800101760154005892b043e03e2000c04b009e00ac2b580012636003402b837f0011015e015856b00024b7c014405586ea00aa025c02b0a06009c160936f000100a6014801d001a012c008802b147e00a2025c029023600ac92d80ad00aa) (ReplayFast.packedGroup 6 0x3f9405a867103d20a2c0288056808b01240478203013e01c2015c5fb000a021403e80b501823f94091848f08790036024801b000a19e400685fd000200ac042802900fa101405a80c11fca02b41459055023203a2015d2cd0091000606d84f700020372006c679001a03fc18a80be801b012400d8011000a19e4076846b02c202fc02780bb001a3f94022826e80230474008401b81ce03840558049000a080c33c802b00d217f4014807d018219cc02385bb081e03a408c816700f6003416b801b07b210cc95f406980560384055867908d604641ff404580ee034c4c9402b81c200ac02280ab0cf204240348155019901a606f8679009202ac08485fb01ce03840158045000a01f405a80c1056a0554034810d012e02740e581bd02b5037e16986790156042407380e1005601140aa810c8193037c064410d8cf20c8442580cc82130b6403d40e781c200ac02280ab009219e427b80fd0212269c03d82d901cd038601580490cf20c5418f80e109ee267c4d3868d0d3e26cc4d7806702210386015831f062a19e406d882c80c70124031843a805702ac0248679017e00ac06e864f09ee101406d80628057012433c80e1021a101c0158028821b038433c80ab017e01240ae8109005210140564109809213dc0cc40e18cf202ac05f80a102ba0332055c0490cf2141405580e102030374081810081c302ac00e867901c2036c18f80490a0a06bc53c849f087903860248203001202ac282801d0cf2040401484051c1102ae02480090a0a0074002867901c204241b5831501ea25f42fd813b015503d600e85fd01e9042607086790092058428280b901ba0b644be8103803a00a4202840701590386024801d0012080c07084e51c0103860248505003a064c0ce867902c20c4c05c82d900e60a7c06e820301c2129420785ed10c5038633c84770b7617b407040f5827601f2064c0c913a6094c4fd40df81921a5c33e89fc81bb47c432740658092080c33c808f060a019402c816c8017012404782030016027e1ac80591af5002e07481270092001433c89fb0cfa1a544fe89f50016134c219809d013e008400a817505be0b74038400186360c7c09380050bfa019c30f80010c9602d433685e70bca0ad407882db154503061a580c1013d036e8e587ab013d03364d9899f0d0226c2022c2230119004607a80450021031e00285fb05ba0154023406f8052002e005806f0875019e202800b00de0b02024c0a10092085a029c0df00a60372024c067009202cc33c80db019a031c00e824509e60d6408b89a7133e26040b0816e818f02cc00b80c681b7087c02488f70dca1cac00b8067016619e413c83530666267c05f801d135a16640864067805e028407e80b3042e005c03380c7839e09b42728599083a195c10f879b04f21edc3ca86a280cf085c00b802f014203f4059806701be04342cc822b043e036c13c4067809223dc372872b042e0ccc033404980920286110808c8093000c03086790092047c0814049805e042407e80c30cf2031c001812f018a222c3728f8f0e5605cc25b80a10092046c3a4410980060184084811f803a027409790a9018904260598679018e042413c835314ea030c05f4109843e085a063c0c3018d040e061850a81fb00740aa400f93ee003c34c8a0c81770a8415680ba81af023465b40d385ea01ec16c830d062a263c4c292c5132102de1018d788157080c4d98e0d1c02195c705409583ba022a03dc161017500d66ac8cbb1f26389a006c1610155002628291b50186141400e820300120b0471f8e2306ca016c20b800d1aaa3b9404a8034801b14141608bab000a02dc03d80d3001a378a004c0091316392a004c0c3003a262c5d48ba51c7e0d9420e8009113a034e0c180c300b2023c63980d3196232dc09c823f1975034e2828cb9058232da02cc059003a31ca054c1eb02264a0a02cc01d177236141e6930d0196007404788bd212e1b8c3af82f30dbe1d9473684bf1b0a016c42b874300b2059202ac0550115023600482168113000c021c11701f9002620380a91d56355410e80a90012378c10183351c120d940694009843a378c2038061014e010c04e812d216e0424081808d0056047c06b800902d60784068808881af089c48b80d70249047e090811f0111035e06b854317790236030809d080e010c081808d1d5605e2046c061013a010c10e90b702ae0654761404780c2029c08e8047011a0272085c1df05ba022a081c103021606e4044412f80060912095c01d130205244cf40a780c2025a046c08d1fd6004203ac0750281022e03a80a68023022c008408d811a0042044c089002104860998010823f0804008411d87ca004208dc3e3002103d609a801081870514008404980920042021c043002101160228010808f011c008406180c2004200fc41d003d01960c1806480f701ec0174031818600c2005c00b01e90446352878681170184045408d80c20232044c061011103f6017823081ef00bc0f240df805e05a206ec02f02950336017812e818b00bc09540b7a33e00ba055c2d5017502a620380a48143000c0f3408f80da02a40594085804203140bc400b80160002037c4cf09a6047404f406d816601bc203806d233e0292037c08500de01b603680cc80df01bc047801d01ed023e059806f011e101491380b30a0a)) (q (ReplayFast.packedGroup 6 0x3400483890026392c007841d17522e946cd9097209e017a009c003177238fa007c003000a05c42338bb901ae0034004841d01f2366c012909712d6007c37386df00ee1ccc3b881431415003670480078406000e000802f000e007400780190006004c050800d0475004e0448018801f001c00e8033000e00740778043005e001c00e8099001e00360aa800c801f0004071400d800a267c0038127003a00bc095898106da01d2003c217000e00340b9811b110d003600382170442005c061812f00060314127803d0035001e10b8221005a085c00b8020800b00341108013000e00140068221005a001400780b3001a005c0018053001e0014001804100be03ea020c005001a11342298f7102e5004e000800501c50036000800501c600340078183000a02340178154801b0034002800f0006260408b80f6801b003c002800301660d440178183020a01d430882d10251001e000800f000a000c0598351005e060c1a6812709f20554009807505a2184407540058002001c0078011000a05dc10e8051051601145dc8e43001a00dc10f80410136139c2268080808b003c0028177043a00ac0008007001e00140bb828b0022080c01b809b0dc60bcc3af803f0072383201fc0011c4d00e601b8a090106215c0548f34804f00041ec8e26801b0004007800502ee087465d4005800e0044965806d001a094c281834d000a18443618137001e0d4476180cb004e263c01c8049144500e6167804b1309009e0078351000e032c0c5803f059e283c02589e2801b001c0028137001e140c4c6818b141900160038011259601b41a68503255a3b0c002800f030600e40138045009a1b04085800d011601ac15781db010e12fc027805500ae062c4538a9880af003c0c188a7144d0156245849f1fe6135a027c00f069e0d441ab80cb04a2013c0c5805504a2003c1a7835106ae032c0e081c500ae09f452680d11451015e00087350e76234c3d4865d0bea15cc2d285a10a422afa02aca5b01a228aa027c001157a2ae40e0857306062ada026c007004e011401c8011259601b428186a5000e032c026800f1d860122026c1c1001e0d440268251149a012c52b404d95562984025c001057d011604a8010804f00e40038011259601b41a68503255a001400780450d82012c1a4803f0316013402a80b1009e009a02ac00f03120d3417e404f81a207847f2404d869a2aa2025c00f000e0044965806d0a063b0c1a6845900930c7c0c18158808b001c00892cb00da003c281834d008900e60038011259601b401c8095069a140c361800f008b00fc0c59145093e009a01fc9cd04a6283201cc0a700aa0d3496580a7009a01b2014c107033d001e0038503001e001c01480a1007200fc63086fb0792451201fc0a1001e060c00380290072080c84b86df0dc61b9473682f30df21cac01f8045009604fc007834d1a7a215c08980fd002501169008b41167a002c69e403fa596001a01cc2030a0647c47044031800a080c281811d008e16ac2da846504c100a6003811d2289001e0038029011a00ae0008cba805300041108cba800f0004014800f027a00ac72190970dca1cac37186f90dbe39b41a7835106ae00c46ac8001027a425c37186f905e600fc06784531156045c981803901aa001c05e85d900f209fc0f687350e0a2ee45c74031827e00040028b47008d00ae014800f000248046ac40298406003c0c18030801f003c00c80290002246a014c00f0032002409c82031c11008e0008e0c80330064050802c803300640078001003a005c0bf40198032003a010c0a30165006e13281be801f03bc00785030029003e000800f1b3d00560008d9e801f003c00a80b7087a3b0c02c8d951b3a31cc1e488bd089e425c36f8389200e31cc1e488bd1f6e175c0a38b530a9d00560078d9b087a3b0c05b8c7307923edc28f805d0c7a425c37182f3117a113402c8151036e4c341c38d8510ae044c091400f9b36003c00a8e77018a222c36f8e6d00c2173c04e40159cee0052007c00f023a00561108244801f003c08e811b02e5003e1e48515023a0312006c2a90536022a005c8f70dc61d7c02f8037089e02440414001809219e400085050016003c006831501b9003e002810306d603d2006c00b0cf20124000801b026200340a680e5154e14144be400d801619e4024816102c60004282801b0262002400e820301720b644be819300e602740108015004603cc06c847b098e3802005c01b00020124282867905660402000c0490cf20004202806f00c619e4000821f017d00060148049001a006c0028679000204640b0804f0176455c0848fe501e212340a9400180520124006801b0cf2002c000864f063e0144131808509ee066c249849f01e1002e00d800d005203a4249849f00ae0034024801b002202340748499015a002c00740298cf2183c0158029239e03a2014c679005200ae18680be8053012400d8011005619e43078029063603a2014c049080a19e40ac80650052065a015c049080a0292006c049216a0124006802b093a10f2015c01b0092003433c8109005601140428439087a10142478a8d0092006c008808f0cf2473c0e080c880af0214546404580fe0122015c67900920034084801b002200ac27b80671fe602b4063804500ae122c04984d880af031c2fd80050406) (q (ReplayFast.packedGroup 3 0x3c003402784420032007c00f0051000e0138002802300440014029a3e2000a012c031000500060008034801300240014023821e011c0014021815e000a00fc0011c8500762028002800b00140c7401b80022ec200cc0011769001e0038022802f00045db401389ee000a007c50300050036001800501ae003c1d5806d001a0f3402d8009006e366c5d48ba52606282484b800b1aaa22f40f681ef0dbe1b8c3b282f30ebe215c0b28039022a181c13d828b0f16378c3a282e305fd003e711800100060014087800d0012035c0078e4d1b360f645dc850326aa38fc01283f300be25ac014844d02260ce2007c00301ae) (ReplayFast.packedGroup 2 0x2000c00880248007000400b80228003009c006801d001e001c00480150056425c37287190002000c01f802100e6057c0024001804e001c004800d001e00ac84b86e30ebe0bcc36f87650032006c00a803b0756016c1e6885700163cd400081650226007c226803908ce004c81b4007801a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30455 : (runProg 6 (evenMask 217) (s30455,get4 s30455 0) p30455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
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
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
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
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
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
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h13 h14 h21 h38 h46 h52 h54 h72 h77 h82 h85 h86 h103 h108 h110 h116 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u45 := (R u46 (R u37 (R u13 Z2285 13) 37) 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have good : Claims4 f s30455 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3988 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z1029 82),(R (R Z4865 u8 8) u72 72),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R (R u101 Z1904 101) u103 103),(R Z6790 u54 54),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7759 u52 52) u116 116),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z167 u8 8),Z4226,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1330,(R Z5150 u14 14),Z1330,Z1330⟩,⟨(R u108 Z2254 108),Z6977,(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3268⟩,⟨⟨(R u91 Z541 91),Z4546,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1524 u14 14) u22 22),Z5994,(R (R Z1524 u14 14) u22 22),(R (R Z1524 u14 14) u22 22)⟩,⟨Z2471,Z7144,Z2471,Z2471⟩,Z3433⟩,⟨⟨(R Z776 u77 77),(R (R (R Z4733 u8 8) u14 14) u72 72),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1656,Z6572,Z1656,Z1656⟩,⟨Z2829,Z7453,Z2829,Z2829⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4023 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 (R u82 Z1140 82) 86),(R (R Z4903 u8 8) u72 72),(R u86 (R u82 Z1140 82) 86),(R u86 (R u82 Z1140 82) 86)⟩,⟨(R u37 Z1974 37),Z6846,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z3136 121),Z7789,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R (R (R (R Z272 u5 5) u14 14) u22 22) u38 38),Z4304,(R (R (R (R Z272 u5 5) u14 14) u22 22) u38 38),(R (R (R (R Z272 u5 5) u14 14) u22 22) u38 38)⟩,⟨(R u91 Z1382 91),(R (R Z5179 u14 14) u120 120),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2270 108),(R Z7006 u54 54),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3284⟩,⟨⟨Z592,Z4594,Z592,Z592⟩,⟨Z1549,(R (R Z6087 u52 52) u116 116),Z1549,Z1549⟩,⟨(R (R (R Z2563 u18 18) u52 52) u54 54),(R (R Z7198 u52 52) u116 116),(R (R (R Z2563 u18 18) u52 52) u54 54),(R (R (R Z2563 u18 18) u52 52) u54 54)⟩,Z3510⟩,⟨⟨Z819,(R (R (R Z4758 u8 8) u14 14) u72 72),Z819,Z819⟩,⟨(R Z1737 u38 38),(R Z6680 u54 54),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u57 Z2915 57),(R Z7486 u54 54),(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4078,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1196 u85 85),(R Z5074 u14 14),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2093 121),(R (R (R Z6878 u52 52) u54 54) u116 116),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z3193,(R (R Z7844 u52 52) u116 116),Z3193,Z3193⟩⟩,⟨⟨(R u13 (R u1 Z417 1) 13),Z4446,(R u13 (R u1 Z417 1) 13),(R u13 (R u1 Z417 1) 13)⟩,⟨(R u27 Z1399 27),(R Z5604 u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2388,Z7036,Z2388,Z2388⟩,(R Z3315 u120 120)⟩,⟨⟨Z612,Z4646,Z612,Z612⟩,⟨(R u91 Z1590 91),(R (R Z6219 u52 52) u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2639,Z7263,Z2639,Z2639⟩,Z3572⟩,⟨⟨(R u86 (R u82 Z920 82) 86),(R (R (R Z4780 u8 8) u72 72) u120 120),(R u86 (R u82 Z920 82) 86),(R u86 (R u82 Z920 82) 86)⟩,⟨(R Z1813 u103 103),Z6716,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u121 Z2943 121),(R (R Z7663 u52 52) u116 116),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4142 u14 14),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1229 86),(R (R Z5123 u14 14) u120 120),(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨(R u108 Z2159 108),(R (R Z6913 u52 52) u116 116),(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3240⟩,⟨⟨Z496,Z4502,Z496,Z496⟩,⟨Z1446,Z5752,Z1446,Z1446⟩,⟨Z2435,(R (R Z7114 u52 52) u116 116),Z2435,Z2435⟩,Z3373⟩,⟨⟨(R u13 Z726 13),(R Z4694 u120 120),(R u13 Z726 13),(R u13 Z726 13)⟩,⟨Z1631,(R Z6481 u54 54),Z1631,Z1631⟩,⟨(R u101 Z2740 101),Z7425,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3637⟩,⟨⟨(R u91 Z973 91),(R (R Z4828 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1857,Z6747,Z1857,Z1857⟩,⟨(R u121 Z2975 121),(R (R Z7723 u52 52) u116 116),(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3998 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R Z4876 u8 8) u72 72),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u101 Z1937 101),Z6820,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R (R Z7763 u52 52) u54 54) u116 116),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R Z188 u72 72),Z4246,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u82 Z1348 82),(R Z5159 u14 14),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u108 Z2258 108),Z6982,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3272⟩,⟨⟨(R u91 Z554 91),Z4554,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u86 Z1535 86),(R (R Z6016 u52 52) u116 116),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2481,Z7151,Z2481,Z2481⟩,Z3441⟩,⟨⟨Z787,(R (R Z4740 u8 8) u72 72),Z787,Z787⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6590 u54 54),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2847,Z7459,Z2847,Z2847⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4034 u8 8) u72 72) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 Z1151 21),Z4966,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z2032 u38 38),(R (R Z6852 u52 52) u116 116),(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u121 Z3143 121),(R Z7794 u54 54),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4382,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1387 91),(R Z5184 u14 14),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2274 108),(R (R Z7012 u52 52) u116 116),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3294⟩,⟨⟨(R u108 Z598 108),Z4610,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1559 27),Z6102,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u82 Z2574 82),Z7230,(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3522⟩,⟨⟨Z826,(R (R (R Z4762 u8 8) u14 14) u72 72),Z826,Z826⟩,⟨Z1763,(R (R (R Z6691 u52 52) u54 54) u116 116),Z1763,Z1763⟩,⟨(R u57 Z2929 57),(R Z7640 u54 54),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4094,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1200 u85 85),(R Z5081 u14 14),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u121 Z2109 121),(R Z6882 u54 54),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z3202,Z7848,Z3202,Z3202⟩⟩,⟨⟨(R Z455 u77 77),Z4458,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u27 Z1403 27),Z5691,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2403 u45 45),Z7045,(R Z2403 u45 45),(R Z2403 u45 45)⟩,Z3322⟩,⟨⟨(R (R u13 (R Z644 u5 5) 13) u45 45),(R Z4660 u120 120),(R (R u13 (R Z644 u5 5) 13) u45 45),(R (R u13 (R Z644 u5 5) 13) u45 45)⟩,⟨(R u91 Z1597 91),Z6310,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2645 u116 116),(R Z7269 u54 54),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3599⟩,⟨⟨(R u82 Z925 82),(R (R Z4788 u8 8) u72 72),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1818,Z6722,Z1818,Z1818⟩,⟨(R u57 Z2947 57),(R Z7679 u54 54),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4156 u14 14),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1254,(R Z5131 u14 14),Z1254,Z1254⟩,⟨(R Z2193 u44 44),Z6934,(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3251⟩,⟨⟨Z501,Z4514,Z501,Z501⟩,⟨(R u21 (R u13 Z1467 13) 21),(R Z5834 u120 120),(R u21 (R u13 Z1467 13) 21),(R u21 (R u13 Z1467 13) 21)⟩,⟨Z2443,(R (R Z7124 u52 52) u116 116),Z2443,Z2443⟩,Z3380⟩,⟨⟨Z742,Z4708,Z742,Z742⟩,⟨Z1642,Z6487,Z1642,Z1642⟩,⟨(R Z2800 u120 120),(R Z7431 u54 54),(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3645⟩,⟨⟨(R u91 Z982 91),(R (R Z4838 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1880 37),Z6756,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2979 121),(R Z7730 u54 54),(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4006 u8 8) u72 72),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u86 (R u82 Z1132 82) 86),(R (R Z4887 u8 8) u72 72),(R u86 (R u82 Z1132 82) 86),(R u86 (R u82 Z1132 82) 86)⟩,⟨(R u37 Z1960 37),(R Z6826 u54 54),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u108 Z3097 108),Z7768,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R Z192 u72 72),Z4262,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1356,(R Z5165 u14 14),Z1356,Z1356⟩,⟨(R u108 Z2262 108),Z6993,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3276⟩,⟨⟨Z560,Z4570,Z560,Z560⟩,⟨Z1539,Z6030,Z1539,Z1539⟩,⟨(R u57 Z2493 57),(R (R Z7168 u52 52) u116 116),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3447⟩,⟨⟨(R (R Z803 u8 8) u14 14),(R (R Z4749 u8 8) u72 72),(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6600,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R Z2856 u103 103) u120 120),(R Z7465 u54 54),(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4042 u8 8) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 Z1162 21),(R Z5064 u14 14),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6858,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨Z3155,(R Z7809 u54 54),Z3155,Z3155⟩⟩,⟨⟨Z343,(R Z4407 u120 120),Z343,Z343⟩,⟨(R u91 Z1391 91),(R Z5190 u14 14),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2325 u77 77) u110 110),(R (R Z7027 u52 52) u116 116),(R (R Z2325 u77 77) u110 110),(R (R Z2325 u77 77) u110 110)⟩,Z3302⟩,⟨⟨(R u108 Z604 108),Z4620,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u27 Z1566 27),Z6174,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u82 Z2586 82),Z7236,(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3546⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z4766 u8 8) u14 14) u72 72),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1787,(R (R Z6697 u52 52) u116 116),Z1787,Z1787⟩,⟨(R u121 Z2933 121),(R (R Z7648 u52 52) u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3787⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4110,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1210,(R Z5106 u14 14),Z1210,Z1210⟩,⟨(R u46 Z2134 46),(R (R Z6897 u52 52) u116 116),(R u46 Z2134 46),(R u46 Z2134 46)⟩,(R Z3209 u110 110)⟩,⟨⟨(R Z481 u14 14),Z4468,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u91 Z1423 91),(R Z5734 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2414,Z7051,Z2414,Z2414⟩,Z3339⟩,⟨⟨Z714,Z4668,Z714,Z714⟩,⟨Z1620,(R (R Z6334 u52 52) u116 116),Z1620,Z1620⟩,⟨(R u37 Z2714 37),Z7285,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3614⟩,⟨⟨(R u82 Z933 82),(R (R Z4796 u8 8) u72 72),(R u82 Z933 82),(R u82 Z933 82)⟩,⟨Z1831,(R Z6728 u54 54),Z1831,Z1831⟩,⟨(R u57 Z2951 57),(R (R Z7684 u52 52) u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4178 u14 14),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5136 u14 14),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2201 108),Z6941,(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3259⟩,⟨⟨Z508,Z4526,Z508,Z508⟩,⟨(R (R Z1498 u77 77) u85 85),Z5850,(R (R Z1498 u77 77) u85 85),(R (R Z1498 u77 77) u85 85)⟩,⟨(R u46 Z2450 46),(R Z7134 u54 54),(R u46 Z2450 46),(R u46 Z2450 46)⟩,Z3386⟩,⟨⟨Z759,(R Z4716 u120 120),Z759,Z759⟩,⟨Z1648,(R (R Z6519 u52 52) u116 116),Z1648,Z1648⟩,⟨Z2810,(R Z7441 u54 54),Z2810,Z2810⟩,Z3666⟩,⟨⟨(R (R Z1011 u18 18) u52 52),(R (R Z4847 u8 8) u72 72),(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨(R u101 Z1891 101),Z6762,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2998,(R Z7738 u54 54),Z2998,Z2998⟩,Z3891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4014 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1136 86),(R (R (R Z4899 u8 8) u72 72) u120 120),(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨(R u37 Z1970 37),Z6840,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z3110 57),Z7774,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z247,Z4280,Z247,Z247⟩,⟨(R u91 Z1378 91),(R (R Z5174 u14 14) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2266 108),Z6999,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3280⟩,⟨⟨Z582,Z4584,Z582,Z582⟩,⟨(R u86 Z1543 86),Z6072,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u121 Z2525 121),Z7172,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3472⟩,⟨⟨Z810,(R (R (R Z4754 u8 8) u14 14) u72 72),Z810,Z810⟩,⟨Z1726,(R Z6619 u54 54),Z1726,Z1726⟩,⟨Z2868,Z7482,Z2868,Z2868⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4050 u14 14),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1184,(R (R Z5069 u14 14) u120 120),Z1184,Z1184⟩,⟨(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R Z6874 u52 52) u116 116),(R (R (R Z2060 u72 72) u103 103) u120 120),(R (R (R Z2060 u72 72) u103 103) u120 120)⟩,⟨(R u46 Z3174 46),(R (R Z7814 u52 52) u116 116),(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨(R Z352 u103 103),Z4430,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u27 Z1395 27),Z5567,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u46 (R (R (R Z2353 u14 14) u38 38) u45 45) 46),(R (R Z7032 u52 52) u116 116),(R u46 (R (R (R Z2353 u14 14) u38 38) u45 45) 46),(R u46 (R (R (R Z2353 u14 14) u38 38) u45 45) 46)⟩,(R Z3311 u120 120)⟩,⟨⟨Z608,(R Z4636 u120 120),Z608,Z608⟩,⟨(R u91 Z1580 91),Z6198,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2606,Z7255,Z2606,Z2606⟩,Z3566⟩,⟨⟨(R u86 (R u82 Z910 82) 86),(R (R Z4772 u8 8) u72 72),(R u86 (R u82 Z910 82) 86),(R u86 (R u82 Z910 82) 86)⟩,⟨Z1799,(R Z6702 u54 54),Z1799,Z1799⟩,⟨(R u121 Z2939 121),(R (R Z7656 u52 52) u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4122 u14 14),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1225 u8 8) u22 22),(R Z5113 u14 14),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u108 Z2147 108),Z6905,(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3233⟩,⟨⟨Z488,Z4482,Z488,Z488⟩,⟨(R u91 Z1427 91),(R Z5747 u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2430 u103 103),Z7081,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3353⟩,⟨⟨(R (R Z721 u77 77) u110 110),(R Z4680 u120 120),(R (R Z721 u77 77) u110 110),(R (R Z721 u77 77) u110 110)⟩,⟨Z1626,Z6342,Z1626,Z1626⟩,⟨(R u101 Z2729 101),(R (R Z7289 u52 52) u116 116),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3620⟩,⟨⟨(R u27 Z954 27),(R (R Z4819 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u108 Z1849 108),Z6733,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u57 Z2955 57),(R (R Z7693 u52 52) u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z3866⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4210,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5145 u14 14),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2250 108),Z6945,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3264⟩,⟨⟨(R u27 Z515 27),(R Z4538 u120 120),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1504,Z5919,Z1504,Z1504⟩,⟨(R u108 Z2467 108),Z7140,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3415⟩,⟨⟨(R Z771 u77 77),Z4726,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1652,(R (R Z6554 u52 52) u116 116),Z1652,Z1652⟩,⟨Z2817,(R (R Z7449 u52 52) u116 116),Z2817,Z2817⟩,Z3691⟩,⟨⟨(R u82 Z1018 82),(R (R Z4856 u8 8) u72 72),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u101 Z1899 101),Z6784,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7744 u52 52) u116 116),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩,(R (R (R Z3980 u8 8) u14 14) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3994 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1032,(R (R Z4866 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u101 Z1932 101),Z6791,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z3052,(R Z7760 u54 54),Z3052,Z3052⟩⟩,⟨⟨Z176,Z4234,Z176,Z176⟩,⟨(R Z1331 u18 18),(R (R Z5153 u14 14) u120 120),(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R u108 Z2255 108),(R (R Z6978 u52 52) u116 116),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3269⟩,⟨⟨(R u91 Z544 91),Z4548,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1527,Z5996,Z1527,Z1527⟩,⟨(R u108 Z2478 108),(R (R Z7148 u52 52) u116 116),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3436⟩,⟨⟨Z777,(R (R Z4735 u8 8) u72 72),Z777,Z777⟩,⟨Z1657,(R (R Z6586 u52 52) u116 116),Z1657,Z1657⟩,⟨Z2830,Z7456,Z2830,Z2830⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4024 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z1141 86),(R Z4905 u14 14),(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z2011,Z6847,Z2011,Z2011⟩,⟨(R u121 Z3137 121),(R (R (R Z7791 u52 52) u54 54) u116 116),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z295 u72 72),Z4308,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u91 Z1383 91),(R Z5180 u14 14),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2271 108),Z7007,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3288⟩,⟨⟨Z593,Z4602,Z593,Z593⟩,⟨Z1553,(R (R Z6088 u52 52) u116 116),Z1553,Z1553⟩,⟨(R (R (R Z2564 u18 18) u52 52) u54 54),Z7200,(R (R (R Z2564 u18 18) u52 52) u54 54),(R (R (R Z2564 u18 18) u52 52) u54 54)⟩,Z3512⟩,⟨⟨Z822,(R (R (R Z4759 u8 8) u14 14) u72 72),Z822,Z822⟩,⟨Z1760,Z6682,Z1760,Z1760⟩,⟨(R u57 Z2916 57),(R Z7487 u54 54),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4080,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1197 u85 85),(R Z5076 u14 14),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u121 Z2096 121),(R (R Z6879 u52 52) u116 116),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z3195,(R (R Z7845 u52 52) u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u13 (R u1 Z424 1) 13),Z4450,(R u13 (R u1 Z424 1) 13),(R u13 (R u1 Z424 1) 13)⟩,⟨(R u27 Z1400 27),(R Z5659 u120 120),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2389,Z7038,Z2389,Z2389⟩,(R Z3316 u120 120)⟩,⟨⟨(R (R (R u13 (R Z640 u5 5) 13) u14 14) u45 45),Z4648,(R (R (R u13 (R Z640 u5 5) 13) u14 14) u45 45),(R (R (R u13 (R Z640 u5 5) 13) u14 14) u45 45)⟩,⟨(R u91 Z1591 91),(R Z6222 u54 54),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2641 u116 116),Z7264,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3574⟩,⟨⟨(R u86 (R u82 Z921 82) 86),(R (R Z4783 u8 8) u72 72),(R u86 (R u82 Z921 82) 86),(R u86 (R u82 Z921 82) 86)⟩,⟨(R Z1814 u103 103),Z6719,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u121 Z2944 121),(R Z7664 u54 54),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4146 u14 14),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1232,(R Z5124 u14 14),Z1232,Z1232⟩,⟨Z2163,(R Z6914 u54 54),Z2163,Z2163⟩,Z3245⟩,⟨⟨Z497,Z4506,Z497,Z497⟩,⟨(R u13 Z1450 13),(R Z5784 u120 120),(R u13 Z1450 13),(R u13 Z1450 13)⟩,⟨(R u46 Z2437 46),(R Z7115 u54 54),(R u46 Z2437 46),(R u46 Z2437 46)⟩,Z3375⟩,⟨⟨(R u13 Z728 13),(R Z4696 u120 120),(R u13 Z728 13),(R u13 Z728 13)⟩,⟨Z1635,(R Z6482 u54 54),Z1635,Z1635⟩,⟨(R u86 Z2797 86),Z7426,(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3641⟩,⟨⟨(R u91 Z977 91),(R (R Z4831 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u108 Z1859 108),Z6749,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2976 121),(R (R (R Z7727 u52 52) u54 54) u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4000 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R Z4882 u8 8) u72 72),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u101 Z1938 101),Z6821,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R Z7764 u52 52) u116 116),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R Z189 u72 72),Z4250,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u82 Z1350 82),(R (R Z5161 u14 14) u120 120),(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u108 Z2259 108),(R (R Z6988 u52 52) u116 116),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3273⟩,⟨⟨(R u91 Z555 91),Z4558,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1536,(R Z6018 u54 54),Z1536,Z1536⟩,⟨(R Z2485 u110 110),(R (R Z7163 u52 52) u116 116),(R Z2485 u110 110),(R Z2485 u110 110)⟩,Z3443⟩,⟨⟨Z796,(R (R Z4741 u8 8) u72 72),Z796,Z796⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6592 u54 54),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2850,Z7460,Z2850,Z2850⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4036 u8 8) u72 72) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 Z1152 21),Z4978,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z6853 u54 54),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z3144 121),(R Z7795 u54 54),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4386,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1388 91),(R (R Z5187 u14 14) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2275 108),(R Z7013 u54 54),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3296⟩,⟨⟨(R u108 Z600 108),Z4614,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1560 27),Z6126,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u82 Z2577 82),Z7233,(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3524⟩,⟨⟨(R Z827 u72 72),(R (R (R Z4763 u8 8) u14 14) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1765,(R (R (R Z6692 u52 52) u54 54) u116 116),Z1765,Z1765⟩,⟨(R u121 Z2930 121),Z7643,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4102,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1201,(R (R Z5084 u14 14) u120 120),Z1201,Z1201⟩,⟨Z2112,Z6883,Z2112,Z2112⟩,⟨(R Z3205 u110 110),(R (R (R Z7849 u52 52) u54 54) u116 116),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z459,Z4462,Z459,Z459⟩,⟨(R u27 Z1404 27),(R Z5703 u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2404 u45 45),Z7048,(R Z2404 u45 45),(R Z2404 u45 45)⟩,Z3326⟩,⟨⟨Z708,Z4662,Z708,Z708⟩,⟨(R u91 Z1598 91),Z6315,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2646,Z7270,Z2646,Z2646⟩,Z3602⟩,⟨⟨(R u86 (R u82 Z926 82) 86),(R (R Z4789 u8 8) u72 72),(R u86 (R u82 Z926 82) 86),(R u86 (R u82 Z926 82) 86)⟩,⟨Z1819,Z6723,Z1819,Z1819⟩,⟨(R u57 Z2948 57),Z7680,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4158 u14 14),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5132 u14 14),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2194 u44 44),Z6936,(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3252⟩,⟨⟨Z504,Z4518,Z504,Z504⟩,⟨(R (R Z1494 u77 77) u85 85),(R Z5847 u120 120),(R (R Z1494 u77 77) u85 85),(R (R Z1494 u77 77) u85 85)⟩,⟨Z2444,Z7128,Z2444,Z2444⟩,Z3382⟩,⟨⟨Z755,(R Z4710 u120 120),Z755,Z755⟩,⟨Z1644,Z6498,Z1644,Z1644⟩,⟨Z2806,Z7432,Z2806,Z2806⟩,Z3651⟩,⟨⟨Z989,(R (R Z4839 u8 8) u72 72),Z989,Z989⟩,⟨(R u37 Z1883 37),Z6759,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u121 Z2980 121),Z7733,(R u121 Z2980 121),(R u121 Z2980 121)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z4008 u8 8) u72 72),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u86 (R u82 Z1133 82) 86),(R (R Z4888 u8 8) u72 72),(R u86 (R u82 Z1133 82) 86),(R u86 (R u82 Z1133 82) 86)⟩,⟨(R u37 Z1961 37),(R (R Z6835 u52 52) u116 116),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z3100 u116 116),Z7771,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z193 u72 72),Z4264,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u27 Z1364 27),(R Z5169 u14 14),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2263 108),Z6996,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3277⟩,⟨⟨Z565,(R Z4574 u120 120),Z565,Z565⟩,⟨(R u86 Z1540 86),Z6034,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u57 Z2499 57),(R (R Z7169 u52 52) u116 116),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3449⟩,⟨⟨Z806,(R (R Z4750 u8 8) u72 72),Z806,Z806⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6614 u52 52) u116 116),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2857 u103 103) u120 120),Z7466,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4044 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 Z1164 21),(R Z5065 u14 14),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2048,(R (R Z6859 u52 52) u116 116),Z2048,Z2048⟩,⟨Z3158,Z7810,Z3158,Z3158⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4410,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u91 Z1392 91),(R Z5191 u14 14),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u46 Z2341 46),(R Z7028 u54 54),(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3303⟩,⟨⟨Z605,Z4622,Z605,Z605⟩,⟨(R u27 Z1570 27),Z6186,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u82 Z2587 82),Z7249,(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3550⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R (R Z4767 u8 8) u14 14) u72 72),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1788,(R (R Z6698 u52 52) u116 116),Z1788,Z1788⟩,⟨(R u121 Z2934 121),(R Z7649 u54 54),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4114,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1219,(R Z5108 u14 14),Z1219,Z1219⟩,⟨(R u46 Z2135 46),(R Z6898 u54 54),(R u46 Z2135 46),(R u46 Z2135 46)⟩,(R Z3210 u110 110)⟩,⟨⟨(R Z484 u14 14),Z4470,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u91 Z1424 91),Z5735,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2418,Z7052,Z2418,Z2418⟩,Z3341⟩,⟨⟨(R Z718 u77 77),Z4670,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨Z1621,(R (R Z6335 u52 52) u116 116),Z1621,Z1621⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7286,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3615⟩,⟨⟨Z936,(R (R Z4797 u8 8) u72 72),Z936,Z936⟩,⟨Z1845,Z6729,Z1845,Z1845⟩,⟨(R u57 Z2952 57),(R Z7685 u54 54),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z3862⟩⟩,⟨⟨⟨Z139,(R Z4180 u14 14),Z139,Z139⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5137 u14 14),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2203 108),(R (R Z6942 u52 52) u116 116),(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3260⟩,⟨⟨Z509,Z4528,Z509,Z509⟩,⟨(R (R Z1499 u77 77) u85 85),(R Z5869 u120 120),(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,⟨(R u46 Z2451 46),Z7135,(R u46 Z2451 46),(R u46 Z2451 46)⟩,Z3388⟩,⟨⟨Z760,(R Z4718 u120 120),Z760,Z760⟩,⟨Z1649,(R Z6522 u54 54),Z1649,Z1649⟩,⟨Z2811,Z7444,Z2811,Z2811⟩,Z3670⟩,⟨⟨(R (R Z1013 u18 18) u52 52),(R (R Z4849 u8 8) u72 72),(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,⟨(R u101 Z1892 101),Z6781,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7739,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,(R (R Z3974 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4016 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z1137 86),(R (R (R Z4900 u8 8) u72 72) u120 120),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R u37 Z1971 37),Z6843,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z3112 57),Z7775,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),Z4296,(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38)⟩,⟨(R u91 Z1379 91),(R Z5175 u14 14),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2267 108),Z7000,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3281⟩,⟨⟨(R Z588 u44 44),Z4586,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u86 Z1544 86),Z6082,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u121 Z2529 121),Z7190,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3475⟩,⟨⟨Z813,(R (R (R Z4755 u8 8) u14 14) u72 72),Z813,Z813⟩,⟨(R Z1733 u38 38),Z6624,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2869,(R (R (R Z7483 u52 52) u54 54) u116 116),Z2869,Z2869⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4060,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1193,(R Z5070 u14 14),Z1193,Z1193⟩,⟨(R (R (R Z2061 u72 72) u103 103) u120 120),(R Z6875 u54 54),(R (R (R Z2061 u72 72) u103 103) u120 120),(R (R (R Z2061 u72 72) u103 103) u120 120)⟩,⟨(R Z3180 u54 54),(R Z7815 u54 54),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z406,Z4434,Z406,Z406⟩,⟨(R u27 Z1396 27),(R Z5568 u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u46 (R (R (R Z2354 u14 14) u38 38) u45 45) 46),(R (R Z7033 u52 52) u116 116),(R u46 (R (R (R Z2354 u14 14) u38 38) u45 45) 46),(R u46 (R (R (R Z2354 u14 14) u38 38) u45 45) 46)⟩,(R Z3312 u120 120)⟩,⟨⟨(R u108 Z609 108),Z4638,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1584 91),Z6199,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2616 u52 52),Z7257,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3568⟩,⟨⟨(R u82 Z913 82),(R (R Z4773 u8 8) u72 72),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1801,(R Z6704 u54 54),Z1801,Z1801⟩,⟨(R u121 Z2940 121),(R Z7657 u54 54),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4126 u14 14),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1226 u8 8),(R Z5114 u14 14),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2152,Z6908,Z2152,Z2152⟩,Z3234⟩,⟨⟨Z491,Z4486,Z491,Z491⟩,⟨(R u91 Z1428 91),(R Z5748 u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2432 u103 103),Z7108,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3355⟩,⟨⟨(R (R Z722 u77 77) u110 110),Z4682,(R (R Z722 u77 77) u110 110),(R (R Z722 u77 77) u110 110)⟩,⟨Z1627,Z6454,Z1627,Z1627⟩,⟨(R u101 Z2732 101),(R Z7290 u54 54),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3632⟩,⟨⟨(R u91 Z964 91),(R (R (R Z4822 u8 8) u72 72) u120 120),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1851,Z6738,Z1851,Z1851⟩,⟨(R u57 Z2956 57),Z7695,(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z3868⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4214,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1307,(R Z5146 u14 14),Z1307,Z1307⟩,⟨(R u108 Z2251 108),Z6972,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3265⟩,⟨⟨(R u27 Z518 27),(R Z4540 u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1507,Z5954,Z1507,Z1507⟩,⟨(R u108 Z2468 108),(R (R Z7141 u52 52) u116 116),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3417⟩,⟨⟨(R Z772 u77 77),Z4728,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1653,(R (R Z6556 u52 52) u116 116),Z1653,Z1653⟩,⟨Z2819,(R Z7450 u54 54),Z2819,Z2819⟩,Z3692⟩,⟨⟨Z1021,(R (R Z4857 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u101 Z1901 101),Z6785,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7745 u54 54),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,(R (R Z3982 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3995 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1040 u116 116),(R (R Z4867 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z1934 101),Z6792,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7761,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z177,(R Z4238 u120 120),Z177,Z177⟩,⟨Z1345,(R Z5155 u14 14),Z1345,Z1345⟩,⟨(R u108 Z2256 108),(R Z6979 u54 54),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3270⟩,⟨⟨(R u91 Z546 91),Z4550,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1530,Z6000,Z1530,Z1530⟩,⟨(R u108 Z2479 108),(R Z7149 u54 54),(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3437⟩,⟨⟨Z783,(R (R Z4738 u8 8) u72 72),Z783,Z783⟩,⟨Z1658,(R (R Z6587 u52 52) u116 116),Z1658,Z1658⟩,⟨Z2831,(R (R Z7457 u52 52) u116 116),Z2831,Z2831⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4028 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 (R Z1145 u85 85) 86),(R Z4909 u14 14),(R u86 (R Z1145 u85 85) 86),(R u86 (R Z1145 u85 85) 86)⟩,⟨Z2017,Z6848,Z2017,Z2017⟩,⟨(R u121 Z3138 121),(R (R Z7792 u52 52) u116 116),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z300,Z4312,Z300,Z300⟩,⟨(R u91 Z1384 91),(R Z5181 u14 14),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2272 108),Z7008,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3291⟩,⟨⟨(R u108 Z595 108),(R Z4606 u120 120),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1554 27),(R Z6090 u54 54),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R (R Z2567 u18 18) u52 52) u54 54),Z7228,(R (R (R Z2567 u18 18) u52 52) u54 54),(R (R (R Z2567 u18 18) u52 52) u54 54)⟩,Z3517⟩,⟨⟨(R Z824 u72 72),(R (R (R Z4760 u8 8) u14 14) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1761,(R (R (R Z6689 u52 52) u54 54) u116 116),Z1761,Z1761⟩,⟨(R u57 Z2923 57),Z7633,(R u57 Z2923 57),(R u57 Z2923 57)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4082,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1198 u85 85),(R Z5077 u14 14),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u121 Z2102 121),(R (R Z6880 u52 52) u116 116),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z3197,(R Z7846 u54 54),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z434 65),(R Z4454 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1401 27),Z5661,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2392,Z7041,Z2392,Z2392⟩,Z3317⟩,⟨⟨(R (R (R u13 (R Z642 u5 5) 13) u14 14) u45 45),Z4654,(R (R (R u13 (R Z642 u5 5) 13) u14 14) u45 45),(R (R (R u13 (R Z642 u5 5) 13) u14 14) u45 45)⟩,⟨(R u91 Z1592 91),(R Z6224 u54 54),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2642 u116 116),Z7267,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3579⟩,⟨⟨(R u86 (R u82 Z922 82) 86),(R (R Z4785 u8 8) u72 72),(R u86 (R u82 Z922 82) 86),(R u86 (R u82 Z922 82) 86)⟩,⟨Z1815,Z6720,Z1815,Z1815⟩,⟨(R u121 Z2945 121),Z7665,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3839⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4152 u14 14),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1238 86),(R Z5125 u14 14),(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R Z2168 u110 110),Z6915,(R Z2168 u110 110),(R Z2168 u110 110)⟩,Z3246⟩,⟨⟨Z498,Z4510,Z498,Z498⟩,⟨(R u21 (R u13 Z1455 13) 21),(R Z5785 u120 120),(R u21 (R u13 Z1455 13) 21),(R u21 (R u13 Z1455 13) 21)⟩,⟨(R u46 Z2438 46),Z7116,(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3376⟩,⟨⟨Z733,Z4702,Z733,Z733⟩,⟨Z1640,(R Z6483 u54 54),Z1640,Z1640⟩,⟨(R u86 Z2798 86),Z7429,(R u86 Z2798 86),(R u86 Z2798 86)⟩,Z3642⟩,⟨⟨(R u91 Z979 91),(R (R (R Z4834 u8 8) u72 72) u120 120),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u108 Z1862 108),Z6754,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u121 Z2977 121),(R (R Z7728 u52 52) u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4002 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R (R Z4885 u8 8) u72 72) u120 120),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u101 Z1941 101),Z6824,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u108 Z3090 108),(R (R Z7765 u52 52) u116 116),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R Z190 u72 72),Z4252,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1352,(R Z5162 u14 14),Z1352,Z1352⟩,⟨(R u108 Z2260 108),Z6990,(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3274⟩,⟨⟨(R u91 Z557 91),Z4562,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u86 Z1537 86),Z6022,(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨Z2488,(R Z7164 u54 54),Z2488,Z2488⟩,Z3445⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R (R (R Z4747 u8 8) u72 72) u120 120),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6598,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R (R Z2853 u103 103) u120 120),Z7463,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4038 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1158,(R Z5053 u120 120),Z1158,Z1158⟩,⟨(R (R Z2034 u8 8) u38 38),Z6854,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 Z3149 121),Z7796,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4390,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1389 91),(R (R Z5188 u14 14) u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2313 101),Z7014,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3297⟩,⟨⟨Z602,Z4616,Z602,Z602⟩,⟨(R u27 Z1564 27),Z6130,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2584,(R (R Z7234 u52 52) u116 116),Z2584,Z2584⟩,Z3525⟩,⟨⟨(R Z828 u72 72),(R (R (R (R Z4764 u8 8) u14 14) u72 72) u120 120),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1773,(R (R Z6694 u52 52) u116 116),Z1773,Z1773⟩,⟨(R u121 Z2931 121),Z7644,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3784⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4106 u120 120),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1206,(R Z5102 u14 14),Z1206,Z1206⟩,⟨Z2117,Z6889,Z2117,Z2117⟩,⟨(R Z3207 u110 110),(R (R (R Z7850 u52 52) u54 54) u116 116),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z475,Z4464,Z475,Z475⟩,⟨(R u91 Z1421 91),Z5705,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2406 u45 45),(R (R Z7049 u52 52) u116 116),(R Z2406 u45 45),(R Z2406 u45 45)⟩,Z3331⟩,⟨⟨Z709,Z4664,Z709,Z709⟩,⟨Z1606,Z6318,Z1606,Z1606⟩,⟨Z2700,(R (R Z7283 u52 52) u116 116),Z2700,Z2700⟩,Z3603⟩,⟨⟨(R u86 (R u82 Z927 82) 86),(R (R Z4792 u8 8) u72 72),(R u86 (R u82 Z927 82) 86),(R u86 (R u82 Z927 82) 86)⟩,⟨Z1822,Z6726,Z1822,Z1822⟩,⟨(R u57 Z2949 57),(R (R (R Z7682 u52 52) u54 54) u116 116),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4164 u14 14),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z5134 u14 14) u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2197 108),Z6937,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3257⟩,⟨⟨Z506,Z4520,Z506,Z506⟩,⟨(R Z1495 u85 85),(R Z5848 u120 120),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2445,Z7129,Z2445,Z2445⟩,Z3384⟩,⟨⟨Z757,(R Z4712 u120 120),Z757,Z757⟩,⟨Z1645,(R (R Z6517 u52 52) u116 116),Z1645,Z1645⟩,⟨Z2807,Z7434,Z2807,Z2807⟩,Z3661⟩,⟨⟨Z995,(R (R Z4842 u8 8) u72 72),Z995,Z995⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),(R (R Z6760 u52 52) u116 116),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45)⟩,⟨(R u121 Z2981 121),Z7736,(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4010 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 (R u82 Z1134 82) 86),(R (R (R Z4894 u8 8) u72 72) u120 120),(R u86 (R u82 Z1134 82) 86),(R u86 (R u82 Z1134 82) 86)⟩,⟨(R u37 Z1962 37),Z6837,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z3105,(R (R Z7772 u52 52) u116 116),Z3105,Z3105⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4270,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u27 Z1371 27),(R Z5171 u14 14),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2264 108),(R (R Z6997 u52 52) u116 116),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3278⟩,⟨⟨Z570,(R Z4576 u120 120),Z570,Z570⟩,⟨(R u86 Z1541 86),Z6058,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2511,(R Z7170 u54 54),Z2511,Z2511⟩,Z3469⟩,⟨⟨Z807,(R (R (R Z4751 u8 8) u14 14) u72 72),Z807,Z807⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6616 u52 52) u116 116),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2858 u103 103),(R (R Z7479 u52 52) u116 116),(R Z2858 u103 103),(R Z2858 u103 103)⟩,Z3750⟩⟩,⟨⟨⟨Z35,(R (R Z4046 u8 8) u72 72),Z35,Z35⟩,⟨Z1180,(R Z5066 u14 14),Z1180,Z1180⟩,⟨(R (R Z2058 u103 103) u120 120),(R Z6860 u54 54),(R (R Z2058 u103 103) u120 120),(R (R Z2058 u103 103) u120 120)⟩,⟨(R u46 Z3161 46),(R (R (R Z7812 u52 52) u54 54) u116 116),(R u46 Z3161 46),(R u46 Z3161 46)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4426,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u91 Z1393 91),(R Z5192 u14 14),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u46 (R (R Z2350 u38 38) u45 45) 46),Z7029,(R u46 (R (R Z2350 u38 38) u45 45) 46),(R u46 (R (R Z2350 u38 38) u45 45) 46)⟩,Z3306⟩,⟨⟨(R u108 Z606 108),Z4630,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u27 Z1571 27),Z6188,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2588 u116 116),Z7252,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3563⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R (R Z4768 u8 8) u72 72),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1789,(R (R Z6699 u52 52) u116 116),Z1789,Z1789⟩,⟨(R u121 Z2937 121),Z7650,(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3820⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4116,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R Z1222 u8 8) u22 22),(R (R Z5111 u14 14) u120 120),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R Z2141 u44 44),Z6899,(R Z2141 u44 44),(R Z2141 u44 44)⟩,Z3211⟩,⟨⟨(R Z485 u14 14),Z4474,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u91 Z1425 91),Z5736,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2427,(R (R Z7078 u52 52) u116 116),Z2427,Z2427⟩,Z3351⟩,⟨⟨(R (R Z719 u77 77) u110 110),Z4672,(R (R Z719 u77 77) u110 110),(R (R Z719 u77 77) u110 110)⟩,⟨Z1622,(R (R Z6336 u52 52) u116 116),Z1622,Z1622⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R (R Z7287 u52 52) u54 54) u116 116),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3616⟩,⟨⟨(R u27 Z941 27),(R (R Z4798 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u108 Z1846 108),Z6730,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 Z2953 57),(R Z7686 u54 54),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z3863⟩⟩,⟨⟨⟨Z141,(R Z4184 u14 14),Z141,Z141⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5141 u14 14),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2205 108),(R Z6943 u54 54),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3262⟩,⟨⟨Z510,Z4530,Z510,Z510⟩,⟨Z1500,(R Z5870 u120 120),Z1500,Z1500⟩,⟨Z2455,Z7136,Z2455,Z2455⟩,Z3390⟩,⟨⟨Z768,(R Z4720 u120 120),Z768,Z768⟩,⟨Z1650,Z6534,Z1650,Z1650⟩,⟨Z2813,Z7445,Z2813,Z2813⟩,Z3689⟩,⟨⟨(R Z1014 u52 52),(R (R Z4852 u8 8) u72 72),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 Z1893 101),Z6782,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7740,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩,(R (R Z3976 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4020 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 (R u82 Z1138 82) 86),(R (R Z4901 u8 8) u72 72),(R u86 (R u82 Z1138 82) 86),(R u86 (R u82 Z1138 82) 86)⟩,⟨(R u37 Z1972 37),(R (R Z6844 u52 52) u116 116),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z3118 57),(R (R Z7787 u52 52) u116 116),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R Z4298 u120 120),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1380 91),(R Z5176 u14 14),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2268 108),Z7001,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3282⟩,⟨⟨(R Z589 u44 44),Z4588,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1545,(R (R Z6085 u52 52) u116 116),Z1545,Z1545⟩,⟨Z2537,Z7193,Z2537,Z2537⟩,Z3508⟩,⟨⟨Z815,(R (R (R Z4756 u8 8) u14 14) u72 72),Z815,Z815⟩,⟨(R Z1734 u38 38),(R (R Z6674 u52 52) u116 116),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2879,(R (R Z7484 u52 52) u116 116),Z2879,Z2879⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4070,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1194,(R Z5071 u14 14),Z1194,Z1194⟩,⟨(R (R (R Z2062 u72 72) u103 103) u120 120),Z6876,(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z2062 u72 72) u103 103) u120 120)⟩,⟨Z3186,(R Z7816 u54 54),Z3186,Z3186⟩⟩,⟨⟨(R u1 Z408 1),Z4438,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u27 Z1397 27),Z5571,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u46 (R (R Z2355 u14 14) u38 38) 46),(R Z7034 u54 54),(R u46 (R (R Z2355 u14 14) u38 38) 46),(R u46 (R (R Z2355 u14 14) u38 38) 46)⟩,Z3313⟩,⟨⟨(R u108 Z610 108),Z4642,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1585 91),(R (R Z6217 u52 52) u116 116),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2632,(R (R Z7261 u52 52) u116 116),Z2632,Z2632⟩,Z3569⟩,⟨⟨(R u86 (R u82 Z914 82) 86),(R (R Z4776 u8 8) u72 72),(R u86 (R u82 Z914 82) 86),(R u86 (R u82 Z914 82) 86)⟩,⟨Z1811,(R Z6708 u54 54),Z1811,Z1811⟩,⟨(R u121 Z2941 121),Z7658,(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4134 u14 14),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1227 u8 8) u22 22),(R Z5115 u14 14),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u108 Z2157 108),Z6909,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3236⟩,⟨⟨Z492,(R Z4498 u120 120),Z492,Z492⟩,⟨(R u91 Z1429 91),(R Z5749 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2433 u103 103),Z7109,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3359⟩,⟨⟨(R Z723 u110 110),Z4688,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1628,Z6459,Z1628,Z1628⟩,⟨(R u101 Z2734 101),(R Z7291 u54 54),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3633⟩,⟨⟨(R u91 Z967 91),(R (R Z4826 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u108 Z1853 108),(R (R Z6744 u52 52) u116 116),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u121 Z2973 121),(R (R Z7701 u52 52) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z3873⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4218,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1328 u18 18),(R Z5147 u14 14),(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨(R u108 Z2252 108),Z6973,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3266⟩,⟨⟨(R u27 Z522 27),Z4542,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1513,Z5958,Z1513,Z1513⟩,⟨Z2469,(R Z7142 u54 54),Z2469,Z2469⟩,Z3420⟩,⟨⟨(R Z773 u77 77),Z4730,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1654,Z6562,Z1654,Z1654⟩,⟨Z2821,Z7451,Z2821,Z2821⟩,Z3694⟩,⟨⟨(R u82 Z1026 82),(R (R Z4858 u8 8) u72 72),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u101 Z1902 101),Z6788,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7746,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩,(R (R Z3984 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3996 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R (R Z4872 u8 8) u72 72) u120 120),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u101 Z1935 101),Z6819,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R Z3074 u52 52),Z7762,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z187,Z4242,Z187,Z187⟩,⟨(R u82 Z1347 82),(R Z5158 u14 14),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u108 Z2257 108),Z6980,(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3271⟩,⟨⟨(R u91 Z550 91),Z4552,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u86 Z1534 86),(R (R Z6014 u52 52) u116 116),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u108 Z2480 108),Z7150,(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3439⟩,⟨⟨Z784,(R (R Z4739 u8 8) u72 72),Z784,Z784⟩,⟨Z1659,(R (R Z6588 u52 52) u116 116),Z1659,Z1659⟩,⟨Z2845,(R Z7458 u54 54),Z2845,Z2845⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4032 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1148,(R (R Z4917 u14 14) u120 120),Z1148,Z1148⟩,⟨Z2028,Z6851,Z2028,Z2028⟩,⟨(R u121 Z3142 121),(R (R Z7793 u52 52) u116 116),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4378,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z1385 91),(R Z5182 u14 14),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2273 108),Z7011,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3293⟩,⟨⟨Z596,(R Z4608 u120 120),Z596,Z596⟩,⟨(R u27 Z1558 27),Z6094,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2573,Z7229,Z2573,Z2573⟩,Z3519⟩,⟨⟨(R Z825 u72 72),(R (R (R Z4761 u8 8) u14 14) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1762,(R (R (R Z6690 u52 52) u54 54) u116 116),Z1762,Z1762⟩,⟨(R u57 Z2926 57),(R (R Z7639 u52 52) u116 116),(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3778⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4090,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1199,(R Z5079 u14 14),Z1199,Z1199⟩,⟨(R u121 Z2106 121),(R Z6881 u54 54),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z3199,(R Z7847 u54 54),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z441 65),(R Z4456 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1402 27),(R Z5668 u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2401,Z7043,Z2401,Z2401⟩,Z3321⟩,⟨⟨(R (R (R u13 (R Z643 u5 5) 13) u14 14) u45 45),(R Z4658 u120 120),(R (R (R u13 (R Z643 u5 5) 13) u14 14) u45 45),(R (R (R u13 (R Z643 u5 5) 13) u14 14) u45 45)⟩,⟨(R u91 Z1596 91),Z6232,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2644 u116 116),(R (R Z7268 u52 52) u116 116),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3598⟩,⟨⟨(R u82 Z924 82),(R (R Z4787 u8 8) u72 72),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R Z1817 u103 103),Z6721,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2946,(R (R Z7678 u52 52) u116 116),Z2946,Z2946⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4154 u14 14),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5127 u14 14),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2170,Z6916,Z2170,Z2170⟩,Z3247⟩,⟨⟨Z499,Z4512,Z499,Z499⟩,⟨(R u21 (R u13 Z1461 13) 21),(R Z5813 u120 120),(R u21 (R u13 Z1461 13) 21),(R u21 (R u13 Z1461 13) 21)⟩,⟨(R u46 Z2439 46),Z7118,(R u46 Z2439 46),(R u46 Z2439 46)⟩,Z3378⟩,⟨⟨(R u13 Z739 13),Z4704,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨Z1641,(R Z6484 u54 54),Z1641,Z1641⟩,⟨(R u86 Z2799 86),(R (R Z7430 u52 52) u116 116),(R u86 Z2799 86),(R u86 Z2799 86)⟩,Z3644⟩,⟨⟨(R u91 Z980 91),(R (R Z4836 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1867 u116 116),Z6755,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2978 121),(R (R Z7729 u52 52) u116 116),(R u121 Z2978 121),(R u121 Z2978 121)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4004 u8 8) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z4886 u8 8) u72 72),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1959 37),(R (R Z6825 u52 52) u116 116),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u108 Z3094 108),(R Z7766 u54 54),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z191,Z4260,Z191,Z191⟩,⟨(R u82 Z1353 82),(R Z5164 u14 14),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u108 Z2261 108),Z6992,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3275⟩,⟨⟨(R u91 Z558 91),Z4564,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1538,Z6026,Z1538,Z1538⟩,⟨(R u57 Z2490 57),(R (R (R Z7167 u52 52) u54 54) u116 116),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3446⟩,⟨⟨(R (R Z801 u8 8) u14 14),(R (R Z4748 u8 8) u72 72),(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6599,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z7464 u52 52) u116 116),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4040 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1160 21),(R Z5061 u14 14),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6855,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z3150 121),(R (R Z7808 u52 52) u116 116),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z326 u5 5),(R Z4406 u120 120),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u91 Z1390 91),(R (R Z5189 u14 14) u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2316 101),Z7015,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3300⟩,⟨⟨Z603,Z4618,Z603,Z603⟩,⟨(R u27 Z1565 27),(R (R Z6154 u52 52) u116 116),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u82 Z2585 82),(R Z7235 u54 54),(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3545⟩,⟨⟨(R Z829 u72 72),(R (R (R Z4765 u8 8) u14 14) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1786,(R (R Z6696 u52 52) u116 116),Z1786,Z1786⟩,⟨(R u121 Z2932 121),Z7647,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4108 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1208,(R Z5104 u14 14),Z1208,Z1208⟩,⟨(R u46 Z2122 46),Z6893,(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R Z3208 u110 110),(R (R Z7851 u52 52) u116 116),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R Z480 u14 14),Z4466,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u91 Z1422 91),(R Z5713 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2411,(R Z7050 u54 54),Z2411,Z2411⟩,Z3337⟩,⟨⟨Z711,Z4666,Z711,Z711⟩,⟨Z1614,(R (R Z6333 u52 52) u116 116),Z1614,Z1614⟩,⟨(R u37 Z2712 37),(R Z7284 u54 54),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3613⟩,⟨⟨(R u86 (R u82 Z928 82) 86),(R (R (R Z4795 u8 8) u72 72) u120 120),(R u86 (R u82 Z928 82) 86),(R u86 (R u82 Z928 82) 86)⟩,⟨Z1825,(R (R Z6727 u52 52) u116 116),Z1825,Z1825⟩,⟨(R u57 Z2950 57),(R (R Z7683 u52 52) u116 116),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4170 u14 14),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5135 u14 14),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2198 108),Z6938,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3258⟩,⟨⟨Z507,Z4522,Z507,Z507⟩,⟨(R Z1496 u77 77),(R Z5849 u120 120),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R u46 Z2449 46),(R (R Z7133 u52 52) u116 116),(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3385⟩,⟨⟨Z758,(R Z4714 u120 120),Z758,Z758⟩,⟨Z1646,(R (R Z6518 u52 52) u116 116),Z1646,Z1646⟩,⟨Z2808,(R (R Z7440 u52 52) u116 116),Z2808,Z2808⟩,Z3663⟩,⟨⟨Z1006,(R (R (R Z4845 u8 8) u72 72) u120 120),Z1006,Z1006⟩,⟨(R u101 Z1890 101),(R Z6761 u54 54),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2982 121),(R (R Z7737 u52 52) u116 116),(R u121 Z2982 121),(R u121 Z2982 121)⟩,Z3890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4012 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1135 86),(R (R (R Z4898 u8 8) u72 72) u120 120),(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨(R u37 Z1969 37),Z6839,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z3106 57),(R Z7773 u54 54),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4272,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1377 27),(R Z5172 u14 14),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2265 108),(R Z6998 u54 54),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3279⟩,⟨⟨Z576,Z4578,Z576,Z576⟩,⟨Z1542,Z6066,Z1542,Z1542⟩,⟨(R u121 Z2516 121),(R Z7171 u54 54),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3470⟩,⟨⟨Z809,(R (R (R Z4752 u8 8) u14 14) u72 72),Z809,Z809⟩,⟨Z1712,(R Z6618 u54 54),Z1712,Z1712⟩,⟨Z2867,(R Z7480 u54 54),Z2867,Z2867⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4048 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1182,(R Z5067 u14 14),Z1182,Z1182⟩,⟨(R (R Z2059 u72 72) u103 103),Z6862,(R (R Z2059 u72 72) u103 103),(R (R Z2059 u72 72) u103 103)⟩,⟨(R u46 Z3170 46),(R (R Z7813 u52 52) u116 116),(R u46 Z3170 46),(R u46 Z3170 46)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4428,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1394,Z5514,Z1394,Z1394⟩,⟨(R u46 (R (R (R Z2351 u14 14) u38 38) u45 45) 46),(R (R (R Z7031 u52 52) u54 54) u116 116),(R u46 (R (R (R Z2351 u14 14) u38 38) u45 45) 46),(R u46 (R (R (R Z2351 u14 14) u38 38) u45 45) 46)⟩,Z3309⟩,⟨⟨(R u108 Z607 108),(R Z4634 u120 120),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u27 Z1572 27),Z6197,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2594,(R (R Z7253 u52 52) u116 116),Z2594,Z2594⟩,Z3564⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R (R Z4770 u8 8) u72 72),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1791,(R (R Z6700 u52 52) u116 116),Z1791,Z1791⟩,⟨(R u121 Z2938 121),Z7652,(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3822⟩⟩,⟨⟨⟨Z88,Z4120,Z88,Z88⟩,⟨(R (R Z1224 u8 8) u22 22),(R Z5112 u14 14),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u108 Z2145 108),Z6902,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3219⟩,⟨⟨Z486,Z4478,Z486,Z486⟩,⟨(R u91 Z1426 91),Z5737,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2429 u103 103),(R Z7079 u54 54),(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3352⟩,⟨⟨(R (R Z720 u77 77) u110 110),(R Z4678 u120 120),(R (R Z720 u77 77) u110 110),(R (R Z720 u77 77) u110 110)⟩,⟨Z1623,(R Z6340 u54 54),Z1623,Z1623⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z7288 u52 52) u116 116),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3619⟩,⟨⟨(R u27 Z945 27),(R (R Z4815 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1848,Z6731,Z1848,Z1848⟩,⟨(R u57 Z2954 57),Z7688,(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z3864⟩⟩,⟨⟨⟨Z161,Z4202,Z161,Z161⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z5144 u14 14) u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2222,Z6944,Z2222,Z2222⟩,Z3263⟩,⟨⟨Z511,Z4534,Z511,Z511⟩,⟨Z1501,(R Z5871 u120 120),Z1501,Z1501⟩,⟨(R u108 Z2466 108),Z7137,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3412⟩,⟨⟨Z770,Z4724,Z770,Z770⟩,⟨Z1651,Z6540,Z1651,Z1651⟩,⟨Z2815,Z7448,Z2815,Z2815⟩,Z3690⟩,⟨⟨(R u82 Z1016 82),(R (R (R Z4855 u8 8) u72 72) u120 120),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u101 Z1898 101),Z6783,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7743,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩,(R (R (R Z3978 u8 8) u14 14) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4022 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 (R u82 Z1139 82) 86),(R (R Z4902 u8 8) u72 72),(R u86 (R u82 Z1139 82) 86),(R u86 (R u82 Z1139 82) 86)⟩,⟨(R u37 Z1973 37),(R Z6845 u54 54),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z3132 121),(R Z7788 u54 54),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R (R (R (R Z271 u5 5) u8 8) u14 14) u22 22) u38 38),(R Z4300 u120 120),(R (R (R (R (R Z271 u5 5) u8 8) u14 14) u22 22) u38 38),(R (R (R (R (R Z271 u5 5) u8 8) u14 14) u22 22) u38 38)⟩,⟨(R u91 Z1381 91),(R Z5177 u14 14),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2269 108),(R (R Z7005 u52 52) u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3283⟩,⟨⟨(R Z590 u44 44),Z4590,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u86 Z1546 86),(R (R Z6086 u52 52) u116 116),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2541,Z7194,Z2541,Z2541⟩,Z3509⟩,⟨⟨Z816,(R (R (R Z4757 u8 8) u14 14) u72 72),Z816,Z816⟩,⟨(R Z1735 u38 38),(R Z6678 u54 54),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2881 u52 52) u54 54),(R (R Z7485 u52 52) u116 116),(R (R Z2881 u52 52) u54 54),(R (R Z2881 u52 52) u54 54)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4074,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1195 u85 85),(R Z5072 u14 14),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u57 Z2067 57),Z6877,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z3188,(R (R (R Z7843 u52 52) u54 54) u116 116),Z3188,Z3188⟩⟩,⟨⟨(R u13 (R u1 Z411 1) 13),Z4442,(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,⟨(R u27 Z1398 27),Z5572,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2382,(R Z7035 u54 54),Z2382,Z2382⟩,(R Z3314 u120 120)⟩,⟨⟨(R u108 Z611 108),Z4644,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1586 91),(R (R Z6218 u52 52) u116 116),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2633,(R Z7262 u54 54),Z2633,Z2633⟩,Z3570⟩,⟨⟨(R u86 (R u82 Z916 82) 86),(R (R Z4777 u8 8) u72 72),(R u86 (R u82 Z916 82) 86),(R u86 (R u82 Z916 82) 86)⟩,⟨(R Z1812 u103 103),Z6714,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u121 Z2942 121),Z7662,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4138 u14 14),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1228 86),(R Z5116 u14 14),(R u86 Z1228 86),(R u86 Z1228 86)⟩,⟨(R u108 Z2158 108),Z6912,(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3239⟩,⟨⟨Z495,(R Z4500 u120 120),Z495,Z495⟩,⟨(R u91 Z1430 91),Z5750,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2434 u103 103),Z7113,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3372⟩,⟨⟨Z724,Z4692,Z724,Z724⟩,⟨Z1629,(R (R Z6478 u52 52) u116 116),Z1629,Z1629⟩,⟨(R u101 Z2738 101),Z7424,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3635⟩,⟨⟨(R u91 Z971 91),(R (R Z4827 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 Z1855 108),(R Z6745 u54 54),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u121 Z2974 121),(R (R Z7708 u52 52) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z3875⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4222,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1329 u18 18),(R Z5148 u14 14),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u108 Z2253 108),Z6974,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3267⟩,⟨⟨(R u27 Z531 27),Z4544,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1521 u14 14) u22 22),Z5962,(R (R Z1521 u14 14) u22 22),(R (R Z1521 u14 14) u22 22)⟩,⟨Z2470,Z7143,Z2470,Z2470⟩,Z3432⟩,⟨⟨(R Z774 u77 77),Z4732,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1655,Z6570,Z1655,Z1655⟩,⟨Z2824,Z7452,Z2824,Z2824⟩,Z3696⟩,⟨⟨(R u82 Z1027 82),(R (R (R Z4864 u8 8) u72 72) u120 120),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u101 Z1903 101),(R (R Z6789 u52 52) u116 116),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7747,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,(R (R Z3986 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30455 ok30455)
