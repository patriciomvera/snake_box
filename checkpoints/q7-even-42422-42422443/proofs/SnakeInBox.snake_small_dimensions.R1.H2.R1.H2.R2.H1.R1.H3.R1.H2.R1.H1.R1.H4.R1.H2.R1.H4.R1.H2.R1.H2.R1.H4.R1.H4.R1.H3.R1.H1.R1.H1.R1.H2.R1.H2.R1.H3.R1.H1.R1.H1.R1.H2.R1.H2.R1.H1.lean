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
private def s34345 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3547567) (lf 155655) (lf 155655)) (node (lf 106113677910169) (lf 105565196386356) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228341807) (lf 1062947930162167856) (lf 4228341807) (lf 4228341807)) (node (lf 15504023721) (lf 8707746005082144538672) (lf 15504023721) (lf 15504023721))) (node (node (lf 17985404941) (lf 3424633) (lf 17985404941) (lf 17985404941)) (node (lf 10920724719606218145800) (lf 9298275991627431346204) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14027399365) (lf 7674566185375712411656) (lf 14027399365) (lf 14027399365)) (lf 2056439)) (node (node (lf 10671562903) (lf 1135014319756378152) (lf 10671562903) (lf 10671562903)) (node (lf 1369155863667154984) (lf 1112503466297262088) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 5839151123) (lf 936825696897597452) (lf 5839151123) (lf 5839151123)) (lf 70926889558125)) (node (node (lf 88521223397525) (lf 1144040762276560998) (lf 88521223397525) (lf 88521223397525)) (node (lf 8120639513) (lf 1112503467102568468) (lf 8120639513) (lf 8120639513)) (node (lf 69825498701911) (lf 7674566195271317061658) (lf 69825498701911) (lf 69825498701911)) (lf 3211535))) (node (node (node (lf 1597587) (lf 3178833) (lf 1597587) (lf 1597587)) (node (lf 11208532131) (lf 138551351017536) (lf 11208532131) (lf 11208532131)) (node (lf 70922862583869) (lf 13959618640) (lf 70922862583869) (lf 70922862583869)) (node (lf 893035) (lf 122058944790596) (lf 893035) (lf 893035))) (node (node (lf 927837190347636870) (lf 13087522846) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 11879653513) (lf 1008908582655885370) (lf 11879653513) (lf 11879653513)) (node (lf 1925325) (lf 8707800026287440527368) (lf 1925325) (lf 1925325)) (lf 7852564565)) (node (node (lf 10330428900450345598996) (lf 878307492533633076) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1532083) (lf 806234502648332300) (lf 1532083) (lf 1532083)) (node (lf 14295802005) (lf 87970459942926) (lf 14295802005) (lf 14295802005)) (lf 17114587327)) (node (node (lf 1302559) (lf 123155503644696) (lf 1302559) (lf 1302559)) (node (lf 4228341787) (lf 882803943590625306) (lf 4228341787) (lf 4228341787)) (node (lf 1843297) (lf 936833393478991898) (lf 1843297) (lf 1843297)) (lf 3195163))) (node (node (node (lf 1543626759) (lf 3318163) (lf 1543626759) (lf 1543626759)) (node (lf 6641602578041397330052) (lf 138555109113976) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 869299194305118368) (lf 15838666860) (lf 869299194305118368) (lf 869299194305118368)) (lf 139104127590605)) (node (node (lf 1220629) (lf 16913031292) (lf 1220629) (lf 1220629)) (node (lf 130303739076749) (lf 9150593972437638709312) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906480269) (lf 7674512144379207122956) (lf 15906480269) (lf 15906480269)) (lf 974951)) (node (node (lf 12416458905) (lf 107215269527616) (lf 12416458905) (lf 12416458905)) (node (lf 134702322458773) (lf 9396215820) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711868617) (lf 8191291195521168441358) (lf 16711868617) (lf 16711868617)) (lf 70926889525313)) (node (node (lf 122606352326811) (lf 11544018974) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723839311901) (lf 936847139521822752) (lf 68723839311901) (lf 68723839311901)) (node (lf 15369789603) (lf 107762877497376) (lf 15369789603) (lf 15369789603)) (lf 3408169))) (node (node (node (lf 1188989886728962057) (lf 3195245) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11745419427) (lf 1135001674567352348) (lf 11745419427) (lf 11745419427)) (node (lf 7822338331541218279556) (lf 7674485120582419595272) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 139653413453998)) (node (node (lf 117108525703317) (lf 963877533110681628) (lf 117108525703317) (lf 117108525703317)) (node (lf 97318524477583) (lf 12013535351) (lf 97318524477583) (lf 97318524477583)) (node (lf 12396716473473078771784) (lf 7674584201973245181964) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 8389615675)) (node (node (lf 6862900449933387776138) (lf 1144030866671910996) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1466519) (lf 936847138313863182) (lf 1466519) (lf 1466519)) (node (lf 1794139) (lf 7674584206371291693076) (lf 1794139) (lf 1794139)) (lf 3514795)) (node (node (lf 8191210140627843104910) (lf 12081004596) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115557138589) (lf 11006271524) (lf 106115557138589) (lf 106115557138589)) (node (lf 15369789637) (lf 107763145932836) (lf 15369789637) (lf 15369789637)) (lf 3391797)))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 1106053) (lf 1106053)) (node (lf 864779649745649816) (lf 12080513076) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12953575611) (lf 12617441340) (lf 12953575611) (lf 12953575611)) (node (lf 16711983305) (lf 129754184122416) (lf 16711983305) (lf 16711983305))) (node (node (lf 918820095354028164) (lf 3539321) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11342766245) (lf 837764099294576670) (lf 11342766245) (lf 11342766245)) (node (lf 13490495625) (lf 6493992579054663139336) (lf 13490495625) (lf 13490495625)) (lf 2056403)) (node (node (lf 10671546503) (lf 107215270019136) (lf 10671546503) (lf 10671546503)) (node (lf 864788446912544936) (lf 16577003528) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14295916691) (lf 999876091680899084) (lf 14295916691) (lf 14295916691)) (lf 139105067180221)) (node (node (lf 103914386186389) (lf 1135043458626453624) (lf 103914386186389) (lf 103914386186389)) (node (lf 16711622837) (lf 16577101844) (lf 16711622837) (lf 16711622837)) (node (lf 69825364451359) (lf 90170288537626) (lf 69825364451359) (lf 69825364451359)) (lf 3326223))) (node (node (node (lf 10000343173) (lf 3342673) (lf 10000343173) (lf 10000343173)) (node (lf 55528088969251) (lf 138551887888456) (lf 55528088969251) (lf 55528088969251)) (node (lf 70922862567473) (lf 999913474472263760) (lf 70922862567473) (lf 70922862567473)) (node (lf 15906726115) (lf 1062957272789778500) (lf 15906726115) (lf 15906726115))) (node (node (lf 1543675923) (lf 13087703092) (lf 1543675923) (lf 1543675923)) (node (lf 163831125229602) (lf 105564659908672) (lf 163831125229602) (lf 163831125229602)) (node (lf 1925327) (lf 9127854088) (lf 1925327) (lf 1925327)) (lf 16712114389)) (node (node (lf 10268893333) (lf 107214464221236) (lf 10268893333) (lf 10268893333)) (node (lf 33538930286629) (lf 806241099718197260) (lf 33538930286629) (lf 33538930286629)) (node (lf 1761367) (lf 7674584203072756809742) (lf 1761367) (lf 1761367)) (lf 70927023841377)) (node (node (lf 52229017165847) (lf 139648178307096) (lf 52229017165847) (lf 52229017165847)) (node (lf 138001394393243) (lf 12013748250) (lf 138001394393243) (lf 138001394393243)) (node (lf 70925010214945) (lf 999883788262293530) (lf 70925010214945) (lf 70925010214945)) (lf 3326235))) (node (node (node (lf 9597689991) (lf 3375461) (lf 9597689991) (lf 9597689991)) (node (lf 8412526040113556504708) (lf 774711505085333528) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1614019) (lf 2023552) (lf 1614019) (lf 1614019)) (lf 1135037413930598572)) (node (node (lf 46732801122323) (lf 878297595049787416) (lf 46732801122323) (lf 46732801122323)) (node (lf 1062946280693858444) (lf 9298276011418640646208) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6376005711) (lf 7674539165976971395084) (lf 6376005711) (lf 6376005711)) (lf 2023655)) (node (node (lf 32437673631771) (lf 954873085252239432) (lf 32437673631771) (lf 32437673631771)) (node (lf 9002839869819446395028) (lf 1062947927746248716) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711950549) (lf 9530507278) (lf 16711950549) (lf 16711950549)) (lf 70926620958785)) (node (node (lf 122606352326799) (lf 123155906297886) (lf 122606352326799) (lf 122606352326799)) (node (lf 11658900734477227950108) (lf 12013797408) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1876069) (lf 8191291205416773091360) (lf 1876069) (lf 1876069)) (lf 3162411))) (node (node (node (lf 756688309476966532) (lf 3342701) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 15503515783) (lf 810733702350274588) (lf 15503515783) (lf 15503515783)) (node (lf 6912925769) (lf 5903624711100845686792) (lf 6912925769) (lf 6912925769)) (lf 62129722499121)) (node (node (lf 7822122132367603810436) (lf 1116999920441557020) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702671) (lf 1112466082901360648) (lf 11879702671) (lf 11879702671)) (node (lf 1513271053890756680) (lf 7674638245168773726220) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 16980599003)) (node (node (lf 8043618172539877081226) (lf 1144031966183538774) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1368215) (lf 16577052686) (lf 1368215) (lf 1368215)) (node (lf 6107586587) (lf 7231970434992514236436) (lf 6107586587) (lf 6107586587)) (lf 3211529)) (node (node (lf 35736342749209) (lf 15033794656) (lf 35736342749209) (lf 35736342749209)) (node (lf 139101174472861) (lf 999897534573559844) (lf 139101174472861) (lf 139101174472861)) (node (lf 15906676901) (lf 8707800041680603316260) (lf 15906676901) (lf 15906676901)) (lf 3408183)))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 1597573) (lf 1597573)) (node (lf 1008911880453079192) (lf 125356808634426) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12819325103) (lf 13153894451) (lf 12819325103) (lf 12819325103)) (node (lf 136354878750920) (lf 107764756545596) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1171471) (lf 3416479) (lf 1171471) (lf 1171471)) (node (lf 101716705222821) (lf 900814494748966952) (lf 101716705222821) (lf 101716705222821)) (node (lf 1646729) (lf 96766150443016) (lf 1646729) (lf 1646729)) (lf 1728691)) (node (node (lf 1253401) (lf 139651064365182) (lf 1253401) (lf 1253401)) (node (lf 105564995961000) (lf 806222408020246540) (lf 105564995961000) (lf 105564995961000)) (node (lf 1744981) (lf 7674512145478718750734) (lf 1744981) (lf 1744981)) (lf 139105000128700)) (node (node (lf 103914654638221) (lf 92369177608216) (lf 103914654638221) (lf 103914654638221)) (node (lf 12416524441) (lf 1062947928283119636) (lf 12416524441) (lf 12416524441)) (node (lf 140202833862815) (lf 103364428267546) (lf 140202833862815) (lf 140202833862815)) (lf 3227925))) (node (node (node (lf 11074117765) (lf 3490133) (lf 11074117765) (lf 11074117765)) (node (lf 1315106069458231330) (lf 15033303136) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 106115691421857) (lf 114361222824016) (lf 106115691421857) (lf 106115691421857)) (node (lf 1941613) (lf 8707863116264642429008) (lf 1941613) (lf 1941613))) (node (node (lf 5570256915) (lf 14228676692) (lf 5570256915) (lf 5570256915)) (node (lf 103915728511141) (lf 109962706419784) (lf 103915728511141) (lf 103915728511141)) (node (lf 1925339) (lf 5903597691702104670220) (lf 1925339) (lf 1925339)) (lf 16980549813)) (node (node (lf 88520954912905) (lf 900827140340645946) (lf 88520954912905) (lf 88520954912905)) (node (lf 93091568025198314593337364) (lf 882803942651101196) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967038163) (lf 96766553096206) (lf 14967038163) (lf 14967038163)) (lf 70927023808577)) (node (node (lf 52228882915343) (lf 102265050841116) (lf 52228882915343) (lf 52228882915343)) (node (lf 9224227824150620029082) (lf 1062947928685772826) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025113761) (lf 90170691190816) (lf 123710025113761) (lf 123710025113761)) (lf 3326241))) (node (node (node (lf 11208351879) (lf 3539301) (lf 11208351879) (lf 11208351879)) (node (lf 6912548903) (lf 774711505353768988) (lf 6912548903) (lf 6912548903)) (node (lf 55531042054213) (lf 5903588682303826657288) (lf 55531042054213) (lf 55531042054213)) (lf 17114685615)) (node (node (lf 46732801187861) (lf 1135014318682636312) (lf 46732801187861) (lf 46732801187861)) (node (lf 1433647) (lf 1117015860944175200) (lf 1433647) (lf 1433647)) (node (lf 6375989263) (lf 6493974566855176880140) (lf 6375989263) (lf 6375989263)) (lf 13872528070710259515448)) (node (node (lf 10404224882845128286226) (lf 1135017070347386952) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 93696104730989123072213014) (lf 76974404853772) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711950537) (lf 7674539170375017906196) (lf 16711950537) (lf 16711950537)) (lf 3162371)) (node (node (lf 105014032031887) (lf 95668786282536) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557187741) (lf 1062947929088426016) (lf 106115557187741) (lf 106115557187741)) (node (lf 64328745918533) (lf 129753110380576) (lf 64328745918533) (lf 64328745918533)) (lf 3309867))) (node (node (node (lf 900812294652502150) (lf 3359091) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 22542605918217) (lf 7379562406379015110684) (lf 22542605918217) (lf 22542605918217)) (node (lf 1468229559387750406) (lf 81372987424776) (lf 1468229559387750406) (lf 1468229559387750406)) (lf 958515)) (node (node (lf 7822230220957885309060) (lf 1116999920575774750) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1450033) (lf 666607519627640840) (lf 1450033) (lf 1450033)) (node (lf 114912791199944) (lf 792710508821479436) (lf 114912791199944) (lf 114912791199944)) (lf 17114816699)) (node (node (lf 33537319477275) (lf 1144037463741677664) (lf 33537319477275) (lf 33537319477275)) (node (lf 1515577) (lf 135799216537614) (lf 1515577) (lf 1515577)) (node (lf 16846151899) (lf 114359142055956) (lf 16846151899) (lf 16846151899)) (lf 3326217)) (node (node (lf 10625612834976808796184) (lf 17047060606) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139100905906333) (lf 90168544387108) (lf 139100905906333) (lf 139100905906333)) (node (lf 130307497435301) (lf 11006902308) (lf 130307497435301) (lf 130307497435301)) (lf 3359035)))) (node (node (node (node (lf 1597575) (lf 3244363) (lf 1597575) (lf 1597575)) (node (lf 303139) (lf 123158187999296) (lf 303139) (lf 303139)) (node (lf 17114325167) (lf 999906881429028932) (lf 17114325167) (lf 17114325167)) (node (lf 136354878521512) (lf 12617515068) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 1216014783430770703) (lf 3309953) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416524453) (lf 98967590142004) (lf 12416524453) (lf 12416524453)) (node (lf 181426532859982) (lf 8707745983091911983112) (lf 181426532859982) (lf 181426532859982)) (lf 8121131093)) (node (node (lf 18143619751945) (lf 1008913530592428078) (lf 18143619751945) (lf 18143619751945)) (node (lf 483379) (lf 720652909616037900) (lf 483379) (lf 483379)) (node (lf 14295916741) (lf 6051252710184853962766) (lf 14295916741) (lf 14295916741)) (lf 2089087)) (node (node (lf 846764701413228692) (lf 102264782405656) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1531963) (lf 806232304564568090) (lf 1531963) (lf 1531963)) (node (lf 9371954918371161194654) (lf 882790197950447642) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3408153))) (node (node (node (lf 13221798021) (lf 3473751) (lf 13221798021) (lf 13221798021)) (node (lf 99517413531813) (lf 15435956326) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115557105825) (lf 14899142750) (lf 106115557105825) (lf 106115557105825)) (node (lf 1639378441600868458) (lf 14899216478) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 14161191059) (lf 15302418532) (lf 14161191059) (lf 14161191059)) (node (lf 130304812916909) (lf 1008905280094470196) (lf 130304812916909) (lf 130304812916909)) (node (lf 15906513101) (lf 8707502790911056789516) (lf 15906513101) (lf 15906513101)) (lf 9298276040562678857908)) (node (node (lf 10268876937) (lf 954870336271843392) (lf 10268876937) (lf 10268876937)) (node (lf 101716973625493) (lf 936825696293617676) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711868629) (lf 107761669537806) (lf 16711868629) (lf 16711868629)) (lf 70926889590897)) (node (node (lf 86441664369572614550798358) (lf 10469900316) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35738222026805) (lf 738678307805233184) (lf 35738222026805) (lf 35738222026805)) (node (lf 7181475939) (lf 96767761055776) (lf 7181475939) (lf 7181475939)) (lf 3260709))) (node (node (node (lf 40134926082057) (lf 3457383) (lf 40134926082057) (lf 40134926082057)) (node (lf 11342766243) (lf 810742501396086812) (lf 11342766243) (lf 11342766243)) (node (lf 178127595274309) (lf 7674476113383164837896) (lf 178127595274309) (lf 178127595274309)) (lf 139653682086094)) (node (node (lf 10182981059645553156114) (lf 878300893853155356) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 34637904994319) (lf 1144050653250650224) (lf 34637904994319) (lf 34637904994319)) (node (lf 1827023) (lf 87970325725196) (lf 1827023) (lf 1827023)) (lf 16712114361)) (node (node (lf 10404369013426501148690) (lf 1035944475614822484) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1515671) (lf 806234502782550030) (lf 1515671) (lf 1515671)) (node (lf 1117015867253227672) (lf 7674566191972782178324) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 3293443)) (node (node (lf 122608365592719) (lf 136350717116456) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100906021045) (lf 846775147242684452) (lf 139100906021045) (lf 139100906021045)) (node (lf 13134604257418382426148) (lf 8191147092427720228900) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3211569))) (node (node (node (lf 1269899) (lf 3539315) (lf 1269899) (lf 1269899)) (node (lf 31338833158153) (lf 900805694897848348) (lf 31338833158153) (lf 31338833158153)) (node (lf 4899512329) (lf 84671522357256) (lf 4899512329) (lf 4899512329)) (lf 2023669)) (node (node (lf 5838675991) (lf 954870334661230632) (lf 5838675991) (lf 5838675991)) (node (lf 62126769446953) (lf 806241099449761800) (lf 62126769446953) (lf 62126769446953)) (node (lf 5839167571) (lf 882782501369053196) (lf 5839167571) (lf 5839167571)) (lf 2072701)) (node (node (lf 18143888187405) (lf 1144039662764933220) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362543145) (lf 882803943187972116) (lf 4362543145) (lf 4362543145)) (node (lf 1126021967331868826) (lf 122055723565076) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3260685)) (node (node (lf 10625756967207516209176) (lf 109962840309806) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9298023808194401632412) (lf 12013928496) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1892579) (lf 103365904662576) (lf 1892579) (lf 1892579)) (lf 3195197))))) (node (node (node (node (node (lf 286727) (lf 3178821) (lf 286727) (lf 286727)) (node (lf 123708011454623) (lf 109963242962996) (lf 123708011454623) (lf 123708011454623)) (node (lf 4228341791) (lf 882808893070671932) (lf 4228341791) (lf 4228341791)) (node (lf 16711999689) (lf 114361021104176) (lf 16711999689) (lf 16711999689))) (node (node (lf 17985404941) (lf 3449251) (lf 17985404941) (lf 17985404941)) (node (lf 10920724719606218129416) (lf 9372062967922403770396) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 114912455598217) (lf 87970057289736) (lf 114912455598217) (lf 114912455598217)) (lf 2023651)) (node (node (lf 10268893319) (lf 1144021519011135528) (lf 10268893319) (lf 10268893319)) (node (lf 106114751783085) (lf 9127223304) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107586579) (lf 122055186694156) (lf 6107586579) (lf 6107586579)) (lf 70926889492541)) (node (node (lf 88521223397517) (lf 136352529055856) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526453) (lf 9932529684) (lf 12953526453) (lf 12953526453)) (node (lf 53332690001951) (lf 87971265249306) (lf 53332690001951) (lf 53332690001951)) (lf 3244303))) (node (node (node (lf 1597603) (lf 3211601) (lf 1597603) (lf 1597603)) (node (lf 15235063971) (lf 139650862661696) (lf 15235063971) (lf 15235063971)) (node (lf 35738356162593) (lf 16577593424) (lf 35738356162593) (lf 35738356162593)) (node (lf 876643) (lf 129755526299716) (lf 876643) (lf 876643))) (node (node (lf 927837191354310794) (lf 13087604776) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12416524425) (lf 102266125025338) (lf 12416524425) (lf 12416524425)) (node (lf 1679499) (lf 936823497874341896) (lf 1679499) (lf 1679499)) (lf 7852564533)) (node (node (lf 10330428900450345598984) (lf 900827139937992756) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1466531) (lf 738667312688955404) (lf 1466531) (lf 1466531)) (node (lf 16443416725) (lf 8707583856803861233678) (lf 16443416725) (lf 16443416725)) (lf 1148555360443547838)) (node (node (lf 18144022454287) (lf 10201464856) (lf 18144022454287) (lf 18144022454287)) (node (lf 8254873627) (lf 882790197346467866) (lf 8254873627) (lf 8254873627)) (node (lf 70925010329681) (lf 122056126218266) (lf 70925010329681) (lf 70925010329681)) (lf 3244315))) (node (node (node (lf 122887) (lf 3440993) (lf 122887) (lf 122887)) (node (lf 8412526040113757855906) (lf 139654620758136) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 869299194305052832) (lf 16577822828) (lf 869299194305052832) (lf 869299194305052832)) (lf 139104127590573)) (node (node (lf 15944596496403) (lf 17047249022) (lf 15944596496403) (lf 15944596496403)) (node (lf 130304812884109) (lf 9298167925027583557696) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062963875027648652) (lf 81373255860236) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 974935)) (node (node (lf 12416393353) (lf 1116999922857476160) (lf 12416393353) (lf 12416393353)) (node (lf 6936804533563976614036) (lf 16577036300) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430052505) (lf 936826796409225230) (lf 14430052505) (lf 14430052505)) (lf 70926889394241)) (node (node (lf 88521357582479) (lf 95668115193886) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570810909) (lf 936836691409895456) (lf 68723570810909) (lf 68723570810909)) (node (lf 15504007331) (lf 8707745996286051516448) (lf 15504007331) (lf 15504007331)) (lf 3457321))) (node (node (node (lf 92919001325703) (lf 3244397) (lf 92919001325703) (lf 92919001325703)) (node (lf 15503515811) (lf 6862999529118679597084) (lf 15503515811) (lf 15503515811)) (node (lf 8412634141899923931268) (lf 78074452492296) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1144042963649282222)) (node (node (lf 117110136316053) (lf 1008913529384468508) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702695) (lf 630578718045208584) (lf 11879702695) (lf 11879702695)) (node (lf 1513262256791076936) (lf 90169349013516) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 8255266875)) (node (node (lf 8043492070650799079562) (lf 117660831318102) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564839) (lf 9529876494) (lf 1564839) (lf 1564839)) (node (lf 6376087635) (lf 90169885884436) (lf 6376087635) (lf 6376087635)) (lf 3547567)) (node (node (lf 8191210140627843072142) (lf 12483657786) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139101174472885) (lf 12013830180) (lf 139101174472885) (lf 139101174472885)) (node (lf 15369789605) (lf 882795695508586532) (lf 15369789605) (lf 15369789605)) (lf 3473717)))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 1138821) (lf 1138821)) (node (lf 1008894837821505688) (lf 105565599039546) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12953575599) (lf 1062952878165819452) (lf 12953575599) (lf 12953575599)) (node (lf 16711983273) (lf 11812208688) (lf 16711983273) (lf 16711983273))) (node (node (lf 918828891447050372) (lf 3187075) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318121824393) (lf 864785697058848798) (lf 97318121824393) (lf 97318121824393)) (node (lf 1712329) (lf 7674584199774221926408) (lf 1712329) (lf 1712329)) (lf 2056371)) (node (node (lf 14429708439) (lf 123158389948512) (lf 14429708439) (lf 14429708439)) (node (lf 864788446912544936) (lf 999897532694511624) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14430134419) (lf 1062926486464200716) (lf 14430134419) (lf 14430134419)) (lf 139104664527037)) (node (node (lf 103914386186381) (lf 1144050657881211000) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953526441) (lf 999897533499818004) (lf 12953526441) (lf 12953526441)) (node (lf 69825364418591) (lf 7231916395095520575514) (lf 69825364418591) (lf 69825364418591)) (lf 3358995))) (node (node (node (lf 11074084997) (lf 3375445) (lf 11074084997) (lf 11074084997)) (node (lf 55528894275619) (lf 139651399532616) (lf 55528894275619) (lf 55528894275619)) (node (lf 70922862567457) (lf 1112511167710609488) (lf 70922862567457) (lf 70922862567457)) (node (lf 16846266603) (lf 122059750096976) (lf 16846266603) (lf 16846266603))) (node (node (lf 1812111379) (lf 13087752250) (lf 1812111379) (lf 1812111379)) (node (lf 163834346455074) (lf 1135012670757371968) (lf 163834346455074) (lf 163834346455074)) (node (lf 1695883) (lf 8707863076682223829000) (lf 1695883) (lf 1695883)) (lf 16712114357)) (node (node (lf 88520954929289) (lf 1116999922052169780) (lf 88520954929289) (lf 88520954929289)) (node (lf 33538661720085) (lf 792710508217499660) (lf 33538661720085) (lf 33538661720085)) (node (lf 6376054867) (lf 90169483231246) (lf 6376054867) (lf 6376054867)) (lf 70927023841345)) (node (node (lf 34636831121423) (lf 86871887822876) (lf 34636831121423) (lf 34636831121423)) (node (lf 138001528610971) (lf 10335739930) (lf 138001528610971) (lf 138001528610971)) (node (lf 1585337444088922144) (lf 6493992592248802672672) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3440927))) (node (node (node (lf 10134560903) (lf 3391845) (lf 10134560903) (lf 10134560903)) (node (lf 8412526040113757855876) (lf 1135001674298916888) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1728707) (lf 1062971569863491678) (lf 1728707) (lf 1728707)) (lf 1067481769849749676)) (node (node (lf 29139004497941) (lf 878300893584719896) (lf 29139004497941) (lf 29139004497941)) (node (lf 1062952877965025420) (lf 8412724213885960978504) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5436465167) (lf 84671790792716) (lf 5436465167) (lf 5436465167)) (lf 2023639)) (node (node (lf 50031738724379) (lf 1008916280780783688) (lf 50031738724379) (lf 50031738724379)) (node (lf 9002857884217955877012) (lf 1112518859728715788) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101239449) (lf 1062927585975828494) (lf 15101239449) (lf 15101239449)) (lf 70926084087873)) (node (node (lf 122608365609119) (lf 10604118046) (lf 122608365609119) (lf 122608365609119)) (node (lf 11658900736126696718364) (lf 10738393120) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 59930162520133) (lf 8707800039481580060704) (lf 59930162520133) (lf 59930162520133)) (lf 3195179))) (node (node (node (lf 900803497552822404) (lf 3285391) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8486285992611741450374) (lf 9297969746852769595420) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1468229559387799624) (lf 6936642379230459625480) (lf 1468229559387799624) (lf 1468229559387799624)) (lf 70926083956785)) (node (node (lf 7822230220957885309074) (lf 1135014318951071772) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11745419407) (lf 806222407751811080) (lf 11745419407) (lf 11745419407)) (node (lf 123709085556937) (lf 96766418878476) (lf 123709085556937) (lf 123709085556937)) (lf 16980598971)) (node (node (lf 1286173) (lf 123158389456992) (lf 1286173) (lf 1286173)) (node (lf 2023591) (lf 999897533097164814) (lf 2023591) (lf 2023591)) (node (lf 8255135771) (lf 103364025614356) (lf 8255135771) (lf 8255135771)) (lf 3227913)) (node (node (lf 53328528793625) (lf 1409136) (lf 53328528793625) (lf 53328528793625)) (node (lf 103915996946589) (lf 1112511164757819428) (lf 103915996946589) (lf 103915996946589)) (node (lf 16443547845) (lf 936838891037130788) (lf 16443547845) (lf 16443547845)) (lf 3424567)))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 1138823) (lf 1138823)) (node (lf 1008911880453062808) (lf 12483166266) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12819325087) (lf 13154803780) (lf 12819325087) (lf 12819325087)) (node (lf 136354878750888) (lf 114361826410556) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 1215997190170861574) (lf 3441021) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 97318121808009) (lf 837768498280611892) (lf 97318121808009) (lf 97318121808009)) (node (lf 745551) (lf 792708309798223880) (lf 745551) (lf 745551)) (lf 9224480056518695862450)) (node (node (lf 18143619768341) (lf 878300895061114926) (lf 18143619768341) (lf 18143619768341)) (node (lf 105564995944616) (lf 806225706555179020) (lf 105564995944616) (lf 105564995944616)) (node (lf 46734814781461) (lf 81373390077966) (lf 46734814781461) (lf 46734814781461)) (lf 139105000063164)) (node (node (lf 103914386137229) (lf 11543969816) (lf 103914386137229) (lf 103914386137229)) (node (lf 16711622825) (lf 1062930883906732052) (lf 16711622825) (lf 16711622825)) (node (lf 140202699579551) (lf 7674728324857902694426) (lf 140202699579551) (lf 140202699579551)) (lf 3277077))) (node (node (node (lf 13221601413) (lf 3359063) (lf 13221601413) (lf 13221601413)) (node (lf 1315106070263537698) (lf 136354475212896) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 106115691323553) (lf 135803645722704) (lf 106115691323553) (lf 106115691323553)) (node (lf 62129722712165) (lf 999913475076243536) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 82814444134824463330082835) (lf 14362894422) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 97318390243469) (lf 1135017068803883080) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794187) (lf 7231763265011608305676) (lf 1794187) (lf 1794187)) (lf 16443547861)) (node (node (lf 101715631349909) (lf 107214866874426) (lf 101715631349909) (lf 101715631349909)) (node (lf 93091568007182266614972436) (lf 1112496869495832588) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14967038103) (lf 8707655914397899292686) (lf 14967038103) (lf 14967038103)) (lf 70927023743073)) (node (node (lf 52231030431771) (lf 105563585773596) (lf 52231030431771) (lf 52231030431771)) (node (lf 1126003273486450842) (lf 98416626499610) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15101206689) (lf 8707601881097975398432) (lf 15101206689) (lf 15101206689)) (lf 3178789))) (node (node (node (lf 747680011046158471) (lf 3359079) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 3154436131) (lf 756690506821730332) (lf 3154436131) (lf 3154436131)) (node (lf 1459221260487163973) (lf 6051162634893771505672) (lf 1459221260487163973) (lf 1459221260487163973)) (lf 17114652879)) (node (node (lf 10182836931263069331474) (lf 878288799225069596) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 3288719399) (lf 1135030259722092640) (lf 3288719399) (lf 3288719399)) (node (lf 14966989007) (lf 6936696424625011425292) (lf 14966989007) (lf 14966989007)) (lf 1693419988264583224)) (node (node (lf 10404368998033204142098) (lf 1144024269602144328) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1515699) (lf 135799082319884) (lf 1515699) (lf 1515699)) (node (lf 16711950489) (lf 84672327663636) (lf 16711950489) (lf 16711950489)) (lf 3195139)) (node (node (lf 122606218076303) (lf 98967321215016) (lf 122606218076303) (lf 122606218076303)) (node (lf 139101174472891) (lf 1062937480976498720) (lf 139101174472891) (lf 139101174472891)) (node (lf 59930162274341) (lf 10738466848) (lf 59930162274341) (lf 59930162274341)) (lf 3326251))) (node (node (node (lf 900812294652502148) (lf 3391859) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 26940786663433) (lf 8265006121918684200988) (lf 26940786663433) (lf 26940786663433)) (node (lf 1468229559387799558) (lf 8191020976244990836744) (lf 1468229559387799558) (lf 1468229559387799558)) (lf 811091)) (node (node (lf 1237015) (lf 878297596123529256) (lf 1237015) (lf 1237015)) (node (lf 35737416622121) (lf 806229004821676040) (lf 35737416622121) (lf 35737416622121)) (node (lf 123159329751244) (lf 103363488743436) (lf 123159329751244) (lf 123159329751244)) (lf 16846250171)) (node (node (lf 15944730714125) (lf 125357412712548) (lf 15944730714125) (lf 15944730714125)) (node (lf 3825639465) (lf 806232304161914900) (lf 3825639465) (lf 3825639465)) (node (lf 14967070875) (lf 8191291198819703324692) (lf 14967070875) (lf 14967070875)) (lf 3178765)) (node (node (lf 10625756950164884652056) (lf 98967723868206) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 7084401006900703232156) (lf 882803945067020336) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9003074083391570215076) (lf 8707863092075386617892) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440955)))) (node (node (node (node (lf 1204363) (lf 3260747) (lf 1204363) (lf 1204363)) (node (lf 6644080675) (lf 125357211287616) (lf 6644080675) (lf 6644080675)) (node (lf 17114325151) (lf 1062957276212330564) (lf 17114325151) (lf 17114325151)) (node (lf 136354744303784) (lf 114362363281476) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 9961593105864873598982) (lf 13087473688) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 11342749833) (lf 1135006073687605300) (lf 11342749833) (lf 11342749833)) (node (lf 1695949) (lf 882780302345797640) (lf 1695949) (lf 1695949)) (lf 8121131061)) (node (node (lf 31338296188949) (lf 1026927929101942830) (lf 31338296188949) (lf 31338296188949)) (node (lf 417827) (lf 720652914179440652) (lf 417827) (lf 417827)) (node (lf 14295916693) (lf 6936696425724523053070) (lf 14295916693) (lf 14295916693)) (lf 115457138711704186634616894)) (node (node (lf 846764701413228684) (lf 105563317338136) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4228358203) (lf 806234503587856410) (lf 4228358203) (lf 4228358203)) (node (lf 9371954918371161129118) (lf 114359544709146) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3473689))) (node (node (node (lf 1105927) (lf 3490135) (lf 1105927) (lf 1105927)) (node (lf 125905692598437) (lf 16643981424) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115288670369) (lf 16577708126) (lf 106115288670369) (lf 106115288670369)) (node (lf 1639378441399517284) (lf 15838740588) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10403111059) (lf 15436636262) (lf 10403111059) (lf 10403111059)) (node (lf 130304007577741) (lf 900825486107148352) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027432077) (lf 639588121490604044) (lf 14027432077) (lf 14027432077)) (lf 2023543)) (node (node (lf 12416393365) (lf 1008913531800387648) (lf 12416393365) (lf 12416393365)) (node (lf 103915996881045) (lf 1112503466565697548) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430150809) (lf 8707745986390446866446) (lf 14430150809) (lf 14430150809)) (lf 70926889590881)) (node (node (lf 88521357615255) (lf 136349911810076) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723839311931) (lf 846775146974248992) (lf 68723839311931) (lf 68723839311931)) (node (lf 6778806307) (lf 7231970441589584003104) (lf 6778806307) (lf 6778806307)) (lf 3309861))) (node (node (node (lf 1188972293469052934) (lf 3506535) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 11745435815) (lf 900814493943660572) (lf 11745435815) (lf 11745435815)) (node (lf 125908377247941) (lf 76974940848136) (lf 125908377247941) (lf 125908377247941)) (lf 139653682086062)) (node (node (lf 10182981059645553180693) (lf 878304192388087836) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 3154436111) (lf 1144052852273938544) (lf 3154436111) (lf 3154436111)) (node (lf 14966972559) (lf 720652914783420428) (lf 14966972559) (lf 14966972559)) (lf 2039993)) (node (node (lf 87421711769747) (lf 116561319690324) (lf 87421711769747) (lf 87421711769747)) (node (lf 2023609) (lf 806241099852414990) (lf 2023609) (lf 2023609)) (node (lf 1117010369560772760) (lf 87970862596116) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 3318163)) (node (node (lf 7010483411371519295630) (lf 138549740404776) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 103916399599773) (lf 882803944261713956) (lf 103916399599773) (lf 103916399599773)) (node (lf 13134568224772871192612) (lf 7231970443788607258660) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3244337))) (node (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 31339370061833) (lf 9298059818845317169180) (lf 31339370061833) (lf 31339370061833)) (node (lf 5436416009) (lf 8707556831907562078216) (lf 5436416009) (lf 5436416009)) (lf 2056437)) (node (node (lf 5838659603) (lf 1008913530189774888) (lf 5838659603) (lf 5838659603)) (node (lf 1369129474381430824) (lf 846775145363636232) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 6107603027) (lf 114358605185036) (lf 6107603027) (lf 6107603027)) (lf 70926889607277)) (node (node (lf 33537319477269) (lf 126456924340326) (lf 33537319477269) (lf 33537319477269)) (node (lf 8120705081) (lf 1112496870032703508) (lf 8120705081) (lf 8120705081)) (node (lf 1826911) (lf 129752305074196) (lf 1826911) (lf 1826911)) (lf 3293453)) (node (node (lf 88521357631641) (lf 125356003328046) (lf 88521357631641) (lf 88521357631641)) (node (lf 9298023808193998979228) (lf 11812134960) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1892519) (lf 7674728336952530599984) (lf 1892519) (lf 1892519)) (lf 3277117))))) (node (node (node (node (node (lf 286739) (lf 3195205) (lf 286739) (lf 286739)) (node (lf 123708011454621) (lf 116560312827956) (lf 123708011454621) (lf 123708011454621)) (node (lf 4228243487) (lf 12616958003) (lf 4228243487) (lf 4228243487)) (node (lf 16711999657) (lf 8707800048277673082928) (lf 16711999657) (lf 16711999657))) (node (node (lf 112711552966797) (lf 3473785) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318121824421) (lf 9372080982320913285148) (lf 97318121824421) (lf 97318121824421)) (node (lf 1646789) (lf 8707583853505326350344) (lf 1646789) (lf 1646789)) (lf 2023635)) (node (node (lf 10671546515) (lf 107214464712756) (lf 10671546515) (lf 10671546515)) (node (lf 106114751783081) (lf 12013600776) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430150867) (lf 129751768203276) (lf 14430150867) (lf 14430150867)) (lf 14020102025499227619388)) (node (node (lf 103914654638235) (lf 138551552344176) (lf 103914654638235) (lf 103914654638235)) (node (lf 12416622761) (lf 12013699092) (lf 12416622761) (lf 12416622761)) (node (lf 69825364451415) (lf 7231862351899992031258) (lf 69825364451415) (lf 69825364451415)) (lf 3260687))) (node (node (node (lf 7158066364012550996100) (lf 3244369) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1017911383462019235) (lf 13422690376) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 70922862583857) (lf 999913472794427443) (lf 70922862583857) (lf 70922862583857)) (node (lf 1007723) (lf 13154385988) (lf 1007723) (lf 1007723))) (node (node (lf 7600842271574514024582) (lf 1597612) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 6789194545579406164104) (lf 1135009372222488634) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1695939) (lf 122054918258696) (lf 1695939) (lf 1695939)) (lf 16980582645)) (node (node (lf 88520954929301) (lf 954870335466537012) (lf 88520954929301) (lf 88520954929301)) (node (lf 1466515) (lf 1112479277309526028) (lf 1466515) (lf 1466515)) (node (lf 134704470204565) (lf 720654014295048206) (lf 134704470204565) (lf 134704470204565)) (lf 70927023841401)) (node (node (lf 52229017165851) (lf 136349643374616) (lf 52229017165851) (lf 52229017165851)) (node (lf 94905178124558541550665754) (lf 936847139119169562) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332689952801) (lf 129752707727386) (lf 53332689952801) (lf 53332689952801)) (lf 3277083))) (node (node (node (lf 188423) (lf 3490145) (lf 188423) (lf 188423)) (node (lf 8412490009117514285188) (lf 139654889193596) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 869299194036617376) (lf 1048627) (lf 869299194036617376) (lf 869299194036617376)) (lf 130307497500845)) (node (node (lf 29138736029715) (lf 878287699444989976) (lf 29138736029715) (lf 29138736029715)) (node (lf 846773498580074636) (lf 9371972915721065496640) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695823) (lf 6493947545257412608012) (lf 1695823) (lf 1695823)) (lf 2040055)) (node (node (lf 6789122479188201341064) (lf 1135014321366990912) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9002857885867424759972) (lf 999897532962947084) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711868569) (lf 122055320911886) (lf 16711868569) (lf 16711868569)) (lf 70926621089889)) (node (node (lf 122606352326807) (lf 98966650126366) (lf 122606352326807) (lf 122606352326807)) (node (lf 11658630518499585720348) (lf 1112503467907874848) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 15772442787) (lf 882793496485330976) (lf 15772442787) (lf 15772442787)) (lf 3506473))) (node (node (node (lf 110512261111943) (lf 3260781) (lf 110512261111943) (lf 110512261111943)) (node (lf 11745419399) (lf 7084360458003596869660) (lf 11745419399) (lf 11745419399)) (node (lf 8412670170696942895236) (lf 8707502788712033533960) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 70926084186193)) (node (node (lf 117110136348821) (lf 1026927927893983260) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015240155279) (lf 806221308240166920) (lf 105015240155279) (lf 105015240155279)) (node (lf 1513271052884099144) (lf 738667313292935180) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 17114833147)) (node (node (lf 8043618172539944263818) (lf 1117010368419266646) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564823) (lf 12013649934) (lf 1564823) (lf 1564823)) (node (lf 8255168603) (lf 7231916391796985692180) (lf 8255168603) (lf 8255168603)) (lf 3383707)) (node (node (lf 8191210140077751713934) (lf 12886310976) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557073053) (lf 11006828580) (lf 106115557073053) (lf 106115557073053)) (node (lf 16443613413) (lf 114360215797796) (lf 16443613413) (lf 16443613413)) (lf 3522869)))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 1204357) (lf 1204357)) (node (lf 8265006124671624773784) (lf 109963645616186) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12953575583) (lf 936856486645727300) (lf 12953575583) (lf 12953575583)) (node (lf 15369576617) (lf 8707863098672456384560) (lf 15369576617) (lf 15369576617))) (node (node (lf 918828892453707914) (lf 3219847) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11879653543) (lf 8265042151815214858270) (lf 11879653543) (lf 11879653543)) (node (lf 14027399305) (lf 90169080578056) (lf 14027399305) (lf 14027399305)) (lf 1859795)) (node (node (lf 14429642887) (lf 13087637616) (lf 14429642887) (lf 14429642887)) (node (lf 97318457409704) (lf 1062947927477813256) (lf 97318457409704) (lf 97318457409704)) (node (lf 14698569875) (lf 5903624714399380570126) (lf 14698569875) (lf 14698569875)) (lf 139105000128748)) (node (node (lf 88521223348365) (lf 1144052856904466556) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953526425) (lf 1112511163684077588) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862875) (lf 96767358402586) (lf 140202833862875) (lf 140202833862875)) (lf 3178773))) (node (node (node (lf 13221568645) (lf 3391829) (lf 13221568645) (lf 13221568645)) (node (lf 55528894308389) (lf 14227996756) (lf 55528894308389) (lf 55528894308389)) (node (lf 70922862469153) (lf 1062963873282097232) (lf 70922862469153) (lf 70922862469153)) (node (lf 1925347) (lf 129756331606096) (lf 1925347) (lf 1925347))) (node (node (lf 5570207763) (lf 13087801408) (lf 5570207763) (lf 5570207763)) (node (lf 163834346553390) (lf 1144019870012129344) (lf 163834346553390) (lf 163834346553390)) (node (lf 1794243) (lf 999873892657643528) (lf 1794243) (lf 1794243)) (lf 16980549861)) (node (node (lf 10805780631) (lf 1135014320561684532) (lf 10805780631) (lf 10805780631)) (node (lf 64325524299813) (lf 1112485874379390988) (lf 64325524299813) (lf 64325524299813)) (node (lf 6376054807) (lf 738668412804562958) (lf 6376054807) (lf 6376054807)) (lf 70927023808625)) (node (node (lf 52229017165839) (lf 92369446043676) (lf 52229017165839) (lf 52229017165839)) (node (lf 855787295844221082) (lf 16577151002) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101321425) (lf 7231862355198526914592) (lf 15101321425) (lf 15101321425)) (lf 3211553))) (node (node (node (lf 11208302727) (lf 3457381) (lf 11208302727) (lf 11208302727)) (node (lf 1368103) (lf 1116976278525575192) (lf 1368103) (lf 1368103)) (node (lf 1859779) (lf 122057804218462) (lf 1859779) (lf 1859779)) (lf 1135037413930401964)) (node (node (lf 46731190542357) (lf 107212585173016) (lf 46731190542357) (lf 46731190542357)) (node (lf 1062952877763625100) (lf 1117002666804641864) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 778319) (lf 8191048000041778364428) (lf 778319) (lf 778319)) (lf 2039929)) (node (node (lf 50031738740763) (lf 1026930679290298440) (lf 50031738740763) (lf 50031738740763)) (node (lf 516119) (lf 76974404296716) (lf 516119) (lf 516119)) (node (lf 16711852233) (lf 6936669407425293664276) (lf 16711852233) (lf 16711852233)) (lf 116061638510497148659695712)) (node (node (lf 87421577519247) (lf 138549069316126) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557187765) (lf 16577200160) (lf 106115557187765) (lf 106115557187765)) (node (lf 59930162520101) (lf 936836692013875232) (lf 59930162520101) (lf 59930162520101)) (lf 3244331))) (node (node (node (lf 900812293645844612) (lf 3441009) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1384489) (lf 7084387479601361141788) (lf 1384489) (lf 1384489)) (node (lf 1468220762757857286) (lf 7231790284410349322248) (lf 1468220762757857286) (lf 1468220762757857286)) (lf 1657395039200706608)) (node (node (lf 7822230218758660702340) (lf 878300893987373086) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819226767) (lf 666607515064238088) (lf 12819226767) (lf 12819226767)) (node (lf 1008921229322191048) (lf 8191147079233580695564) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 17114816747)) (node (node (lf 18143888236565) (lf 1117015865977405536) (lf 18143888236565) (lf 18143888236565)) (node (lf 2023575) (lf 1062947927880466446) (lf 2023575) (lf 2023575)) (node (lf 12765696389844703002650) (lf 107762072190996) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3260681)) (node (node (lf 53328528777241) (lf 16644407416) (lf 53328528777241) (lf 53328528777241)) (node (lf 139100905971885) (lf 1062947929356861476) (lf 139100905971885) (lf 139100905971885)) (node (lf 16443547813) (lf 122056797306916) (lf 16443547813) (lf 16443547813)) (lf 3473719)))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 1204359) (lf 1204359)) (node (lf 1335331) (lf 138550948364346) (lf 1335331) (lf 1335331)) (node (lf 17114325179) (lf 13154312260) (lf 17114325179) (lf 17114325179)) (node (lf 126459139653800) (lf 122058407919676) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 1216014782356905990) (lf 3359103) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 11879653541) (lf 864790096044884020) (lf 11879653541) (lf 11879653541)) (node (lf 876623) (lf 103363220307976) (lf 876623) (lf 876623)) (lf 8389599349)) (node (node (lf 13745439023113) (lf 878307492130979886) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466419) (lf 666609718650896396) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 666610818766503950) (lf 64327135043605) (lf 64327135043605)) (lf 1139548161054703804)) (node (node (lf 6936696433977169445004) (lf 95667712540696) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16711622809) (lf 1112518860265586708) (lf 16711622809) (lf 16711622809)) (node (lf 9371954918371161194702) (lf 107762474844186) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3227927))) (node (node (node (lf 11074183301) (lf 3408215) (lf 11074183301) (lf 11074183301)) (node (lf 1315106070263562277) (lf 138553498501216) (lf 1315106070263562277) (lf 1315106070263562277)) (node (lf 106115557171377) (lf 14898937907) (lf 106115557171377) (lf 106115557171377)) (node (lf 68727060930661) (lf 1062963869859545168) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10134659219) (lf 15033524320) (lf 10134659219) (lf 10134659219)) (node (lf 130304007577765) (lf 123156845953120) (lf 130304007577765) (lf 130304007577765)) (node (lf 8634058124478226382986) (lf 7674485122781442850828) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 16443547829)) (node (node (lf 10805780629) (lf 1116999922454822970) (lf 10805780629) (lf 10805780629)) (node (lf 103916265447589) (lf 936825693676134412) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108007568553951382) (lf 103363622961166) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 70927023743041)) (node (node (lf 52228882882575) (lf 109961632350236) (lf 52228882882575) (lf 52228882882575)) (node (lf 1126004372998078618) (lf 738678303241830432) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123709957996704) (lf 738678308409212960) (lf 123709957996704) (lf 123709957996704)) (lf 3195173))) (node (node (node (lf 1122313) (lf 3408231) (lf 1122313) (lf 1122313)) (node (lf 3154436103) (lf 9297915703657241051164) (lf 3154436103) (lf 3154436103)) (node (lf 178126521434181) (lf 6493884492663606050824) (lf 178126521434181) (lf 178126521434181)) (lf 17114652847)) (node (node (lf 10182981046451145187346) (lf 878294296783290396) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 4228259887) (lf 9298276029010826690656) (lf 4228259887) (lf 4228259887)) (node (lf 1712335) (lf 7231844329804901122060) (lf 1712335) (lf 1712335)) (lf 1693423836756623416)) (node (node (lf 10404369013426501156891) (lf 963886881576763476) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1564857) (lf 806225706689396750) (lf 1564857) (lf 1564857)) (node (lf 1117015867253227720) (lf 693635715065659412) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 3227907)) (node (node (lf 122608365592731) (lf 102265856147496) (lf 122608365592731) (lf 122608365592731)) (node (lf 103916399665325) (lf 98417029152800) (lf 103916399665325) (lf 103916399665325)) (node (lf 64328208785445) (lf 1062937481580478496) (lf 64328208785445) (lf 64328208785445)) (lf 3440943))) (node (node (node (lf 1155211) (lf 3424627) (lf 1155211) (lf 1155211)) (node (lf 31339370061861) (lf 864776897878818844) (lf 31339370061861) (lf 31339370061861)) (node (lf 1646665) (lf 6051225685288554807304) (lf 1646665) (lf 1646665)) (lf 679987)) (node (node (lf 1677910035) (lf 878300894658461736) (lf 1677910035) (lf 1677910035)) (node (lf 62125695688745) (lf 806232303356608520) (lf 62125695688745) (lf 62125695688745)) (node (lf 123159329751240) (lf 846753704350023692) (lf 123159329751240) (lf 123159329751240)) (lf 16846119099)) (node (node (lf 33537051025429) (lf 1117018065000661092) (lf 33537051025429) (lf 33537051025429)) (node (lf 3825639449) (lf 806234503185203220) (lf 3825639449) (lf 3825639449)) (node (lf 14698569883) (lf 8707800032884510294036) (lf 14698569883) (lf 14698569883)) (lf 3195149)) (node (node (lf 10625756967207516225564) (lf 102266258800686) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9298023808194401697964) (lf 1112503468981616688) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1892455) (lf 999889285820432420) (lf 1892455) (lf 1892455)) (lf 3522875)))) (node (node (node (node (lf 1335435) (lf 3293515) (lf 1335435) (lf 1335435)) (node (lf 319523) (lf 12885819456) (lf 319523) (lf 319523)) (node (lf 9371810785588751483038) (lf 13959299123) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1925227) (lf 8191291225207982391364) (lf 1925227) (lf 1925227))) (node (node (lf 96217938911367) (lf 10470121500) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716705222793) (lf 864793394579767354) (lf 101716705222793) (lf 101716705222793)) (node (lf 1679555) (lf 114358336749576) (lf 1679555) (lf 1679555)) (lf 8389566565)) (node (node (lf 31337759285257) (lf 107214061568046) (lf 31337759285257) (lf 31337759285257)) (node (lf 417811) (lf 1112477078286237708) (lf 417811) (lf 417811)) (node (lf 117112149942421) (lf 7231844330904412749838) (lf 117112149942421) (lf 117112149942421)) (lf 17114816735)) (node (node (lf 846763051944411276) (lf 109961363914776) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094124059) (lf 806241100657721370) (lf 4094124059) (lf 4094124059)) (node (lf 9371954918370892693662) (lf 8191291202118238208026) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3490073))) (node (node (node (lf 1006706695) (lf 3539287) (lf 1006706695) (lf 1006706695)) (node (lf 125906229469349) (lf 16912449648) (lf 125906229469349) (lf 125906229469349)) (node (lf 7121298999747529801888) (lf 15838576691) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1639378441600868452)) (node (node (lf 14161240211) (lf 1597552) (lf 14161240211) (lf 14161240211)) (node (lf 103915460010125) (lf 9150485886046581620800) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906480325) (lf 6493920523659648335884) (lf 15906480325) (lf 15906480325)) (lf 991351)) (node (node (lf 101715631349897) (lf 1026927930309902400) (lf 101715631349897) (lf 101715631349897)) (node (lf 134702859460773) (lf 9395658764) (lf 134702859460773) (lf 134702859460773)) (node (lf 16711950551) (lf 882783600880680974) (lf 16711950551) (lf 16711950551)) (lf 70926889590849)) (node (node (lf 88521357615247) (lf 138548935098396) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570860085) (lf 882803943993278496) (lf 68723570860085) (lf 68723570860085)) (node (lf 7181492323) (lf 103364830920736) (lf 7181492323) (lf 7181492323)) (lf 3326245))) (node (node (node (lf 1188989885655097350) (lf 3539303) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 11342766215) (lf 1026915283510263836) (lf 11342766215) (lf 11342766215)) (node (lf 125908377182341) (lf 630578723212591112) (lf 125908377182341) (lf 125908377182341)) (lf 128658297176238)) (node (node (lf 117108525670547) (lf 878307490923020316) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243471) (lf 135799081689100) (lf 4228243471) (lf 4228243471)) (node (lf 1695887) (lf 6493992581253686394892) (lf 1695887) (lf 1695887)) (lf 2056315)) (node (node (lf 102815008792731) (lf 1117009268907638868) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564851) (lf 846775145766289422) (lf 1564851) (lf 1564851)) (node (lf 1117015867253129368) (lf 8707583860102396117012) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 3326211)) (node (node (lf 8191075032088930599054) (lf 139649252048936) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139100906021037) (lf 936847139790258212) (lf 139100906021037) (lf 139100906021037)) (node (lf 13134604257418382180388) (lf 103365099356196) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3309873))) (node (node (node (lf 17985404941) (lf 3375481) (lf 17985404941) (lf 17985404941)) (node (lf 10920724719606218145828) (lf 9298167905236374257692) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 44535120437257) (lf 693629117995892744) (lf 44535120437257) (lf 44535120437257)) (lf 2007251)) (node (node (lf 5838725143) (lf 107213658914856) (lf 5838725143) (lf 5838725143)) (node (lf 1369155862660497448) (lf 882803942382665736) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 5704933395) (lf 8191291194421656813580) (lf 5704933395) (lf 5704933395)) (lf 70926889607229)) (node (node (lf 33537319477261) (lf 1117019164512288870) (lf 33537319477261) (lf 33537319477261)) (node (lf 3825541145) (lf 936847138716516372) (lf 3825541145) (lf 3825541145)) (node (lf 53332690034775) (lf 9933160468) (lf 53332690034775) (lf 53332690034775)) (lf 3326221)) (node (node (lf 106113677910173) (lf 11677859886) (lf 106113677910173) (lf 106113677910173)) (node (lf 1564735) (lf 16577331248) (lf 1564735) (lf 1564735)) (node (lf 16711999717) (lf 107763951239216) (lf 16711999717) (lf 16711999717)) (lf 3309885))))) (node (node (node (node (node (lf 141839281831942) (lf 3227973) (lf 141839281831942) (lf 141839281831942)) (node (lf 123708011454617) (lf 123157382692916) (lf 123708011454617) (lf 123708011454617)) (node (lf 8523341871) (lf 12617932860) (lf 8523341871) (lf 8523341871)) (node (lf 15503794345) (lf 122057602613296) (lf 15503794345) (lf 15503794345))) (node (node (lf 774704907278172292) (lf 3506553) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 92919941079177) (lf 783720903766032414) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490495625) (lf 720650715760164872) (lf 13490495625) (lf 13490495625)) (lf 2056419)) (node (node (lf 14429642899) (lf 107214867365946) (lf 14429642899) (lf 14429642899)) (node (lf 106114751766697) (lf 9127780360) (lf 106114751766697) (lf 106114751766697)) (node (lf 14698586323) (lf 9396289548) (lf 14698586323) (lf 14698586323)) (lf 14020102025498824900668)) (node (node (lf 86322065875085) (lf 139651063988336) (lf 86322065875085) (lf 86322065875085)) (node (lf 12416622745) (lf 9933086740) (lf 12416622745) (lf 12416622745)) (node (lf 52232909938719) (lf 7674584209669826576410) (lf 52232909938719) (lf 52232909938719)) (lf 3293455))) (node (node (node (lf 9463472261) (lf 3293521) (lf 9463472261) (lf 9463472261)) (node (lf 1351717) (lf 136352864600136) (lf 1351717) (lf 1351717)) (node (lf 35738221944865) (lf 999913478498795600) (lf 35738221944865) (lf 35738221944865)) (node (lf 1941739) (lf 8707863109667572662340) (lf 1941739) (lf 1941739))) (node (node (lf 1204243) (lf 13087653934) (lf 1204243) (lf 1204243)) (node (lf 3959808035) (lf 900825490133680192) (lf 3959808035) (lf 3959808035)) (node (lf 1794255) (lf 129751499767816) (lf 1794255) (lf 1794255)) (lf 16712114405)) (node (node (lf 84122774184073) (lf 1008913530995081268) (lf 84122774184073) (lf 84122774184073)) (node (lf 1482805) (lf 792710503654096908) (lf 1482805) (lf 1482805)) (node (lf 1098995421161226388) (lf 7231862345302922264590) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 70927023841393)) (node (node (lf 18144022421519) (lf 138548666662936) (lf 18144022421519) (lf 18144022421519)) (node (lf 105016045559963) (lf 10335182874) (lf 105016045559963) (lf 105016045559963)) (node (lf 70925010329633) (lf 10335813658) (lf 70925010329633) (lf 70925010329633)) (lf 3293467))) (node (node (node (lf 319495) (lf 3514795) (lf 319495) (lf 319495)) (node (lf 8412526037914533249156) (lf 9297861658262689251352) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 869298094524989600) (lf 1466496) (lf 869298094524989600) (lf 869298094524989600)) (lf 1135037413930598604)) (node (node (lf 46730922074131) (lf 878294296514854936) (lf 46730922074131) (lf 46730922074131)) (node (lf 1062952877965025444) (lf 1116998268758130752) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 663631) (lf 7231817308207136849932) (lf 663631) (lf 663631)) (lf 2089207)) (node (node (lf 1269787) (lf 1144021520621748288) (lf 1269787) (lf 1269787)) (node (lf 9002857885867424759956) (lf 1112511163147206668) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101239497) (lf 129751902421006) (lf 15101239497) (lf 15101239497)) (lf 70926621089857)) (node (node (lf 105014166282383) (lf 102265185058846) (lf 105014166282383) (lf 105014166282383)) (node (lf 11658900736126696767516) (lf 10737836064) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 8634112179769926238370) (lf 114359947362336) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3522857))) (node (node (node (lf 92919001325701) (lf 3309933) (lf 92919001325701) (lf 92919001325701)) (node (lf 15503581351) (lf 7379508363183486566428) (lf 15503581351) (lf 15503581351)) (node (lf 8412670172895966150788) (lf 639585922467348488) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 70926084186161)) (node (node (lf 6641530511650192507012) (lf 107212853608476) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819243183) (lf 630578722608611336) (lf 12819243183) (lf 12819243183)) (node (lf 1513271053890756686) (lf 7231916387398939181068) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16980599019)) (node (node (lf 8043618171440365453450) (lf 1135024766928781398) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 2023615) (lf 9530433550) (lf 2023615) (lf 2023615)) (node (lf 6376087579) (lf 96766955749396) (lf 6376087579) (lf 6376087579)) (lf 3178761)) (node (node (lf 1318945) (lf 13423181896) (lf 1318945) (lf 1318945)) (node (lf 139101174472877) (lf 16577232932) (lf 139101174472877) (lf 139101174472877)) (node (lf 15906676933) (lf 8191291207615796346916) (lf 15906676933) (lf 15906676933)) (lf 3359031)))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 1335429) (lf 1335429)) (node (lf 1008911880453079196) (lf 123157785346106) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 17114341567) (lf 1112503470323793988) (lf 17114341567) (lf 17114341567)) (node (lf 16711753897) (lf 999895882890199088) (lf 16711753897) (lf 16711753897))) (node (node (lf 7527046286980775231620) (lf 3391869) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11342766217) (lf 900806794409476126) (lf 11342766217) (lf 11342766217)) (node (lf 14027399305) (lf 738665114269679624) (lf 14027399305) (lf 14027399305)) (lf 1859763)) (node (node (lf 7895918115861830975622) (lf 136352529481848) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105564995961004) (lf 98415418540040) (lf 105564995961004) (lf 105564995961004)) (node (lf 8043744303020015894674) (lf 7231790287708884205582) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1139548161054703804)) (node (node (lf 103914654638229) (lf 85772107743256) (lf 103914654638229) (lf 103914654638229)) (node (lf 16711688377) (lf 1062930883168067604) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862871) (lf 7231970438291049119770) (lf 140202833862871) (lf 140202833862871)) (lf 3195157))) (node (node (node (lf 10000375941) (lf 3473749) (lf 10000375941) (lf 10000375941)) (node (lf 1315079681179164706) (lf 14362214486) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 106115691421873) (lf 1112518864292118608) (lf 106115691421873) (lf 106115691421873)) (node (lf 2056427) (lf 13959692368) (lf 2056427) (lf 2056427))) (node (node (lf 1812127763) (lf 13423370312) (lf 1812127763) (lf 1812127763)) (node (lf 163834346553378) (lf 963880282963492936) (lf 163834346553378) (lf 163834346553378)) (node (lf 1925315) (lf 1062924287440945160) (lf 1925315) (lf 1925315)) (lf 16980549845)) (node (node (lf 10268893321) (lf 1144021519816441908) (lf 10268893321) (lf 10268893321)) (node (lf 93091568025198314593337380) (lf 1112492471449255948) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12618104422856248672278) (lf 7231916388498450808846) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 70927023808609)) (node (node (lf 52231030448159) (lf 11544002588) (lf 52231030448159) (lf 52231030448159)) (node (lf 1126004373065261234) (lf 999897533902471194) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15101321377) (lf 7674584212968361459744) (lf 15101321377) (lf 15101321377)) (lf 3277089))) (node (node (node (lf 10134610055) (lf 3506533) (lf 10134610055) (lf 10134610055)) (node (lf 3154452519) (lf 1134990677303492632) (lf 3154452519) (lf 3154452519)) (node (lf 1613893) (lf 129754385612908) (lf 1613893) (lf 1613893)) (lf 1135037413527748780)) (node (node (lf 46732801155093) (lf 1116999920173121560) (lf 46732801155093) (lf 46732801155093)) (node (lf 8707709976289488437388) (lf 1144024264971518024) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 647183) (lf 6051252709085342334988) (lf 647183) (lf 647183)) (lf 1693423836756623476)) (node (node (lf 50031738707987) (lf 109964249923656) (lf 50031738707987) (lf 50031738707987)) (node (lf 319511) (lf 98415686975500) (lf 319511) (lf 319511)) (node (lf 16711852185) (lf 7231817312605183361044) (lf 16711852185) (lf 16711852185)) (lf 116061638501487749844697152)) (node (node (lf 122606218076311) (lf 11544100904) (lf 122606218076311) (lf 122606218076311)) (node (lf 106115557187757) (lf 1062937480237834272) (lf 106115557187757) (lf 106115557187757)) (node (lf 55531981545509) (lf 122056528871456) (lf 55531981545509) (lf 55531981545509)) (lf 3260715))) (node (node (node (lf 7379454317793297612932) (lf 3482023) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26940786663461) (lf 9297996768450533867548) (lf 26940786663461) (lf 26940786663461)) (node (lf 1468229558850879494) (lf 7674512142180183867400) (lf 1468229558850879494) (lf 1468229558850879494)) (lf 958563)) (node (node (lf 7822230220957683957892) (lf 107212987826206) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 855780697969049742) (lf 806225706286743560) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1008921229322191048) (lf 8707655913298387664908) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 17114816731)) (node (node (lf 18143888236557) (lf 1135030264486920288) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076653869361316282518) (lf 98415821193230) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967070931) (lf 882786899415564308) (lf 14967070931) (lf 14967070931)) (lf 3293449)) (node (node (lf 53330676293657) (lf 16912842876) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100905971869) (lf 90168543830052) (lf 139100905971869) (lf 139100905971869)) (node (lf 15369543845) (lf 129753378816036) (lf 15369543845) (lf 15369543845)) (lf 3522871)))) (node (node (node (node (lf 1335431) (lf 3195211) (lf 1335431) (lf 1335431)) (node (lf 2617548835) (lf 109964048269376) (lf 2617548835) (lf 2617548835)) (node (lf 12819226783) (lf 16577495108) (lf 12819226783) (lf 12819226783)) (node (lf 1117019166727536808) (lf 129754989428796) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 1216014783430647814) (lf 3383707) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 101716168319113) (lf 1008905284121002036) (lf 101716168319113) (lf 101716168319113)) (node (lf 876635) (lf 107761266884616) (lf 876635) (lf 876635)) (lf 8121131109)) (node (node (lf 18143619768329) (lf 954870335063883822) (lf 18143619768329) (lf 18143619768329)) (node (lf 434227) (lf 1112470481216372748) (lf 434227) (lf 434227)) (node (lf 1531287650685304852) (lf 84671925010446) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 139104597409980)) (node (node (lf 720662262378037388) (lf 98966247473176) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 9150449853405299277976) (lf 98416223846420) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8265145767599913156766) (lf 8707745992987516633114) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3375385))) (node (node (node (lf 13221666949) (lf 3424599) (lf 13221666949) (lf 13221666949)) (node (lf 99517413499043) (lf 139653010145376) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557171361) (lf 14899634270) (lf 106115557171361) (lf 106115557171361)) (node (lf 1639371844329750628) (lf 129757271130206) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 10403094675) (lf 15033983072) (lf 10403094675) (lf 10403094675)) (node (lf 103915728511117) (lf 1135030262943416416) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027432133) (lf 78074720927756) (lf 14027432133) (lf 14027432133)) (lf 16443416757)) (node (node (lf 101715094446217) (lf 1144021520219095098) (lf 101715094446217) (lf 101715094446217)) (node (lf 103916265447573) (lf 936847138179645452) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430150857) (lf 7674728318260832927758) (lf 14430150857) (lf 14430150857)) (lf 70927023611969)) (node (node (lf 52231030431759) (lf 123155772080156) (lf 52231030431759) (lf 52231030431759)) (node (lf 1548349) (lf 806234503990509600) (lf 1548349) (lf 1548349)) (node (lf 6913040483) (lf 7674638256163890004000) (lf 6913040483) (lf 6913040483)) (lf 3227941))) (node (node (node (lf 22541666164743) (lf 3424615) (lf 22541666164743) (lf 22541666164743)) (node (lf 6912598055) (lf 783720903631814684) (lf 6912598055) (lf 6912598055)) (node (lf 178127595176005) (lf 7231754255613330292744) (lf 178127595176005) (lf 178127595176005)) (lf 17114456239)) (node (node (lf 10182981059645284720658) (lf 107213927710748) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 3288719375) (lf 1135043453861691504) (lf 3288719375) (lf 3288719375)) (node (lf 14027448463) (lf 7674566187574735667212) (lf 14027448463) (lf 14027448463)) (lf 2040053)) (node (node (lf 10404369013426366930962) (lf 1008922877850550356) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1515687) (lf 806232303759261710) (lf 1515687) (lf 1515687)) (node (lf 1008923978503880856) (lf 7231844334202947633172) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3252619)) (node (node (lf 122606218043535) (lf 105564391079976) (lf 122606218043535) (lf 122606218043535)) (node (lf 103916399665309) (lf 135800424497184) (lf 103916399665309) (lf 103916399665309)) (node (lf 13134604257418382426180) (lf 96768029491236) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3178801))) (node (node (node (lf 1171595) (lf 3506547) (lf 1171595) (lf 1171595)) (node (lf 26940786647049) (lf 9298023790048298139676) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436416069) (lf 7674539163777948139528) (lf 5436416069) (lf 5436416069)) (lf 111830139851395718072385586)) (node (node (lf 2080579607) (lf 878307491728326696) (lf 2080579607) (lf 2080579607)) (node (lf 62126769446959) (lf 806234502379896840) (lf 62126769446959) (lf 62126769446959)) (node (lf 123159329734856) (lf 107761535320076) (lf 123159329734856) (lf 123159329734856)) (lf 9372081034554964132026)) (node (node (lf 33537051025421) (lf 1135032463510175844) (lf 33537051025421) (lf 33537051025421)) (node (lf 8120639541) (lf 806241100255068180) (lf 8120639541) (lf 8120639541)) (node (lf 16846119067) (lf 936830094944108564) (lf 16846119067) (lf 16846119067)) (lf 3244301)) (node (node (lf 10625756967207516225560) (lf 105564793733166) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 9298023808194401697948) (lf 11811577904) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1612353544697692198) (lf 7231970450385677025328) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3178813)))) (node (node (node (node (lf 1335443) (lf 3342667) (lf 1335443) (lf 1335443)) (node (lf 811043) (lf 136352327729216) (lf 811043) (lf 811043)) (node (lf 1581121) (lf 13960110160) (lf 1581121) (lf 1581121)) (node (lf 8255283307) (lf 8707800059272789360708) (lf 8255283307) (lf 8255283307))) (node (node (lf 927828394254614662) (lf 13087506460) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12416589993) (lf 900822191598796858) (lf 12416589993) (lf 12416589993)) (node (lf 1794253) (lf 8191291192222633558024) (lf 1794253) (lf 1794253)) (lf 8389566517)) (node (node (lf 31338296188937) (lf 1116999921649516590) (lf 31338296188937) (lf 31338296188937)) (node (lf 1482931) (lf 738667308125552652) (lf 1482931) (lf 1482931)) (node (lf 16443416773) (lf 7674566188674247294990) (lf 16443416773) (lf 16443416773)) (lf 17114816703)) (node (node (lf 846764701413179532) (lf 116558433779736) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 8254890043) (lf 846775146571595802) (lf 8254890043) (lf 8254890043)) (node (lf 9371950412022486253726) (lf 8707800036183045177370) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3162395))) (node (node (node (lf 73735) (lf 3490139) (lf 73735) (lf 73735)) (node (lf 99517413499013) (lf 17046683760) (lf 99517413499013) (lf 99517413499013)) (node (lf 869299194305118384) (lf 15839158380) (lf 869299194305118384) (lf 869299194305118384)) (lf 139104127639781)) (node (node (lf 7748434236364146507923) (lf 16644595832) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 130304812884133) (lf 1008911877164236864) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758931085) (lf 7231790286609372577804) (lf 13758931085) (lf 13758931085)) (lf 1040503)) (node (node (lf 10805780617) (lf 1035935129564659776) (lf 10805780617) (lf 10805780617)) (node (lf 134702859460757) (lf 12013633548) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101255833) (lf 114358739402766) (lf 15101255833) (lf 15101255833)) (lf 70926889525345)) (node (node (lf 105014166282395) (lf 139648446742556) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723839311925) (lf 936836688792412192) (lf 68723839311925) (lf 68723839311925)) (node (lf 15504023779) (lf 7674728328156437577760) (lf 15504023779) (lf 15504023779)) (lf 3375401))) (node (node (node (lf 1188989886728839174) (lf 3178861) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 15503532199) (lf 94568469889052) (lf 15503532199) (lf 15503532199)) (node (lf 8412670172896167502018) (lf 7231763262812585050120) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 139653681889454)) (node (node (lf 99516339658901) (lf 954870333855924252) (lf 99516339658901) (lf 99516339658901)) (node (lf 11142112670088899641358) (lf 129754385539180) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1712209) (lf 7231862344203410636812) (lf 1712209) (lf 1712209)) (lf 8389615707)) (node (node (lf 120407194837147) (lf 1135023667417153620) (lf 120407194837147) (lf 120407194837147)) (node (lf 1466535) (lf 882803942785318926) (lf 1466535) (lf 1466535)) (node (lf 1117015867118911640) (lf 7231862348601457147924) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3416479)) (node (node (lf 8191210140627843104918) (lf 11678351406) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557138605) (lf 1112503468176310308) (lf 106115557138605) (lf 106115557138605)) (node (lf 15906676963) (lf 7674728330355460833316) (lf 15906676963) (lf 15906676963)) (lf 3375413))) (node (node (node (lf 2195469) (lf 3408249) (lf 2195469) (lf 2195469)) (node (lf 10920724715757726105608) (lf 1026906484464451612) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14027399365) (lf 7231844327605877866504) (lf 14027399365) (lf 14027399365)) (lf 2007219)) (node (node (lf 84023517438318590189256710) (lf 1116999921246863400) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1369155863667154990) (lf 936847137911209992) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 6107619411) (lf 8707800028486463782924) (lf 6107619411) (lf 6107619411)) (lf 68727732019261)) (node (node (lf 33537050976269) (lf 1135033563021803622) (lf 33537050976269) (lf 33537050976269)) (node (lf 8120639529) (lf 936830094340128788) (lf 8120639529) (lf 8120639529)) (node (lf 53332690034719) (lf 7231844337501482516506) (lf 53332690034719) (lf 53332690034719)) (lf 3162383)) (node (node (lf 123705863954589) (lf 102266661453876) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362592315) (lf 999897535378866224) (lf 4362592315) (lf 4362592315)) (node (lf 15504023753) (lf 8191237171017337569328) (lf 15504023753) (lf 15504023753)) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p34345 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x219443587fb078e0e746cd4fa7802e09127d2c4c71b8d3e8e2148dcc8fbb13342638e2b099e131c69f84c71b8e109c26287dd098e371c21382f10596110c3898aab1f431c0c7174f3f82e233223eeccff1e9e1dec42087dd05fe0b447c581a103a63cfc6cf4f5d82e23d7279fc17109263cfc7a74f9f90c222344114f9d85a20bfa3c7c88d0f1d3e6e24584f48f2321ec3c84f998156055a440c88110853e5e44588029f2b210c41bc883106d3e4e19083ae9f23012474d4f8f8092009c03647b18ffe1ec27c6c62f0c5a1a4a7c5c07701453e2621381f48f9f1f3c3d281549f0f1124016848708c53e16123833906dd3e0e1658aa89f03008425a4f7f822203a27bec7210b353dee35786929ef31bac1d74f77889a1a4a7bac2d705fd3dae0c18f6b01111fe644687f89ee70e747ac83c70f92222c3fb4f71864e08d27acc4951eb13dbe19c80ec9edb3a5442f4f6b893e058a77dc4931df53da6098806a9ecf0b2c4f54f658e2627ba7b1c089011a00c41634f6190ca0f1c7afc86b0ff53d761ce83c68efb1ffc3be4f5b82ee02023d7c86b0f5d3d4e00480171ea53d661ce82ac9ea301d47a84f57889212fc01985ef08c53d5603b8f509ea70f2c19382cb04813d46024809e9e9f05f40404f4d816e15cc0b14f4b892a3cc27a4c6cb0d8e167a7a3c49f09363d1636586c70b293d0e251849b013d1e9643587a49e83020479fc77311161e7c1ce81549e7b00b40374f319e6201fa79dc1351e7314840744f378c72393e72780809e6b12742518f33864a0c8c0124f319c9e18e2797c11103de01bc13683009e5b0e744f14f2b90821f72794c2a3026e01ba793c17900f93c960e181c706dd3c8e1288e3c9e43020c727863690cf21044334ecb897e023a2cec03908c916662ce84a70b311c8e36384151d950eb63638722868b0c841ea8347068a0eb401a8237016e009278fc02d090e119278ec31f01be0e1c1a34f0f86423c3a726c2191c993c6e09a82129e3317ec135481f903e126278bc80510453c5603f8f1389c63c463be87ff10513c3e20983ac9e1b0e3c207843e9e1701fc3bb805f0ed721ec3b54f098f023c1e44688608a7f14fc2cf4f05881e0e3c2224f03853609021d2c3190749225644b88949e03159c0d881529dff0d942224efd840a110a77dc0ab02a53bc6778807e9df31e04402c88d10093bde3b9807c9deb054c72a87729de701f422a8ef18efa1ffc4054eef902221ec3c14eed899e010c775c0811dd3395c04a47f1912e1fc236ac6bd0da93b961ec8ad69aaf006c005813501d1353e2058ee4997f355c65f816f1a9d3b9e2ef86929d9b3b341984ee584b60c141774ee38956128c770c48b09d93b7e09f806a9cdb0c5c34d8e6c9daf04fc1064e6d8d7a0ddc76b4833826a039a416c4190cb91f9e35e86991c921b4c3f388328fcb09f41a88e6d0f7d1d8e3b187e486630c5c198475f8ebe20b428b4edd912220b276dc31f07c60e0c35883468fcf225c43e47c390de1f0a1dac3210de20ed23b2c3510fce1d9443e86d29db305246a94881910622021a5c31f069522163e1886f110935360b78d4c9daf1b4c19781e18fc221fa0eec1dd06ca07823b0c4f90ec220c428b47ad8eea22343d64ed58d621c42769c6e50e213b462078444824703dc0914ecf9072216643788589d9b3b3409048718eca21c433b4ecd8f321f8644887e09d971bc43914ec98eca1f9c1a84853912e214a757c12106a239b43cb42818d160dba091c37d0502048c3e1886f0f35004e009800b1d5d3b1e32e8ec58bf60dba761c6c708321c8c34582e306dd3b06248813f00dd3afe372870d05721c4275ec16f1ab53aee24584f08f3b1d843ce4eb986421b1c37886929d6f0c7c1a24349863e0d2275ac6e50e193ace09c806e9d6312440364eaf892201ba756c853112e1e5a755c853112e1efa754c6210c713a9e44b883295b30884135479390d61e4a38bc1bf0376059c19083af0d020dba1a1c31f06851c4e38b867b0e252b5e19086eb0765111e19083ac8887111c1aa8442958f2b1c56b872b15b13a9620787229d4706347214ea181c2390e03a802f0111218e03a82c1098200c4045480790c61fae43d88068fab00cc72142df85be0d443ea88830fd53a7e03a8033097e022a74ec2b301153a6e03b80a09d330bf474bc775111a1f6274ac88b0f913a4e03f87578eee1d5c40384569d230e0c22047d18ba6115a3adc75b0fa13a3e31384b49d1b04c40734e8b88ae08cc744c8090f7721043dd4e878ade1a4a3e5c88d0f953a163bf87b29d07025c728ce510f953a0626b84f09cff15cc25a4e4d9c9a01fa73ec2771cf711e473cc03f00bd39de00b800f1ceb0a840364e738a5e19dc41a8e71912221ca406c88b101939be31086368fbf0d443ef8e6d912e1f9a735c2d1061939a6149806c9ccf04640f94e658f92222c3b94e638086025a730c29b00d9397e25c8e5d89aa13c272dc41b0dca391a72cc097092a0aaa72bc7730eff222c3bf412b82560dba72ac88b0f3d394e3d08e51911a1e02727c86710821dea726c2311c971ddc3dbc87b0f6d13de26b80a089eb13d424d84f6908b211c4224e4989f214ba723c6c70b221c8a12fc6c904be0dba1d8c4150de20ec2722c4dd0149390e25f84629c8316dc2ec4e3f853e0a341b74e3d8b6e17da367c6bd0d9d) (ReplayFast.packedGroup 6 0xf404a4f7d9fb201a27bcc12502660dba2f1c5e31ec717e42e34f2985d23c8e26e8f8a845708ac3a84ebd807a025a74ec0b701d1392631086f185ae0ab220ac6f1082a3e4a71ec1b11e02000404a4899803e039a44bc00301352246145829d06dd223e04b8003055522363bf888b85ae398a441c03d10f70b5c04b471780f21c5a43cc4c71f8521de2638fbc90eb00a4794487389b23df2437c6c11e4521360b98ebc909701d474e48478d8238f22fbc6c10bed14be361852e8e371b0c72446d18d7a1b42369c6bd0da51afe35f871a865f0c5c1974333862e0cca40ac3211ef1200626d8f628feb20043fa47c790021f1a3ffc88310291d763ff875c8fa71ffc3e947bd8ffe1ef23d4c7ff0f511e263ff87888fd322343f44007911a001a3dac88d0f6915b6423856c9077211c41d4831908e20c2420c86f109920fe4488872903b2244447481b9122212a059c8970165206642088988ffb21043fe40ff90f603fa3aac87b0ea9204643d88108f17222c3c5475191161d4233bc8790ced205e43b8676902b21d433b456d907e15b224cc81b09311fb640c84988fd3205c24c4795903a12623c5c81509310d463f683508ea71fa41a840ff8f2a03fa059c78b0165001e3a980068ebb1d7400347598eb2001a3aac755000d1d463a880069fe7060c044849f02c5398e2678e629fe300b42314f1f88923c7a765c0751d951676224859c9d4b1b1c752416580f205920b0c07902c1059e03c816682d301e40b44e4580ee3912052c07701490ece19083b282c701e40b1450f8896143a046c0750119023e03a808e810f01d404344618892118205fc325017d0d1e18f83468b8f11342e3445f8892117a233c44908cd1196224846488c7112423142258646089204fc077013d13de03b84f6811701d4045408980ea022229ac6cb0a69028626e80a09fdf135c7aa47d588921f5277ac17301563bd40414fed86de04cc7f5c33901cd3fa640287689fb73f6c22a4fe78eea1e027f2c2e106dd3f8e2f085eb0d253f863108f209fbf13747eec2e90cb91dd644687749fb7033402e4fd988763f2a7ddc4911f753f5e02187690f02203c02e805f012a025c23680f91fab10141278fc89fa7174c74947758eea01fa7e8c7690f02017404a81110342082a7e5c04b1f953f3e21982e706213f362e4826d0bea18527e5c04d06dd3f2602f805d0fcb0df43f24eab9d5609f27e3c8070c6d3f1623b8fc19f8213923b8c7ff0ee13f0e7de8fc190463efe770807c9f7b11ec2724fbb827e01ce150807180e200240394fb989161572738c3510cee39c43f4424b85320dba121c24b001e090a050c07700a20bac0504fb7839a0dba7dac00502ad3ece248806a9f630a8c1b74f3f9f6205f479f4fb199ae05dc6c047ef86a220043f740a38146131c71686671c5d1e8644687a09f5f3ebc6e34fad803e03b27d5c0a702a53e9613682fa9f431a943874f7380560a6c1254f67889212dc2304f6380ee15cc0e98fa49e9b33cc262cdbd02de3642051c0a3099a131470a4f378ed23b864468774898b124c7b384c5097616b4279486b889200e423140a381463e8426684cf1a890ec603c8f4c875f0c841d840a39e6e124c26682f1098a3b840b5886b1ec6028c0de8f72814705ac03b80a3013e0bb400a8f7302c2058c1908577075d3e960b18015013d3dce68181771b4521ae03b85b10392028c107840b10d53b862498f37099a3e8471b84cd05e23d9c7b181831ee63b827cbc6ef07593dce03b84c503fe028c71c8da305a210a43818f728f933e5c3e44fa189263cdc26285b11e823d9e1788f669f3b17241234f5981da067279bcf37099a38dc2668f371b9e0bc42218713084e3d6471c4f83809200a40344f63897601d47b14f6b9ed605f40b88cca9ed733640bb8d829e6f124c2d68f369eb31c0c5104f3789263cdc770c4bb098a3b827a9ca2314321cbc50f4f4189763b8279bcf371e8237427a5c7031a913cde79b8f41884e0bc42218f829e6f0bc4221871310c23d2c66d842905962aaa430c7031ba51e7e3cf80d511161e3242bc42705fd124e26384931c251f762f782468927133c2638d3f0fba13342638493039238aa249c857098e01dc24987dd098a027c00480151ed6028c168849505fe1f6444688611e6e3e8431c4f379f3a0e746cf485780ee124c3ee84c5013e002400a8f6b01460bb426384291c6a111c168849510ae18e4214885f11161f247ac8da090af0eec50947fb9106215a249c7dd099a131c3fd81a1039206f46ce8cfd02ee124c7a047fb80ee133426387fb1c5633ec0b5817702fe3eb2435c20f04160e3421f47fb898a3d5426387fb18b232842628f55092a328c432c7031e6d1fee2638e2d1f4a131c03b82f1098a12547d58f4b0c722184432888d10d61f643fd82ff06020b441368277014a3d4c6704fa58852131c71747dd898e1f74709487390e619da3eec4cd098e38ac3ee84c71c593e7624a82d105fe1f643e582ac8fbb1f7426784c71f4a3e7469f4fa9805e061c05b80ee9f3b3e7426381d31f523ebe0b88d9a9f533e740e98fa89f3b01d426784c71f5e3e7469f4faf82d605c40bd8fad9b363d346b84f9d884e01d424a8fa90ae63eac31c886110ca223443587d90ff60f1c1cc8169002a3e747224fa9884e131c24a8fa91f57131c7d04fa98c72)) (q (ReplayFast.packedGroup 6 0x17c237846d01f20df409082510f2e1e6c3e1827d043201fc3b9916f0ea21404059518385a2398a8c0c25100fa3bcc3bb8515018e1fac8b6845704fa39043e0c81b0f8143961288fd321ca3a4a7edc823104a3b84402876b1fb601f228ec5250a3945fe2b9917d830e3fea8bdd16509c545e60a0812d06dd40be8178766a2ef06040e08ffaa2eb06f4105516f807e1dec3b987770eb620343b5846d08de39e48b7805ca2e71b143095171842a001a852c64f0c961b9c852516f81f209441be81210f2e1e6c4298ec90f860e8413e8219055e188c2fb516d8432418a8b5c5e720a145a626d81c9013d459e2428e10a05b40bc41047898f1220a2434c0ab20591ef68b087bd10d145963b88828a2c700fc87b5161843208c28afc8111049457626d8596a2b7209c27251599e2201fa8abc1c91e51413e0e4904ea2ab3ca41748f2508760a4418447d78efe1f5a8a9c00322511f263e487d0a2a30054037514f8ae6078a8a6c6270cbd452e3c4881ea293133c23c8fbd1df2115a1d8c1d30761451e05a836ea28b11e489c510585a244127d9c1391f65450e2e487d4a2833a24118513f88020b7a89ec5c920a144ee0eb809ea27339f42e9901a949309dc5245137805e12fc86d51358ae212d2899c5d308b144c602184cf01293dfe22a805d0a223dfa897c49100e13fc62448ff0a1b7121486d512d9ea2105c7c8512b85ae44a631082aaa183059c8608162a24f0ddc36851258432001a891c51108a9448605590faa23f107c188511d8826059a88dc2bb01153bee01e8efaa23300f485e87690ece1e843bf8efaa22f133c0d18fbca05b010c0d180072059170e13185c3044944561b781371f053ec61478fb0a227050c097836ea223188431d4fe5813e3f9474d510f870e0d1a886c2eb05da0dba885c1d703b20dba7f2c4171fc939a601580491cd1442605b8166a20f12d40b386f31f2544160d080a4a207118423185e1209144061938232a1ff0dbc36d861a8feb0e943fa8676a1fb0d540ef50fb834a43e62b38152a1ef05e483d90bc9edf04ec7b750f588de11c4266852ea1e70bb47c550f189ba027a877c04f00a20dba83cc4bd20f13ede0e88fb6a1db15a42b590eb8a2e43a64188816a1cf0944872ceab10dd438e27c852f0a2e3b7441a50e1897a410a86fc6ab0db63ada86ec037097a436e2908460a1b304dc7e550d7802e091a86acf8d1cfd434e09d812906dd434631082af1cca0202867c7ef1079433686481f30f0b1ebc3c24eb380523aca864c4d121913bee0d18efb0129432e05580d4a19306b404a50c78a62143a862c043099e068c0b78eeaa187189c73fc0791cfd43062098814a0f317c483c50bf807a01723abc75700f942f608c805ca177179c3ea4e5985ae086472c50b9804e022285bc75b0eb10e8e1d083a31ce1031610c822f018a1d5285ac4c1058200c404750b389820aec046422b84560362858c1b11de93fc625e8ff0a06f00ac81b50af89a206c404c50ad81ce1adc07450ab881610fa854c1c909b63d52853c4dd01423c947aa4ff989ba3fe2852c6290d25428e07380e90d6e3ada850c0ab02e63c0284fc46f213b0b4484dc5f50cb92236446807e9ee314442288f7101d542662e48456a12f112425e84b4a12b09b402f4f39806e3ce2847c4bd211d41c62689070a12702e42875091803e0912847c5f110d5423613b90751cf1422e294846ca11311bc078ceef1cc503ae078800d01d5421e2ba8692a10b3ca417480a1038e070c7928e3f08760c42841c5b704a217dc350885510361762840c1bd201941fe2fa846ea0fb09dc7854f7b88222052283c5071ef541ce839807ca0f73cdc03e50798c4e0ad432550779cfa41d679b807e9e7700dc79d50738eee1dac02e507183620252446c88d0ee541be26e8f50a0db08b406c506b8092122476f5069912201a2447c77b0ee61d6c3bf888e9fe3179c7f84f7d856a3df2833c88b1f7f3efc3c050658156418e3a88ef6a0c3179c24287d49ef71ba47bd505f807217c4233505d8dd21a4a773c5e51dcd416e24d84a90c950d4642c8350a0af00dc2f39056a0b3027c027836ea0af14842335055890a118a829c03f08f21d744058454a0a3189c325504f89b6166a826d03d209718ac31490498a32147c3494f7d80560a4c1868fcf06260b8c7be812b827a04aa3bec80b0efa01f2823c4751dbd41162f4864aa08700b42909022a0833efc407503f8d5e1c4281ec4bd0bce192a81dc02f01dd40e601882b3010d40de14d80688a13142405f50358ba602ac31082190932207c3f687a50f7a1fac0a9823301a21162819c36f206304140848024a05f1dfc04a502d8f020252815c09b1ca20aaa814c01500d5409e10c82aaa04b1a342f94e7f89b239fa811c48708c1408616b901d0f02025a80fc62104321d7440f501d8c421fa280dcfe908ad3a0e16b8e831c91406623c8454a02f04fc0385013a0260aaa80ac2190ba60aac7b68636a0271f4c40f5011897e00cc04445e38446178a807c83f10a940360c08ffaa01716bc2cb50098dae3e32331c6630b3217d4803c52908e5401616880a48a3b147434950038bf6197274ec1811d3940060da87ee9fdb00d47f64fff891201c27fec02b052601a27fdc0b702c53f662198fd89ff30ba474d4ff79c7e0c427fac6210f153f0e2b38ef49f7b) (ReplayFast.packedGroup 6 0x46ba74bce9705fd46c603691b11f61496e1808e979d2e020292cc39106dd495e1f284428faf02643eb82fea4ab0bf41bc82fea4a7061c72151d58efe4752552c4d11549494616b924f90f61f5c17e524980624922926c4bb1d45492e01882bd0115492615e808ea48f0e44152523b807e11ec91d52458b6613ba91dd23b10ed490e1c38342a3f33af4127803d012a017407b840523f1010602081a70129490609c8070a05f40bc02e5155814245527d3c0091f4d48fe0e38e3ea47b132c01e84e52477459402f5239809213da74cce99010148de3ad82aea46b064415b8086a46702ec0dd8162a4630e141a1522f8322021a916c33b048148ae2e48242a45313242734675898e19d2280c49f0a01489e0168464a44b0ddc19952238632100c3f7522187ce1c4a90fc1ad153506ae0d58fbc9f0301e42bb83a91f0148462679210a13f12e4278486b896e21aa3d2c0430efe203484f8096893318841ce84990f2a1e943ad8157000a467290ec4c10586023290dc4270601478e2d691e2a047009c25f9022a43319a431084e7242f3e7c31b521588fa11527c8cf91225a46ba909c5b70c3e403c4235211901a1dfc02191a9012a483e29491b8a2eb45d4423520d807e11ba905c5e90c91482605e850ea40f10d41855205886a0a44189513fa27e0aba8c5c3752315480e07e871aa40312fc23051ff80fa3c448e651fd91121b4a8fdc47d007a132c3b987770efe1dac04b809500be476c07b8405049e47e61be8eaea3ef05dc71e51f5807a132c8bdd17b00b947ce23f845ea3e300fc23c805ca3df0a5412151ed803e003c0764fad806a3eb41244885910a1b4a8f5c4f90a2d3c4e789807c8ecb09cc3b251e9871a11027bacf2b1ee93e067c08166a3cf11f427151e58012435a8f1c4d309dd478601a80ed23bf007c12351dd899e46a2555c4cb09c52a960d88fbc953b1abc3864a9b807a40bc02f4a958156474c0ab4a9395262aac54d83b915492a4e5498a9d077a2a52549c3bb077e2a4a80dd01b23b5474607191d0a3b711f402e51d98996025a8ebcb59007a2bda81dc31f064a40ea8eac82109c938f672a877f09a238f2744ce890469041e0838024a3a71e943bc8082a3a31adc1a44093807a024a04dc043099e026a52eca5f14ba298631a8a60a24f1a6c89351cf9de211528e6c4c709c9472e25884a723931b243638658a38f00f402f51c5806a039a8e1c0b501cd456e33491849df33be4731449385fe124c795915aa383394c7805147806a03ac074831f228d46fe7e5806ea37b0034004810ea37719a42734ee9807a3ba28dcc1a10b2d46de013806aa36b010c237511982da44628d9c16f010146c6084810100d546be035806d04b6444a8d6c027223546ae21c830ea353010c23651a7825641a28d2c4dd1ea904ce099843b0425468e2608e42a3433c44273519f866e039a8cec621055d466e01f846ca3333c5c22a4efb823205b405580d50f1a1dfc72a8efaa32f137474d511b8982446a34bc4dd1f21193e34b86ce8c931924250864ea32b1b942c78ea48dd315cc0b24261804a3ccc130836e8dcf1b9c37484b4a3270bb40e38f8aa32311dc271518f8d361b4a8c6c20507c211028c5c0cf0241462624a882509c9461e3348876a30b132c2728789012d4606313864ca2e31b941d65167897213b28a5c1b10ace452c04a4cf58eee3b843f587d119ea115a7cad15f10ed02ce709916701663252436c2b3011d02ce05984c708ea21b47ca8df9007e385c15d9185217a35ac017808a9f2b37e4436803f08ea45c4401880b0fd620343b8882508da01742718529022216846de8e171f2a3a8c43190b30c1235ac6ee81830ab208646c885110156414a8b8c4570b923e5670b82bb20a121b623a886d22e23e546fc5171807e200c40587eb101a1dc4412846f08da42f402e805f09c6045c08f85a523013e5622b85cb0fa245c47ca91858ed6209427185a91c313e566ee803f217a115422b86a100620acc0478d6b180a302487681871b2121b66fc803f08ea212c436880310161fac4068771104a11b402e84e310ee03e47ca486d8fa23772425c031109519b6336886d106f1fec41b86738bee19cc297518184a218843f684ff0a5e20e441a88590f861f8443785f704fa19bc10d83311d1545d610e8257055545c622b86210fa21fa467a4f958c4219943c584ff0afa16ac7ca852ea2df001c88ec21921cb087c10e879a9d5b45c41224cf5807e1da4407805d00be11bc1be90e6816702cc26384751d5a33d27edd00f10dd33d601f8fdb217a017c872880508ae11543508cf510422034237846d09f2145c415885310dd43964118cf49fb71dac4128cf589c616a467a47e38f861f8a756c4750eea19d23e0d11d1ff51e6e13e87c10bb119d601f90f70ed2203c411805d08da138c08b85a503da01f4779877721c61fac35084568167131c05940c383920842059c475018633cc06087750165030e6798d6b0f2e00fc7ed84e31b7a16843ba8c09180a00fc3b4880f00ba017c2378111023a46040b58173019a030c6c8905322ea08647eb8d348ce30484756886e816700fc3b4880f00ba017c237846d01f20df409086c10f3202cc76e831b0ce20c7433a851720a51e5e01f807f0ee61ddc406876b08de017402f837d21c91406258864a816700fc3b4880f00ba))) (q (q (ReplayFast.packedGroup 6 0xaf498253038ae64c0a7c8c049004e3e429a2c18724f94d0e2168300a68305f40fa533f885607d2719c17d02fe35626d0ce331aee44846d0533d9c56371c6cd91211ae14cee1728f8b081a0c3a426c84d267605e46c1533b909a354a99cc2431db60c4a848c00d2121425618f832304912df65e08b7d15fe04640304f6b807642547d34d4d82fa05e46a644c580f63dac262533782fa371a99ac19f2606066a89dc04f22754cce0e98e45002a05a2998c17d26514cbe36386cb0392167a7f2c0511fc94cb61728f8aa65706f40b242e1856a17a414a917304860c7c17043b182d605f40bc84c51c2a0ec46b553299b7a05fc6ad532785ca071c722523f88723862170d05b247e0b841729059264b10ec14f8312a47f3a6c7c5830d009e48fa7c1c1311f054bde174930b2326189c26e865f25ee4c8e34583aca6434564272531f8b22164c2ac531d809e075c29980b50252043a975c49b25d54c6e78b9286a63331bc63b9121193d4c5e26493158ace1e2a7d6c33b1f5a090c088826d00c14c4e193833b1ae24c4608c90bd261f000406952fb85224c1297cc567034a0552970c3250642059a963c5a50b5238e218bc31725c12a8e23b91cc862f0c5c18e8319063601fc3bd87730eb61d4401d92f909ed0c5e18b831b063a01fc3b98751007639543bd875b06322a64154849705a239140d081bd02b22e9a18bd2fb05e22a8c18b92fb057e01fc77088230ef61d6c3dd8319063630745f08a9905524b1c24a82f5261b11dc27252fb97ee0c6c18e807f0ee61d4401d8ff8a5c34b845b14317a5c20c5c5b152cd802a027a962c29700d148a685b82a8862f4b3418b84b920a1421e05b8189006a0cec0774f5f8aee421a732c0491ed10c5e9668316980b16949144a9986320c6c7324317a5f6140432486f915322a8c18c8317180a01fc3bd87fd079205fc0bb8b8321022e9a551cc0517ee2f1c9628f5f00fd2a6660e92fb0c922fdc622866b06320c5c54c83d915454bee97092fb16c51f4e3e98828a343468403e530b89b607247c553098022008c120530789b60292982c33504854c0e05b8168a6031ad475b50599e4a416297fc6cb02160dba97ec3f502ba0fea8b9c6c922e54bee18a92f6a5f30b4415452f785d2137431391c91ff2197c1868f8b0212106c71f52f587064972915d22b08ad4bce26b848f213d4bc60938f82a5df11dc78b91cca5db0cec121514b89a2452a434c4cf10d1440e2429102a43f134490f501b88fa406a858c56721612a560b98a949ceb123c73a51a9899e46a20f0c37703c11a5639c8694a31b0e0c8c65045856a411273bc48f1ced4aee26092ba8403103410051b5899e46d2912c69b2449436e01b90daa31f0ddc8c7519389ba464a863c56f218d3f1e7e38456a4d70f8c9355201806648028e8c38723a1178e31685e2a5d712a432652cd8b9217a49668be0a5d3290c511873d14894b9e78b84e4a5cb10e418952e38ea21d9c02f4e6580fe39941574f179e2e115a970c31d0636010c3a892df8ee601fa96ec10103c54b6e21682fea5b31d6c8ce52cd80fe1dec3dd92cca5af0a6c03852d58eaa1e0a969c13900e53ece0148fb2a33f04ec8cf52d1830206fc93e84090419418e18e831b20c520b64168658a4cf00ac93352cf9006115a916c03524594b3618d831704651d76265831d063600f423e84e50eba20a2965c4bf10953b2e0198ecaa59312fc7c352c786360c5c11752c586320c5c0be842707894b0e01f91daa583131c23d920ca57f06141d381bf02c14af60e08573030a058a95dc2c301154ae60c990b89ed300a47b44ffd82623ff295bc5f5200e165a95ad11300dd3b7e0248edea567456427352b1805a122473a52af83324042956c2c71d3d4aae23b87d0a55320843bf88230f960b5c8a9887aa54f058c253809ea54b122c84f52a3a03a208a950c4b909e54a7e01e8fd0a53b14448e7528789924a1a530c03d2191297e5308a5e9eef112c7bb529b89aa13b2890c16d22414a662428f56a52f061c1d850cb82da432a90bd21710ed4a5613b923a8463016c001823090d712042f7886aa52713343c54e478cba196c20d862f1c8d45de2b99176a52317d4906528f8b66459a946c5e708bd417e25e905ea517200c40587eb0efe1dc4412809700be0bd42725141a282115a940c277007a4a02944c82300061f2c89452878b4a138a8d4c47923514a160b28169016e067a941c02f011d4a0602f8e598ece1dfc3b487cb1cb149b626984f2a47316cc27a51af8906449e25b8e5ca19b01247fc4fef835a43327bdc0491fde46bc91c4201840247a2330c3dd1ef5196e33084a90cb5078693681e1224d49fe260808ea4fb02dc0b046578a66165a328c6510cae12d293dc1731a093d367b58f4ca4f3160c90140e38d6e038c887527784ae211a93ac5b309e549ce3bd807ea4e3153c07346d181f2048234ac6950da149be34f8330a4db1a6c197526b870649a63588eb68fe31fc41d2401d803a002c933c293048949961f68712a4c7104432f52618d4a3afa774cee900f93ed674a8e55055a0aa424b8fb49c97392c119525f883245c283dc03d20f6017a92ec40d08813fce1c483468f4b133c3d24f5f9ebe1de27cfcf9f0c71026616b887b0132000c0a482a8916b22dc45a80249e8706f40c18ff3011200547a151af882e) (ReplayFast.packedGroup 6 0x89c58bc4c7007e483402f8af184e62fd227fc4ff201d19de33b8c8295db00c49cd4ae988523d8233bc677194e2b9c646489389f243a48f54677994e19a48e68ca7098e19da42bc5e30d251c1638282468cef208c40284570b9611543508f070cd218843f4863909f61b7c33b80c1160e2c0c87547c780620af45744705803e03ba33bc8230c421fa440284550cd23c1c31c86df09f6115c2e586a10cee2bb457890ea8cef208c31087e9100a11543348f070c721b7c27d84570b961a84410880d104e3cac3c782270e0a325442b921b02f60b4c5838b030cee20fc3e3885504fe17dc08d8373261e11ba382c8230c421fa440284550cd23c1c31c86df09f6115c2e586a110521ec4410880d104e3cac3e58227076e2c1c5819255102e20fc3ff82d31076215444985f70e0a11bc23585a9008a14bc2c3937a95d3064c19d8ae381de007c1244add818e1d423b2c66b195d1aee42085d8880f061c88441ef929a4d7c0f7835b06ce1aec36286c715d22c745a58b2d15ba19a48c384c7007e451491d8823104e20844128b2504da09ec4028f2b101a1dac90a845723364b0c85e85110d42172407c8111162e478419d8b2f087a109c42b8a23143e101c3b241efa6be34140f78cdd09ba253405081ef18aa33445948d0526be188458f8009002e00ec02784c715c63e2c176824b164633c42724b2390462094402876b08ae42f42e4939119792c7e050809f15c7089c67884c7247621dc4118821100a20346628457241a0dc487341ef83de34144a6935f15ce314c58f8b2315c52b9e3349188906300fc41841ef9a0a25349af81ef15ce314258ac5cb0ba219a48c384c72476208c4108f07100a1fa44068639242a13ec36f8fdb24192b9e58d8b1915c719a4438d187098e48ec411882104e63c1c402880d242a115c906919b0d42172c43784f910aa484c41f86390dbe1fa20f7c94d1a0a4d7c57382d115c6461c3348823104e20943e58f2b0ed644a417f8003217a476c0f481ef006a330a0f7c823100a115c2e585c9242a1a8441487b1104a1dac410880d104e3cac3e587a11e0e19a431091290c720bf417f8003042a0c6c13690bd23b64e4458a81ef098e21c43f44ae38cd22b8c263928926192b9e4a684dd1a0a4d7c74d803b15c619a4263883095c719a45738ae3098e4c34310882310421e2c78387cb101a39bc31c846d08de17442e586df26f120c643b923b104620844128273100a20343b5845508ae48348cd90bd0d42211c8f5883110b539063508bf59c82211c4298848929b4d7c4a6937f167630bc5fa93a5276a2f7a9bfc94d26be4dfc5fe53af893e16529bfcc430d2e0b4402a84c70cd21394411882710423c1c3e588051e5620343e89254929b4dfc9af93af129a4eca9dbc75b26ed3e469b888088f931f249bb494d89ba4e9424880270092113c03b8f910cfe1a3c799894d17b94e0e09b9382a76b1f449b98808a7674dfc67d53b187d6091a9d7d37f19fe30b49c653ad8c423f1a9d5ce9522514ea62e99140a74f10341f2843ca74b124414d8f8ea747085489453a1817600929cfc42d0b5207da9cec31f0646091a4a6c5f30ba625329cdc2bd27254e6611c838507d60d0a9c6c491269d4dfe9af937f092213749c653938326021a9c6c027009201dc7c888af1e654dfe9bf8d04824f00a409380b501d1108e33592da852f124430d41af884606bc0fa80cd03ed044e14b828706dd03fe16982d50ea502a60548045022614b407f537fa6be4dfc9c68cdd99ba1f443f5882527254e5e1689376a727131c9868cf18cca33c29c5cf8d0cbd33b62488eb2998b2ca47db8cc5262a442c676537fa6be19a4263938d2716333c9bf87d0a717131c334805526be4c3441188271042201440687d127260b449c55393a6be4e340248e4503424e4a9cac18902cd4e4e2638669261a208c40287d11042203458f8b2310521ec49bd85a919c94e46122824706760b2a9c7c83b0e354e3614d802b00923ac29c5cf2b0f963c1c92a4493884e124a92ac6211cde44a417e92550006087413f846f0f7e214c8ba53898b9239ba9c3cec90f7e09fa9c2c10106dd4e0e19c91c4a7030bb495ac49125694dfe3f5882526194df609380b5021d4dee40287cb0f423c1c3108e6f0fd218e42e585d110e211529bcc4ff201e45d2438c6df09f620fc3ff887110aa20d43f9882b22ea145c237846b00060114894919d0a5e0b5489083a502f63e229bbc621204d46263e885d30fd646247e344538a22114a9bac1711f114d7e9af847718451ef62e987bd1cdd322e64593738ba64dc6433862126e239ba966c4db03a64b340b453718eb61eec8b082f5204d4d7e9af8477183d4d7e23b935f26cd4dbe3338ca29ec3199c3818f610c714db62b9818b057a1ba40b183a70176092c84842318ed608c29b5c00501b14da670980a326954d9e23c8c9ca6cb08847db535f88ea4d3c9af536385da076472250158c4240529acc5670c42086498a9358a6c310b42d381f4a6bf11dc67d535d851e4d6e2fd8618a6b31ecc80982f522c14d5e19583caa6ab0af4916424b8512092a9a9c0bb02d14d463109314a69f13747c8534d809200ac037829b00924d341758ad98bf62b629a6c14322263edc879479f823244840b680ab0f3d4d2e0b88498a69302dc0c380e8a68f02dc0c491c4a60b)) (q (ReplayFast.packedGroup 6 0x38ac26e81c3038e068474d80150f5235c40c680e901ce3fb428883271bca11542e982771d111ea626e8e9b0076307461080ab099a159c310901d0f161fb440f880f10061d543d4846d08aa087c10e81590a5614b428a83a29f3b20c47164dd989b607240524caf8a460d040764c39906233ea61ac6550c2520c623b8830962b009c76f483180c22c544188f9c90e3002400681bd03064a9a418c4dd106221c461a8009006200bc8b4809f1d3606840de82d1195e132461c4caf8f92376261ccd8d1bae359c2b39034986b20c44388c35187231563328e0a98733d0c2648d8d0ace407441184e10b46382a61ace071e8602848c981c90b5e2ff45fc8d8d22f2082c7058191088e37e4389839d0e062852438c831195e21c433484c909ca208c40284570b96485435088250ed62084406923b2582466c96182730d8217dc27c8c5490e319a461a8c3910e132be2bd9169007619a42638877104620844128805101a1dac90a8caf08ad20c67048b2310614a8e19c80ea906348ec43b827710613e760308b151f3a32440309297162948be15e922e9f3b137495192970cd2131c7ce800900624c1474d4f9d9e863e743348c790c424c5c41084e12627168c6544f9d8cd23e74652866926164c16168901519193e76050919309ba3e7297cc6cb0d8e1662962c0a12326137418f838320b13e765828b09194a41648bc81c90b5e45a414c8211002e0e0c7ce93aca547329c94bc0272513124476f4b1588ee2c5292acfb1025601c258acceb098e2c52707c135031e0cec0754b159c1e018468292550cd21394411880508ae4854412876b104220340f3803f2476466c23792c304f61b0c2968b14a4ab19a42728823100a115c90a88250ed62084406922b807e32ba35dc6bb107132be657805ea3131b6c1b74cafa33611bc96180f9195d383e7078c5aa19f19542cc500fa54613927f4c335059504f6015813d2589383e59f8b4300c2253609f8807892201c415190a68f8f0a3c2488fb125fe07be362855c80c34d7c4a681ef1c1e0184701476d88ae201c31d40619b8e3274716913900c237922c2d1391bc9018664e8fe91c5a01843b48767100a203422b85d10b9638ac60e8c21007e13348cd900f08dd018664e8fe91c5a01843b68e2b0f8e04448c48e13084e18840178d9b016e061c07491c50a220ce422a8803101a02dc051919b0f1615842c28ffb02ce074420a843d14451f1e01f805c8edb00fc3e34061993a3fa471680611c26109c71592550eda1ebc6b8811902f607e484ac5a71c5d018689c8de500c2366c92a8769100a115c2e4818b2492127c9708c23212a0a2414c8fb702c6059405d83a706dd42560c59249093e4b8415e803121224c14122936502c501860a380610ed21e8499e4061857a051c6b8933d023205b43d180610f221fac136931324553fa684a8dc68f8f1f1c7f4805f00ba09b40889354a12b327471691391bca433c84a92971b35425664e90cf212a202c3b89255a51235c284ac4570b92425470984270146136c6b88d9b023205ec0e98573007e42f43b3876d101a1ebc23681f90a5216842cb509580620af484a8c231b36074c9b650cf993a38b489c8de5193a38b497c857b24aa200c4058771101a30746108147007e017c02e826d04f609cc088811726aa384c0518faf08da384c9b4839d0ad23ed429782d5219d4d560c9833b26aa4c3e00f91c4a4ab3074610925508aa1f1c22b85d10b9643b49b452f99ae2495692a880b0ee24a2601f90bca4ab02ac0b681190062115c2e4803f217a1da43b7878f0ff2001c79580d3042a0c9c1248247057a09b47098427073a0c0431a83c6a43720ec90147c788ae11542e485110f8d47ae001919ca313159c9b450eb80ba017c873c11104da478205cc51b0171403e29587cb0c4240748ba8eab8aca403a707c1ef19f53376001803b1d360b448944677802e4e420f7c94d26be19dc0f74cbd8ada205a33bccdd0cee32f48738db9098e383c41188050fa2208c4028457104a1dac410880d007e4834961805f10de094408f8eaa9c1f479c94385a91c1d43a6168865aa1cf337465e86771b72131c76e91e70af61884411880508ae4854412876b104220343e5919b241a4b0c07c8f618e363b3c8ba4edd8b52382a678d1ed0481337633b8c9099a314c43494cc58de60eca649c665192532f633b8e08963b05c41ce92f8906300fc263882310422094402880d0ed6485422b920d2106017a33bc67710622c748c38823100a115c90a88250ed620844068669098e48ec8cd920d258609ec36180f9162b21bc42d879d162a048262ac8551dba145c58ac0c7007e208c4028457104a18843aa831b16292c764188dd0817302e486348318cee2c744188c54995f1c6c767886e98ab31546f78caf10161dc473e4caf995e1da473e8dee995f37bc10c92150a2232bc6bd82770f6a08bc1938fa9197a1d9c73e4cbd901a115c90a86a1250e131c01f919b0ea2369405790e2995f09dc08c92c3007e1da43b387b5100a485410c8751019208ba62ac8250ed639f4411880508ae485435088250ed620844068b1698a70864628c32b045d2cbe334921a965b09b491d4b1d963a19dc418c669098e20c2592c26d048d2c7633b8b1d164719ac71d4b1f8a22478258ec8771046201490a84570d4220943b58821101a) (q (ReplayFast.packedGroup 6 0x4b6c6f5467783ae0184649876503ee01fc3bb87eb0ef61d6c03d80a109ba213c74d867719160b2416882a527360e441c2899313c2046406791331b5d213e0eb806119261d9403f87770ed600ec40384791fa601746d781191ac1201e030876503ee01fc645877a8cef018403f87770ed61dec3ad807b09ba3a6c64582c905a2273c9cd82771b5e04648f841d780c2324c3b281f700fe1dec3ad8773100e075c33b8479109d19de40384790ced1d8601a8f6e8cef075c3b281f71926018403f877b0eb6219c03d86770b9230ba0ebc8070eca07dc030807f0ee639543b084790532028426e8c8116022bfc0eb8f8b013e0bb4027824a83af2bfc5808c2d1f6e075c98c4761900e1d940fb8c9300c211e403f87790f5e1ddc3c8877b1e56219c6408c6f02f21d84004801716fa30be9b78e6e96fb320426e85c908a2091c651832725b6036416880ab1f1631dc0d081d326c2327a3b0c07f0ef63cac26e8e9b05a21d82403c76503ee324c030807f0eee1dac3b9877b0eb601ec26e8e930b92201c33b826d109e337402f484f8532028426e8c8116022bfc427804f04960bb47c58fb703b231dc9d28c9e9533133498a484f95fe2c0405084dd013e3a6c7db82d1082e44a463b836f000a30cc98e8c9e8cef00d433b803509ba3a6c9c882d12745201e0308c930eca07dc74985c900fe1ddc3b5877b1e5613744038d5918de39e46bb866725b60b4474d8f6b09ba0b4474d801704da1724004824700f635646bb842d05960f7c50e4807992601843b281f71d26172c2e891cf00fe1ddc3b587730ef61d6c79584dd0a262a6403f87770ed61dcc72a80a109ba00ec027880704da0a6402f8b7d19022c0461690f30495201e027803b002e00242e4807f0eee1dac3b98e550ef63cac03d80a109ba3e9c123831f100e42f402e8bc5019a213c7c582ed2679213e01d807f0eee1dac02f8273217a2efc3b9807b059618841f583d5109e26c2403c0170012091c18f8fa7009e01ec05084dd1902201c7c58fe9185b2c047db836f03b24c6254cc09f1d360b443108a9922520ab4001821d100e213e40690bd00be01745e1827b022a0e8c6c081d31b921334906878b1d5621ba403c2d119021d8696d8ca2843f16dc35085d90ec2213a0fbc1f70eca201c09f849100e20a8c14780491f662ba422784dd23263d5474d81c3037a087c16893650ba630b45d284cd26b24052616c2a3051e124409f8fea900f07dc09f8765185a30bc4034c3382de474c87d41f783ee1d940308c9300fe1dec2488f4326e636ba0fbc0610eca324c03f877b0ee64d7c0fb8c331ee1088e2268223004930ce09c8e551e56012472282d125b636849bd81390af630ca6d0d2db0af639546198da09ee301843b2937e9b434b6c9b641f7a6be018464987651ee201fc3bc87af034204440fb81390af61dcc72a877b1b424d340d0811103ee4dea9a6c139186536862bd807f0ee63954619935083ef169c21681f698670a6c26e8491186630c49a68da09ee3012481b935f00c2324c03f87770fd61dec3dd876526a2115c22c93ad26d24ecc0b5816f1aa2361c676826d1ee14da6024903703a207349b89368a76b0c7c07653b380fe1de43d781a126c21dec9b88049206e37aa9d6c07f009240dc9a881a10ef21ebc3bd817926c24dea9a8c49100fe1dcc02485d317ba2f7c26693ad1ac233b443a828f1f6e4d446c353ad834201fc3bc87af02f24d849b653a5899a4d429afd35f23494dfe024807f0ef63cac72282d125b6012481b936d26fd4e6e9bb8d60a6ff01fc3bd937ba6e237aa9b6c5d31bd54b6e33392daa6bf0184649807f0ef21ebc3bd876526be04e49b6937982f205bc6b981d31aa14db608881a103e210b42488f4326e637aa9b4d36519da35829afc06119261d949af536597ba2f7c7d8535f809240dc03f877b26e6379299ec2cb066a0dba917c3eb059d43ee0b790fa997b14cc8de4c939c5a1d9623b876498730cd41cb40ad815a02ac65e476580c230e43b28e09245e324c982c4c70f2d4a9e749807f239e3c542e885cb0c661dcc3c5880d09f615942be883f08da11ac42a80470bed48be40f8060a273131c67a476580c21d9458bc669103d1d960308c390eca01fc8e787730eee20343b587eb08ae1a8483b8b168ecb1d9440f4fed87060dba7f5cfb125fe19e434286c50a4e156a7cec5c91d253d0e0248ae89d1312445744e618cd613a62d484e898730184024807b09222ba416489e6962b3ec40384ae980563982438c6db0ab920c68e58f48903f45648e641c7806248ba030c831038e018423a8c39162a4d9a3cac02b1dbd16164388f42838f071c3ca858500c230e44188f431b3516160e385850f2b002487845859872071c7ce883120de161464e8de52272380a2c2c0611872071c26e809f009e005405091931f3a20c49178e131c06308c60f917906de18841ce87951c5e35c40ba8ae8838f018441881c7037a366a0e3c1c71062380c61c8031004e3e7441885851939071e7ce8061187220c40e347ed826a1ea60c680e68f2b06347f5421f839230ac6138f24838f02840e481c71c06308c6108c1d183e38ac79291790ace0dc494b8c9d0f520b44310803f099a40743c587952026203c401875b043e0874236845508ae0ab4295852d0d420e8a3d4cc1f0142308c79283710392) (ReplayFast.packedGroup 6 0x391c6438fd31d26172403f8ee1104613a464784dd05d220ac0528009273a00ec00a91730ee620348e78511264218cc3c5846f08da15842fa85291fbe184c2879008905720ac7e98e930b9201fc770882309d24a1c64787731caa1dec3ad8b0f05d243cc8b992a7195a06840e98d4d18fa313470c52a797ba442c656482b898e3a4c03f8ee110464a1c0608773101a1dec3ad85d1239e4c84319878b09f6145c415885322ea11ac237804521c5321e7238797103e199464352779f3a3dc26d0c17902324c446d081f09f933f2410e824f22511e6619c813b0f3143ee39080b9271543ce0288ad8a1d705dc6264fd582f24c42755cfb7016e1d82626c39d233a00140a848598f2e3f546268c6119023a4c8e7807f0ee61dfc40680431cc644c48da91dd2192480c41cc83910b249da626cfd51d5631327f4c40f071e1102755c07f05e23fa20f0c72503c131363cb8d1f1d560a5474991cf00fe1724288877b0eee1ff43b5803f21ee34447b88c4c9fab3f548794e4785e24c12626ce1321d605f41938d43158b1c0c21583ca89d319942744a338e323d4c398873714651e5e7dd91530f2e2b14618c47726292f7e0de816895c3061410447978f2e391c3cb84dd05d24c2c8c98ac517be18bc1d6865b0d92421418a8c31189a2b8426392a726312fae36285f30c212c062bc84b495ff15840b44ac5a2a63eec3cb8ac517d611e457f8b0121092fae23b8ac497bb0ac497d40c3a6160b942d781c925f245a402884db01852b1656282950f2e2f7499e8beb0562384c38186210eda17248b98ff9210a00249ce4beb852a1e5c174830c97bb1e5c87d9322818745e482c843b01852b163cb8631089e4d1c17484dd23262f7c30e862d0c5e0eb432d86c9210a19fc2f98bdd0ba61db47e387030e821c9c3328e1308722b125eec79717ba4cf45f55347a2ae1e5a723c4d71c8d4cf63329318a667174c3b64e4785d23ca45ef84a11cba13cc1018e470c0e0c425efc2e92616464c8e48bdf0cbd4c8e174930b1856309c8424bdfa64642125eecbdf17ba42125f5c2e926162fa45f59084a633132499044e18b4613823cbd1530f2d4c5623c8ca2a61f0ac41854797a61e3eec64e84790f2d4c3e23b8796a53b17cc30b52938d6a443a917c6890e193c6e2d98f1aa05f00f481751e18d8e196a56ec33b15b9447e1ec81669fd7007c00780ee884305fc08a80cf0cee0f2c10e84211f913f5674991cf00fe1dcc406877f0ef61d6c31084cf226246d48ee878b22ea03f42c38bf1a71e216a3cbd1530f2d2fbe253849f09e11e5e3cb911f23c2079c1788fbb1fd601fc26587730eee3f4c3bf876b191e2fc45f7803d1f66017c75e91fb012a04547ea51e1a23e1e5c8cc91399fa637923cbd1530f2d2b76987922c8f2f3eec17887971c5e01fc89c8ca88f2f0a546198fbb223e0bc48cc8e130e061e5c09a922f00fe2b748f0522f806a4a7474e47978f2e05fc64e8fe901051e5e63784cf0f2d47867f48c76a33319947b74add82ee2b728cbc5b109e9447e88f9153891648e2039c13100e5447e7dd90f31a7d2b76041877b0ffa2b741ce82d1223e0f1a879c2f121e643ee332881ea1e74c146334feb9fa637aa7f4c4cf19e93ece03f8f37217d3dc615892ec986710e46194f6f89964c827b5c39902c13aae7e98d289b4305fc06783b900ba000c868488f911e01fa66ecf5f02d1322e03f877b0ee61d6c3bf8c8a992746642724c8ba2a6025a619c2b1062530be2df86ad0c3530b62f686b1048516fe30d86190b7e17ca5bec1a104192c7e2668cf495bb0e740bb8fb51ded277e252849d09e5270609d85230abd213e0b781a526c1201e19d93468d731b5c1a085230d711e6622b84550b922c7a3b2c5f50c2d1d7e6e585d31b5d19c6250865e87470e747da413d809204f4853439b8ae64cca030c76500c2380a1cbc139206d0ab627c80f903ef04840ebc75f0f31018664980610eca201c8a28de4813b157c28d853480c3075c04e81f7026a079c03040a38db60e5a030c06100fe1ddc3b58773101a00d4060807b08f200fc73d8e93239e0174136827b0b9214448f0939106760854051875108de03d433841f783ee1d941568c9d1ae2324c04e847900a200ec00b8009002a018403f87770ed61dcc3b2807b1d26473c02f805d0b9217442e585130cee09b413d8273109e044408a80cd1f4e091c18d82cb07aa0fac1ef8161041a16bc1d18d9b1c560a9c2b38a94855b075c23c87651ae2465c0308c93239e3a4c2e585d103ae02743b2851305a201fc3bb876b0ee61dec3ad803f1cf2017433b827b04e60454066831b138230841d18621055a0e644ef81851c260e7c1cd8e7093bf4cac3748561252638aa1d1cd9b18420e8c7da49c1834207240de8d9b1f8638aa427c245048e0b2c18f833518463c9233bcadd00b9075e0fb8765193902760308c9303ee1d9405081d70cee030404e82a506e21b6c1c2807f0ef601ec64582c913da278434d86d310fe1f8483b9224813b19dc03087651926075c427880708f23f4c6d7804f0076002400a806100fe1ddc3f5876b014201ec8e78fd300be01747bf851117ba2f7c08880ed245e277c04e82ed13820dbc0f4838313c9277e4ef82f313ca0f84221484f80c21d940fb8c9303ae01fc3bd8f2b00f6137474d8c8b05920b444e782771b5e))))) (q (q (q (ReplayFast.packedGroup 6 0x329c060828300fe00f455790631c5a079c62091fa955f01fc7d991cf0a223b8441187730efe044401e828302d603ac6d084391c5a132c5558aaf012936863bb87eb08ae17243b591c704da1dcc40690df1b42184a694c4d1205d2a468e48a909a3702dc0c080e69a1b16a471d4cf58bd23e9c1cb4c6b8bd23dc25bec2831a8d2c7e2d48ca8955f16845be4a5b807a471c265809704da39aa3f8c1ad22610d06014806d21b201c2141c34105420a0c319c48f09ea01c42a98f9d0c350a0e1a0863318d62abc1a082a105061e5c52d87f101061dcc3bb880d0fd6115c2e48bd71a7d296e55782830f2e296c99880830ee63b8474991cf0efe20344118bc1163e1e5c557828314b64cc40418ee1104613a46a44bd7a36a17d42488614978b17d48744b1f94b62abc3cb807f1d26473c3b98ee10efe20344118b1f17832aac5b8d1b523ba44c47318257108e3b3c93c4b1f9a1a05fc67a91fe94b70a0c3cb807f1dc2208c52d8d1b23323862559c8472436216a558c40f0cbd2abe1a08aa785422a7e248924095230dbc1ff865f06221c8438f8ea494b713a470c46338682433431947f19c66384a3ccce6316b10ffe171879887af0c949da4379891a13c2141c341219a18cc1588341052600ac11383b700aa0bc45588b1f00fe3a4c3bb85c90f223e9c122824321223dc473a8215064e2abc5b88179092240dc5488a5b02220f841f783d701a62a9c5598a9f01560de437083ff0fe20a0a5b8c07f0ee61dfc3bd875b05620a4c894919d05a20e6418583e1218a44c46a881a102c12abe1a0829305623a4c2e4824300fe3b8441187730efe17448e792871ede132c31a8041155e05e42488ab307de296a557cfa721c6124481b861b0a8a2aba58fcf9d0c660d041588b1f1a7e0d04319829305622ac40158245042a01fc3bd875b1dc2208c1108fa7185e13a489482d116e22f02558c63315623e741a082b1163e0d0401582930562091411082151f4e30bc3cb807f0ef61d6c89482d117ae2f145e04bd786820a4c158802b048a08847d38c2f0f2e46645eb8bc1861610bc95a4ab18f2e0d0431982b1163e347c1a08797092233d45584a7983123fea319c3410c6618c4227848f054213d40388a79178131f62178fca8c331b24362861897833a4c5e08a248c6731f47e9807f1d26473c3bd87730eb61dfc40686331a5218847b0463380fe3b844118773101a1dfc3bd875b239e3a4c7e98c7d09d234b47b786331ec133d63328d2498fb1e5c7e98d191b5e46646da4c6b892239a2617c31f0646090258fc2930056123c73b8e750626481427a807104820134025842f063e0dbc2a986c90c3129e62a98c2e94bf123c969479985ce0dba1a0ca5f068233d43cc87970c6201ec58f8c6b01061ddc3f58457033e122c53c86350e2629ea635c17902fa31aa614c04f081a30a258fca5f0f320d0458f8e4719ea360404187770fd6115c2e482e9052a45cc26b8f8b18fa13da52fcb1f056233d43cc829506263e1475580830eee1fac22b85c92672297c1214f85963e0a5493b4f61899e010c8da91dd008243247b04e479d2617247234eab82f231c2723cb1f052a0d043cc8c6300fe1dcc4068dcd891618546d0c5f5236936060be8c9494bf0f8452f4d4d8346313267ac7970f32320a656ce3f06191fc63f887be98fb0144188840d18f930a68b98c28990f135c75d4c7d806a4e7400b804f1f0930ae21a8310984b38fc87f4bdd891621623cccb1f1d260d0414a8799184a0ac45ee4c299056091a612c5c913d64ce431a89ee8f330d0458f8e930b9201fc3bb876b239e14443cc8bdd8c62122c5128713178318d45144ba581f20172562c17d15892e0607c90e2963f3a4c7e983410f2e18c403d8b1f1702122c4f38a25059a18d451483f1136a05e46b14b818f2e2c7c7498fd30c6201ec24589e7144a2fbc166863514520fc41ee89b502de44246c44b1f9fa636c242cc5ad09e920ae18f8fec8f330ac47d643fd80fe3b8441187730efe132c7d98fbd03d62aaa1a0c82b193a20ac42c834117822e045d282e907fa43dc01d8e4487fb0bc403f8b81052a0ba43bb876b0fd61dec3ad8fd3007e39ec58f805d185230946138c2b1ae6045c8798e450f32013c1b783fd1f912e9642c882b06822f045c084db1f160ba442c4b81852a01fc3bc87af0eee1e443b591cf0a223a4c2e482f103422e041748ba51c2643cc8b98da117ba2c7c6138eab1ae52f760be807f0ee639543bd875b189a2c7c6ce4ba5852a1ddc3c8876b05e20ac47b88243064e3f5458f8d729703068414a807f0eee1fac3c8876b0ee639543bd875b1d2617240e982e921e645cc5c08e1302fa00fc87b8c4d1aa22e943cc910a970315ec1588f7117ba090c9bc831f064e442c9888b8097870cfc19b8d4c978320ac89c4bbf901a1dca210c1f30f5a01f21a0c82b0f2e0d0414a8c7c86831e5c4158bc3177e2164178803f190e089c17484dd21e63a4c2e48cad1c8a002400b804f1f4e091c15891cf00fe384c3bd87730eee33d43fe876b099a01746e483411ab23734381842086832f045e283390682353687d836e995b32b417482b1061932b670981a10f2e0bc403f877b0ee633d43ad8e55099a43ac6e481d31b01321e415879718fb3f4c6d7482b9c8e321c7e9807f1dc2208c274882b052a323a415c4c710b2) (ReplayFast.packedGroup 6 0x2e1488d8eb1180e30fc4ca839d17512656347867f0642278c15985f3182626545f142a7816626841538bf91d3e0adc25f90db255d0a9e19092cd1faa2e2a059cbf9134243341a98361064203040a282a7259612fc74f82b7269a0c8418f8a110232265c4cc80b306560e745cd40b389be02cc23d899c94230c8418f8af315ee2bec4ffc32b073a27fa153d0cd06c20d4c06081451ff200ec1748321186e4b341538b04932b174c50842a7864204644cc899526a22e84055847b054e43aa9a8c3210232266418f899708fa476c3b4880508aa03241538006a69b4b3461b49a197f20d741b0857b1342077c794534796924cf696085f526730ba426e86270cb926865fc90cd26624ce459f89a1170a061c721849f25c1268658285a50af6137c1a98361018204640a285b513414ce62d284c91e294cc6866932388f62c12966c57325993f260248fc894ef15cc0b44a6d94ee0ef45365319858649fa98ac0e9070e03ba988c47d05054c1605b83a92729114e2e48452a5f7201431952f188ee0a0a972c0b703354b4e2f792a7806e14842428464a53b05bc6ca5293806a0ac414a833b2525437623a90dca0af12f482b529381de007c9164899867600d401f8e7900ba09b4088889924594a360178eb098d70a546354c2f852a30ba89cc479227149e63e59026a4ef00fc43b91652179499e28884852401490676d830aa0eb41d402e521b8aca14ba8aec57303a645728fdc823104a3b84402876b00fa485406692c2a33317d488f513b807e11dc4118821104a2014406876b08ae4b0402f85c90bea09b430951398eea19d2826d04d2211447e2428614a22b02ac8b64bcf897a179c8848519179d442625e8485251943fe23d9162a1ef11e48b150eb8ea21d9c85e50e983a64c0a872c0b7272943668668c9697a71c0c5e950a5a19a320a845d0cd191941ae25d8ebaa0c70dfc13e50098d620d2a7f6c02d20d53f560c390109f9311240168f3294ff06f404f84a702d129a62d484e694a729fc529822d14d13ece19582329c9705fc1958e4b01053ac615b9392972b0a847584b91972a2e441b74fad856e0c327cec4db22753e160158c2e8f731a0c11247938f261ee27b0c2a1225d2b860de8ae09e371b2c2ac4ebd9ad605dc6a94eafa5e2445273bc6c50d9219e4341929c85031a041404e6b9a4205f469a4633867618ca734c9b913661cd44df4633806a18ca0a8c15102aa0014719c497055d35d670b81771b492f5e01e90bc97a710ac1e34b9387d603b25c7c18f1e352dfe94982408523090c848911e850b0a44142836e95c7385c0be8dd08c67115c22a85c90a222b8a132c3d102d1034e06982a10c66034c13282a100fe1dcc3bb880d0fd6115c2e48bd696fb0ad45c7426581a6075c7dd8d1304ca348469f8ee110460c5e6a482ad8b520aae263919084cb3c9c690426184c209941b740d3855621040698c9d16fa034c03f87770fd6115c3b587730efe473c155831703ae0a0c1788fb3238e0ab45bf84cf155e079c7194b7d9a7e034e2ec8b7c80af08bc000805701a50ab6350807f0eee1dac156877296fb01fc3bb87eb08ae3b84411876b0ee620348e78b7d18c52e3e14a85e92672482a5becd49098e138c2d1922a85570aac1508633050638b40eb8b7d17262e3c1418dd102f23c9c5e0cef30eae1dcc770877f101a208c5e04b939f760aae1418ca703ae0aac5be803d05062e3c87b8dd0971f0a0c6bd42aba2a6075c5be828305e201fc8e787730eee1dac3f584570d420aac6508d75055b3ecc01e91c706fa0ab2155c1e705060bc4653807f239e1ddc3f584570d421dac3b98fb3007a471c1be82ab055b447433b42ab971e2e4c8fd41d783ae2f4c15541d78556210415680c103ae176464e8e338bb23ecc03f87730eee473c3bf880d0fd6115c350803d1b8e432408b90e32351075e15582ad1c66075c64e4aaf86fa00f475e8095049e2aba0ebcfb3239e01fc3b987770ed61fac22b86a1238e0df44068ee1007a079c18b80c105e239a426791a91fae03e4114812103ae1d42734c6c12369391e35287109c6717641564dcd816e06040b34da1a626329238bc71702c50ab61558bd30559321615082b925c92f4e03f91cf0eee14443f584570b922f4c1508029092204e4676861b002a005c07690df056a499a5e9d1cf0a2201fc3bb87eb08ae172415082b90c9200a409c8ced002a03b41f780e8979f0ae4324870b21490ab615582ad1083122c72f482f8916134c2d69166855b030469f91cf00fe1ddc3f584570d423b843b58773101a318c33a8c63098e39e4961919b06fa0ab23e1c5a31a911d7e1ff865c85572a9c15545d980fe1ddc3f584571dc2208c3b9880d0efe2f048e745b98efe20345b84517a116155a155c75f16fa2f4c14182f11f66473c03f8773007a089c3bb876b238e1fac22b837d0d4243943a884fd0ef61d6c060851706fa439441788410f86176413e85b9049e0aaa0ebc4fd03ad1d7e5be875f179e2f4e1418ca6979f01fc3b98777101a1dac3f591c708ae09b42e48dcc955f03dc2028eae8ebf2df40608283155e1d7c6508c8500fe132c78a87730eee473c2d2877f101a1fac02084570d422f3a3afc0c105063ecc03f803d0ee61ddc8e7877f101a1fac22b86a10ebe432408b8bcfa1c647723afcbcf0ebe2f4c8fd4aaf8506)) (q (ReplayFast.packedGroup 6 0x2ef4013807505e20d741a980491e664aec21e8c03062b109c45640fb828e304c059821905e2137c18a80610d1e2f4456f8b6d008611dc44582d70f021e0c3bf87cb100a001c4088821204e115422b84fd23ba4a1c31286230d42205c07d938e8d1f11dc5734493828e02cc17884df09261a3c4cc82c313ea2bdc57e8b0d00c219a45758a1185ae40524fac0b3028e124c347899905860bc426f8a1117b62fb423e806113e928460a3849301661a3c4cc82c306a60d7c17882a504ee28445cc8c1a9423086413b82f109be0d7c1ae847d00c24ea41778efb16d92666582835306be02cc1788493054a26645f149f596b2475c4eac66905ae46124ccc277139d1a3e059814709261a3c178835d06a610f41af82a513322eec5ec827713ae274e2168e18933302cc0a384930d1e0d4c1af82f1054a0c8418f8999084e2edc13b89d3077227524ccc0b3028e124c34782f106ba0d4c21e835f054a26644eb468f85e20d741a9843d06be0a94347867f063e2bd457b8afb084e27947588a011436190c2f9499984ee2f8a249c0b305e20d741a98999087a051c345867f10c6124c5de903b1805124e43180b305e2137c1af835d00c20bbc03a803109263ccc05982f110c6137c030803b06ba0d4c4cc843d13ea11f457a8afb15d6109c83949f581660bc426f806106ba0d4c21e8a1106420c7c4f989f513ee0ee4605915b16b92846178835d06a610f4345867f05ae2d5c81d8b5c892702cc178835d06a6266421e814706be129400c899514220b0424982ef06420c7c45588a9115a229c1dc82f305ee48ec57d449381660bc426f80611d362ef460d8c0305a219a42494a1180623cd4045499980620c7c19182bd0482092405985e90c160edc113831f1332270e3348c3e933328ec7368a08828f0c8c18f8033207a051c15e85ef0491051e05982f1207a12fc508835f06ba0d84544804905de43840ed92b9028e2edc5ac8b9b05ae068c4e14147a07a2844544804921c229241618b75028e0d7c1ae835306c22e445b68999176143860c58c18989739449bb414781662844024803b097e051c26393710f0e21ec5b24b7594222a24024903d14920b0c0598c4b17a22d5c44593710f0d2a265e480b305e240f452482c315122dd41a9835f054a2c14059836106a640f4544814504ee264408c8b8496eb02cc5db8b7517da2bdc33490dd88f649da544c19315112e66334923a949302cc178903d06be0d4c7658be303262e64152836106a605145e48b85160a04645244b99a07a3b2c0c9818b0166284401d804904322e645d48b8510d22d925ccc21916ae2e645b9888b01564b5285bc47b217940f681e8c06a0e70b5c4fb503da0c202cc5e482f106ba0d4c21e868b0cfe40ee213871514030c8418f8a0114160ef45104efb85ae2742758c9d7045a2802625c5c925912a26290903a94ef0ef48ce41d7a16e46720a3c5c91f0d02ce5fc80b31792075c0a34a1180ea11240198f32828f051c5b247b38a4248020a3c7b3218a051a4e6c1a31dd9271e23b80d28f67051c3d992de938b05ac040478d86420c945d88a771895051e0a3878d0f671dfc0218a1122611e3659f81470ece1e343d98f8502d62ea45828187031600f45c28c07217a046423a847d182648047ab851117c60cac06d47b390062cfc0a38027175230640c3818b0f660c8c18f8c3f182611dc22b87d10b920a841238be28f67121c96587b30faa17245c28c0717c626ae10c8fb2854f0adc0cc4147967e0d741b0814703b630fc4e281a3151205b406081a3028e1d9c40189c7160a26ac0cc82b71d3e0a9c60992ab17c5271e01e811922323bec8ed84750a22480460949c5987e068c345867f06420c7c81e8027138e27145c28eb10e2a2734603503d970a2c140d184cb1f7a1dfc410903d09d2311a81ec47d226e304a4e6c3bd139930be1598031185d266610c886883af2f24059899903ae2cfc8628b6483af26645fc8bc90166075c5d481a106420c940b4857316ab2d940d68c3683af2cfc5aa81d69f0b2ea460cc35d06c20c841928161229e4b825aacb651e4e1dcc544c77f2261268615a82a683af075c5c2847721ba304a0ebc1d713422c1460990e1170926860698b3e83af26840eb83fd167d26865b2803d167e304c4d08b8483af2d540eb8b10933302cc5e48bf9057646b460c8f85160a2a244cc911916c926668d68b050c6204645b284cb007a2664508902e951340f493f8a89170a061c5d44a89a07a49fc1ae83610642051c0ed8b8503262d9460381a3073a2a2281ec02f17093e1660c91ad1e2711f45824c199716304a5d0c321064a06840d181ad174229dc60c4b8b85762d3e313903c942343240d08321064a2ea453b8c36933311f401e87810f0620143b5921508ae476c8e38515018e04748b747dd86460c7c3ee42a785263e12059cbc917f202cc1539331219a2c144cc844900ee00dc799803b167e268601b831f064a148407680ef022205ac8394999933243345728aef02f2131c78985a9161d0a9e0598bf9219a0a9c4ca8b05133300fc4cc8b13217a1d9c3b5880d104a4d1c43b8665169d26668b18b84932b11dc23d8afc854f02cc4d08bf9167e0a9c8668b05064230dc61f90e9175205bc03e8773101a4cf2153d0cd18262c149888b3e816726845fc83211ff2002405982a7269a) (q (ReplayFast.packedGroup 6 0x2db66c58dff036234ba56dd3b104892b26006801500d92b1e00b800f00d914265648ac715b61422564c72d0e6a1c9c5644adb8e8e1cc439e8ada8efb1df422c4b5d898227425acc47f16b12d6e23f924496b314847b34b578aee4c125a4c5350ab12cbe16b8c8a965b0f6c0cf4b29a66a1ba2592c1931c852c861688fb4962716bc9084b1180924c1a587c1a322611f8e07b922323f90cbe19787e304fd18a636085b71fb5092601a833b0491040e0808103013d14263928a2082b728cc51b41058c52171a06ec10502b603742844b0d8cca386257cce9b082e027a57bc02b21ae01ba57ac18d21712bc623d83fc95df12ec936486d806221b2575c4d709e52b9e0328c0c95cb3e549604adf881e29fe20486f68fdb00e414a87dc8f53019c3d48665188d1ea67b78b648f331e840a9445d897e3a8a033c45d00ce304a2bcc31f064a20ca296c0291d19019e61f80670af214b4069807f0ee6203431384dd1ff20ba401d87988d234334069457980ca11f47dd8b048a5b14b42bc8b3f00ca42cc0c681910d2115e60328b3f030642ca296c31f05830ad414a85e90485019e160806717f10c8e18f8325005e1ea2160c579187e14b458282c108fa1fb453f42c18bd20c8c18f8ae7006a2b7c124826d058248ec4e18ae495cf1fb47898a7f903e29fa3f6c065063e0c9401787ec95bf0c8c18f8035048d283e2608ea28a5b15e461f89c300ca283c53f852d1513064490e452d941e11dc2bc831f0a5a2bbc57b8afb06562822296c4c7261a208c402845508ae1a84412876b1042203403281e7007e48ec960919b25860df4915886f04a214b442d8bf50f3a08a4543c677024129fe5728b29252a2c82507c57908ee30fc4e18227141e0b045728b29162648ec43b827310462084402880d242a115c9608a498a2a2fd2507c31f0bd2218c1218b2d15c9270e23b881e8af330fc5078a7f001200a401585791512294c5078a89141e29222bcca0f00ca15e456f89c3162604fc2488477063e280c4ce80cf01962a1a4e1cae708ee270c40f4ae780ca15e45738477103e19ac5d94ae780fe1dec3ad8065215213747aa8e9b03420b4477a8fc3092e409c5f44adf80ca42a45948b7717fe2e747e181a1234929fe61f8a0f00ca29fc9448a8996b62c4423b881f0cd62dba543cef3167d29fe61f8a0f14a6292659482d708ee2922529c4770bb1292626580651cc61e043c1877f100a2044410845523ba464428885290b4204fc2488556941f019401384c110c64aec503cea30112060c348cbe31752301c3488b8493ff433403043f386420c7c15b83f293f7283c50383bd146927ce25f89d1830642e23ccc4c7213611ba3c6c485211d117622e8c3f097a179c82a445d88ba1e345b243f388720fca3c6c02d08ba27fc5248799161a00f41af836106ba0d4c01b8b9100722fb4265821900fe1dcc770877f101a208c04a81a108f647743a884e30b0602ac3c64799805a01943cc82d105ae274415c91aa93a3179c25e84cb00ca2be403f862720a200f477081db10460fc423d84e30b423f423ccc4bd007200b41af835d06a60c7c2f39051057201fc15282ef0ee627444f989fb0efe08b43cc4a4980662cfa02bc00300ad27fe61f868b0c4e076c81f910888bb00b422e8b0d005a00e457b803315ca002401b8aef1ff212f410c89ff058a2bec89e8e4a93ff189c019802d15ca00e457b8065001200dc5778ff915f20d4c1af82a5063e27fc5798b4f02e6179c0ed83f1161e19ac52949ff86420c940de818502c1270e3358b9688bb11744e1469186420c7c4ff457986420c9453f445d94364424242845d06a600b41af8039054a12f4019800b00120194345869106420c945248a870c4e1374828909703b60b142bc83f1037a0582543c0650b5e37640e485990caa447a524c5390c35286e0048ff89403179c88f49c38012270c7fc8c00938700cc5a4807f1dc2208c43b866b189d124e03b8fc88167132c4474065979202cc0328ee11046131c27385a9188d02ce05980678cd6311a031c06700c60092032c07f00c9076e25e85e70c8d051e57892c080cb019459f40fb857e17a47b940658926051c05982f109be019407d81db176e2ef45ab84c711161dfc4e1882117a219a498641db892601940ed8be31387009c191831f058217a412441db89be02cc17881470926019407d80271402076c26389c31836300c5af8669084e0b5c5d087d693870c8c18f84c713862db45ae8669261a208c4138f071e5639bc59785c91649270e263888b0efe20844e1930c94032f6c5f68b5913ef11dc4eac04313a9076e0138323063e0af478140fb804e01d41a98321063e012479a8f332172022c25288ab11523d449d388ad077203ec0308bdb2496300a07dc86325762f62032c493004e051c03a80b301f6076c03280491e6611dc4ccc491115d01960598147092603ec0ed806516ae131c445877f10424c343358bd480cb02cc178835f06ba0bbc0a3849301f6076c03282d708ee12444fc406581660bc41ae835301f6051c24981db133210f4260802700ea0c8c18f832516ba11dc21389f5115a280450b80250c8601947588a1a93eb009c04549998926009c95d41db85e20d7c1ae8361177a26645af82ef05ae2e844fa90e10586076c54349f5977a0bc41ae8353087a300c21389f69333) (ReplayFast.packedGroup 6 0x19419083250956309c5b58ea1168a43145d78169091a2fba255c0650956307c2468efb167d12ae5fc90cd16ca0c7c192804321921e0477084ab005204e44e280e689573c9c5c2414b97f2052c240d1af08433eec9be414b960a052c9bc8bc917f2281c0a5814f0956423c2408420895705ac0b78f848903052c5fc8481096e168427684ab0892053c1af836100a63ccc01b832506420d74503908f03c6129c0b48c3716ca2e147298ba88843108408c8b59170910865aa8420829f12dc9bd414b97f2281c3f687a9183e01940a5814f173606f4794414f80ce019403f87730c422a648ab8be882972fe450387a9183e01940338bdf15e601fc0338065140e1dec3ad814b272e4c2a0a5c77b0eb61dcc2638067043218848ce93170f162c2c0a7814b007e45b25efc321064a2f7c0de84a702c23e2c0b582d101064edc3bd4af380ca019c579807f0ef61dcc3ad880d0c424ddc168930b175e132423d878b233615f478a47a9983e2fe450393230f514df60328c1e97bf0c841928bdea6f711fc7404a07940e2cfc7508c1ea6f316cc23f84f4940f019459f8033097e0fcc6178a06a03f02ac3e6c219203e4c343aa87810f9a02540a6919ca6df123c8cb4f379e6e01fa9b6c53b08c13cde79b8e7aa6d310a417f452d863e0c942964f099cde3c2443d536593fe124c606535f832240429acc07f1dc2208c8c3535188f6207a9a6c4cf165d4d1e16b8c4b11152d8616b8b60a67b18842e984771f8d4cc62c9841b02160eb43448534a65f101407b8ec8a62300f4265807f07fa456c785530d8f96086480e8007260f053c8ce5305807a406a778cef108b14b8e22584490a4d4b262b990e493bb1c944ee46cf8d321b3a925d24b19ed4ae693f8cf6a55f21346658cc302da3362950c6ef1d0d4a7633386651c050a1e0158286a52b132c23e902ea513341467b85d319c54a0e0138086a4ff35b40bc8dc0a4f711e4141527785264962936cd7b24f636928dcc66515c90d8e1b1844497ff132c5ff44b3896612b40124287850e46e292ccfa715d114fe29f85b49fcb0dac7f2524ba53a3702922c73b1375119e25e8466a46322f445382f51145220636788810b552a0e39d8729150548762608646a42738446e081711b29483e0019012a40b168c87551fd98f2316c0bb8c94a3f3126c24f859aa1e343c417751d7881a077a542c72f15091fee3fd85f69aff05f40bb8d7ea37308841224ebd9d7a35ac6c8817319e5418e6cd8e1302ee33ea442c24f20c60dfc34c8884a3571b1436486169e7f3cfc709489191220d02586ce17161a384a8c8c5e90c3545ee70887031c454596363840f10553af675e8cc302ea332a75ec17f1d793a362568e8ca2c710247c9425d86fe1f9a12cc25d04b1456e3bb876b0ee61dfc8fc4fff827e3ffa897c13f225d453e24d865ca28716cc709513d80ea422289acff1058d376e25f8dda9d1b127c7465127900a446689e8456a2231dfc3c580950ac246e2694c1ad1a51395e72b90c8a20f3f9c86445ff8c4e0ba499c85ff1f16197c72d86469bff010c2678dfea1e7135c95050eb89964aa48dd410389ba0124050806b00da2be40819258a1d3132c40187eb0efe20344129017a26247742c184e29f2b08e47ca425984b2009254fc29b153d3a3e03b84dd1d1d3f665f684b4997b12ec643429d8902449a145c13f202e0a741458cbd0396071497f81ef112132f680b813f25f208447ec843300d632f44484f6d87d21c4a728c7a10f96313204dc09b1ca20aa2750c4bb1741376e75092009b0b376c1ce8d848b8317041124b018c42086431d8f6d055d171601182250d1a1a1c2e28b00a1c3122c5144fc983263f22746c4471f2602dc2bb8e8ca1af0d8c1aa82a4a14312ec84dc48b23c51e2689887890555410682091b49ca742847298aa4a11f12dc23f91e2a11300cc5f684bf09b23f6a5ddc03f177541ce908903d89621e9281dd231140539ce07c8e72a05b12e44e050298db646fa80ac07100da01348894fdb889244d48814bed89422fb27ebc2ed1c893f462bb85751fc53f2626082c325053f0e43391109f2b0e149344f738472437a254c4a709521bda7b7d2870f12432279ac03f08f64b8a789d0c90f12301273cc4bf217132be13b8e788e3305e46b545098e3214224e0c4d509e51b6614490f28d731b644e045ed8bda1ae256cc035195d06a61448ad8815306a40544f03856248121f9c19107e53bee25d8e5c8f8302dc3e047dd80721f72418c4d910613bd6025937c9de7136c9974eef856a482a34ac37f0d293ac62678fd68cc713643314e9d8ba2484a746c079220d39b637684b4980f222c7428c0688cb00b42f7829b08ca090c0718f3c9c9700dc09a85211d39390e0d184cb007a40b48f34dff8cbe196416885f521112bbe2d88aee9b1702848c99058995b044481b4c8b827e124496b4c4f89123d5a60dc86313fd302e13b805e980f4a0413b847522864582600c2d10cbd2ffe2729165217d2fb6317910297b3063481c4bd59ff2013c174933b19592f469888060977b017c2fa826d223d2e6613b8b989777131c23d917a976f123c72e4bb3905a0bba5d8c659105a3e5a5d0c48b1cb92e762468e5e972f11e43d24b59806e2d625adc4b716b52e46006902896ef04c40c7820896eb3bbc8ee4b6f893e126c04d920f23b9)))) (q (q (ReplayFast.packedGroup 6 0x341a2a0c4af093a0ae487940f1a4da0d340798e0b093a004407892351096386471d87a91be103c60798e0b24da0d3432780d315e6342c7dd8e0b01a632ec0218b5300460044457854108aa4aac22b80f119ca172436e8295048e3ddc31a88a28a8312b425290e91f0a3422078ce0b0ba6339414a88a30ba2172c5a680f1117e150430188b3117613e431440f1969a2d44367888510fe1a6407846358d621adc35588c1116222fc31a88852309193e0798e0b00323fe22c0d179014503ce8d380f31c5d04b609f8491236d03ce1a680f3133232a2079c8bd0cd203cc0968d0710c638ea096cffd069a37c43348067098e22bc02a82f103ce09dc73e88a30ed21d9c3b5860d0c1e181c86b8805101a209445c88bf117611548cd82ab0baa193c44085110a52168443e85810ab2214c461812d0282211c363824d06dd0e0610c834f84ee3cd21a6d1a70892411c1a640f3a34e112492d926d01e60d36618847b193503ce936925b01e632a41a7834d1af90d3e45784490b92183445e88a30cd209dc7498e290bd2378a1a6d25b24da112465488b9117a19a47128ff300fe3cdc8e7877304e61454090c80d186d03ce92d88af03ce030409a889b024203cc65441218c1a183c30388b9117e22ec327838110fa221c429879d108e0d3c09040f3915e228c13d82771be2226c060844b00422b6491888bf0daa21f443f8887112a1f843ce92250da2048445488b301e60d3407b831f0d9614dc29a88a11eee15ec98f86dd0d7e230a918c8a305e2008c00880210db6153430480e9117a48c456d82f9215622b2936d1a71c5d496e4cc90478022006482351a7893a129493a4ffd88923892669c0190022334c01081311ffa428a77fc3591dfd29be671934719d529b653683b9077e29ba7c4c02102c60f6c0b44ee9830a1ba60e086e898db133402181ad012a1e163c28f8889c331b47748d0e837706ec9a944c98992138272bcc631ff2324262ec20f1ad91c668d3871902fa05ec66140f19976317407891a88aab1b142aa44f381da2e4c86f44d39cae3c9a12ac4d309ea13cc2a093ae84a70954129875496d70e445b54fa18dca3e82663c0cf198d48e637283e9207d3b2e15e8ecaa34f4ca466c4cd386aa0d5c1a9835b06b2469a38cccd30e3233ca669d32919a53b3603c804b27411a7e206840b1f150f0e1ba80cb0d3e0f0c7664f9587da3e52911c38b060e10f28fdc4871e7946c69a38ca6a2d7354c1078ccaa1df3ec424891be9db343bc0524cc786ea49ba472c0cd1db1235646a88d9045a239265fccbf041e331c66a432f8d4608b41974cc782da331a826c0f724453fae1c183df087d099e32c82670cbd17c625e85f10c95334631386588cdf157c2ab86d719a11776213817d24b5176e2ed866f0bb91f8e1c087e29ecf00b47b341ef8d9607ba277c4a7093e13ba5b5c25b16d5092619d8feb04912b4e26592b295a32b44569873d157d3c4603f8f1123753c9601684892361083e79281731b36083c6c692552099083e0b981791b06083c7dd8c78a09b05cc0b581791b0601ec0608ebd041e31e47928d9b09222eb45d4904d24da01fc3bd87731dc23cac3bf88231386365401684c72376168409f8fed1a2e44c40d08ed7083e10dc218830104da46fa826cff113863652792c20f02f205cc6c18c79103f123491c420f82e6083c6cd817922a6360a107c81f00f6030475e916b057205e40b98d8308722eb45d4816b08f641346ca91fb055616840698313264a083c1468f24a09b0ae45d68ba9209945ae0b98d8d22d6365492a91fb10ed49563358da6a2d705cc6c6881f00f6030475e84bd1fe6362415f916a903f11ec0b9807b018249b440f8a938cca369a320c35906aa078a198c0d1066118fe31f864109690fd61fa8a931bf12e4e5c980e8a487064c9245101895e127416190f3a13e1932124c2bf0491427e384870b1eed42362609252a07b062c15b8eca81bf037c9214a5b90161dc4401877f14b53c762b981628517121c2d7828a84830a4c93b8ac700e2090435a8f1ca0671364401903d1f093f3e1508fcf02553fce23d908c88fb00f4265847d25153f1e2f784850b391e6655281b10ace02ac3cc87809f0b11dc40187eb242220942d082aa817b02f466e4f0f95f2077a729c65f0dde412261bcbf5258130a62478efa984f44040764bd589ba2f52153ce9f054e40422ffc4d5097243cc2ff8e8097d30ba436c84dd052a3fe47c583110012005c6144be39d36013c186933b05092f7e4d689b905f226ca5d7c40f1f2d2e6e220925d08120592382c33b006a1c1234cc69909f220fa5c2c41720652dae20b938496ab0fbc76a4b45805201aa1f0c3e125e92c2e3558ff287130574787410d8d560e241a44107821a041a57dc0e901da0cec0cd412b825601340259254825701ac036828f02552bce0a583f31825271623c80d2932b11e490643f3932a0fcc0338c1e932b135424583f3213e30fa1f9c3f31d422fe44ca8283167d2656255847916090fce60f83f317f201943cb8b3e87e72fe46178be317f201941f986210956174c10c899515f611f47e387c927521994168826d247e0c424cac14b095626543d4c2190ba618843e893331d1620241de92d8895712ac5ee87a926f912ae3d484aa8fdb14443be47a99f762fe2255cbc906c22fe4866835d03c6) (ReplayFast.packedGroup 6 0x2bcc25781fb11761be403d904500321ff440c82970d9a437c3528f770dd61b942ec81ff07721d3c1bc86430d9e235214bc3890542037c1788af303f60f2c32182968713112406f837f037e12741788af3095e07ec45d904511b60f2c1c4842b102a31fa1e5c4af093a112c32588850dca3b9a1c4c07f0ef21ebc3bd87fd0df201ec321838907960f1c44a83270732068443e48db8892037c1bf81bf093a0bc457984af03f622ec37c807b208a1b3486f86a51eee1bac37285d901061dec3bc87fd10321ebc0ff83b90e9e0de4321887d0342225622481f5112a31fa45dce1b0b52370244ac449268220566df84c708f63c520fdc1bf06fe12bc24e90450c9a191c2f281fa8e7712bc256838f15be110234ac695130a260c39e894083f7037c0fd873b102a222632788bc902b037c00880210c1212542a4855309e5125624a8449102a325a39dc019054233b2270c4e112da25bc39c896a83f701ec224927f033e0d2c46c832b1ad906fe1bf84af093a411406f81bf0c8e07ec7dd873a910f23ac473873911d11cee39d8449192d1cee39d8815889211ec70d473b8e76182486f893112a20ef4491473b89c2112470d84c71e29138627089850e8a2622270c73f0e76260a24ac94b12a21cfc4a741fb83ce0dfc256844903f605ac0bb817f1c3630546b68c111b2a131c669900d2102325c0d08d3908f62a6c8ad807e83f710541cc81fa877f0efc47341fb895e129404182190ef61d6c60082a8837f129424e84af208a06fc20a8815082245320dfc4490712020c3bd87fd0eb60bc457981bf03f6125446d41fb8df211240fd81ff07720f1c24ac39d1b290ee606f83b9120e24cc39a8747126e498449a41ff8df2037c48283cb12521cd43a3892f24c224aa0fdc6f901be0c9c5aa926b21be0f2c37281c18daa261c3988982837f0e2437c80df095a11240088019004243040b48181037606840ff81fd037e07040de81fb1c7e41a48b8831105a2409c24a84e106560f2c80489270e6e24ba442c911121a1cb448746d58daa1cd43a3898a9103220439a8741131922064c3872b130921f62568449004205a499a88db11ba361418388d48dab251c39689428da31cd446146958d2a251439c89428d2b1d1c3a089888c9f22fc39c88c08bb312b4224802102d6059c6bf43bf877e1ce43a088e9040a250a1dfc8eb131208143a389448713112470884ad089200840b58177218236521bcc0df095a244446b89090e5a4cd492e838f121d037e06f88a481e339443c040e18046004400c80211169037e32785d901c2127425280df07e20de41c440df8bb2037c0708695095a0044010816707ba0e2426f848d01e10e2607086951ffa00441c4847508ee03c21c4cffd01c21a544ff807f0eee1fac257849d08ae172432340f1988e31247bd8e2e81c332a42ec83bf1ffa01fc3bb876b0022008489c847921ee47c48e781110a222e4c1c48d7681bf369c1df8ffd00fe1ddc3f5801902de03c4288845508ea11e406f8ca9113e03845a240df877e05bc06f40f1877e05bc36880df81be03c40cb889e8da33ff403f87770ed6004401085d9172604448f88ca9002200842ec813917251a567fe801100321b44069847508f21b5434a8e7518cd1a561df807f0ee61dfc2ec849d0086441c862913103421a548f18da88dab3ff42ec86d10572034c23a89c7056201fc3bb87eb0ef61eec3b980191c6a37ac6188d430432174c89982a11d66010c3a88233019235da368ce0b111a352235fc04310f51a562568f888cc3010c88345d986fe38bc33080f101be176434a8e0b1c3212b4224801900421afc67c8d3d02fa2bc40408c9b0ee61dfc58791311b3206840b182a10d9f33b40cf46bf81be271c683464f81be341a2ecc0df01e2112466d8dc50c9e1764690466181e2374c71786bf01e238640be866101021dcc40684af0892129486686cf19364b042fa8fdc8d9f44e465446bf80323fe406f80f119b63864330c6611c151a5670c80f105e2198621384431159037e06f837f1c5d0f8624e80110116022488d9256877f03c46e94389891622ba1bfc49d094a3aea18ac6b70695037e18a8e0b0022446c18a8e0b093a212c18a8e0b01e21274008808b01120adc70c80df07121b4445588ad07c20dfa06fc3151c161afc24e801101160adc70c83bf114e0224450866111561b544568307117a228c12780df06ff22a41de86ce81bf437c06f926b117e226c46086bd06fe1a5482688888dab07a41dc86d48cc30c5470586bf093a004404582b71c320efc33046d59136037c4544661893a004404582b7082a12bc252865e877f1274008808b056e022418188ad0da222840f4889b01be22a41dc83bf1156198446046d1893a0044044838911560eec367c71311811afe18a8e0b01e200646ea86bf1ff2349235fc0f10892371432783151c1612bc24e84a50f4a200c3e8884b1b691a6624e801101160f940444315862a22f2327c0f1089211dc6e2431581e2193c6e980f105e2019431a910108860c5470c464f8cd238ea31ac4af094a472216cc27304f611f422a84570086132c33491870eba2b948c28821104a1b0443782d90efe20343b5922b10ba40047de4603849e0d3699787bf04f9048623b8bc100f903ce3508273024103c62248e2501e6382c078926d069a193c06980112236)) (q (ReplayFast.packedGroup 6 0x37c25684490022008434c83e707a60fa41f18167110a235c3728cbf153a03ba0fdc1fb048d0bde1f388a4848f06fc06f844907120efc256802107860f9c1e983e905ee059c45d840b048e235a205c4492496238a1e1c0690e2606fa1dfc3e31d2106fe0df8383071211041ef88a4871312bc252837b88162ac20dfc0df0c9e06fc0fd86c501be12bc256844915ce22ec07085b50dae3ddc39d83d10e3a1bda199c1870312110492e8409266906fe1bd81bf01be1384116833286f70bdc06f837b002200841c480ef0a9e221c12384e087130bdc06f8449066632fc475873f0aa6238a1bdc2f701be1124008802101ce0ccc0df8cbf11d62364462873f11c6152446f80cf1ad906fe1c786c5095e12b424e84a525c22e6c7c081be86670bdc06f84492572221a17bc49d0022022214bc5910e45091e22481c1045b004401080e70a9603ba0fdc49d094a277c2a884f08383317467b41bf8dae3dda034c37b037e18c4257849d089212940fd864700d20e3c30481c106ba0e249478444838312bc24e81fb0c8e1794034837b071e1824362864d038209b40df80df095a12947bb8247079e1bdc768928f05ee12541ef85530459091e1c784af095a3c3453f843e845b0e3c25784ad07ca0f3c37b8ed103ce080c46088a91136227c19988a080d312bc24e81fb0c8e17942f4837b037e037c22584e1052e01a411686351dcd08b606f84e1077e110c75b8207045901a61bd81c104da06fc224801100320d741238445040e01a21dfc4af093a19341e783e507be037c27084ad0dee103c22281e7040e080c32789851252233447388ef066703dc1e14297895e1274326837b037e037c2248011094a00841ad8353071a0e0c7bb822d07ca0b0c21b8f8101ce32fc443422d81be1384256849d002200842218efd0406058c07380891d7a0efa0fdc8a506f606fc25784a507ce07ec1c78f0d2156197a0fdc1bf06f60f9c0e0826d0c8618c406f84a50c2607ec8a6840b21563fac1b8838d0bb208b44bc89730e5a25d2116c449089608b435185db10a2206c3b1887f0666030414b854d0c1b1abc29345d9925224ac396892e8a9b25744ad872d12c10a5e06786d3119d07ee0e0826d0c860dec1f3854d037e11240088021081e1b9432a8feb087e07ec1c6903f01da176417a89731252233414b895a8bb3004401080ed0892246c48988c9122e0a5e116829686f70dec45645d78d2a18244a7437b86f615360df84491bf90f2e1e5898d0e6e25ba1e5c7430e5625c21bdc1c105f222f21bcc73d117d0bde00880191d81091e5f98afd04ee2f6a0fdc023002217a412341c1837e18c406f8449094a0bdc1bc860d03821b1435281fb0a9215348b383891eee1b941e5837b11f50f2e25286ce83f70f2c0fd88f90c1e18144ad894912b21d2c23489570a7a25521e5c6a50d8a0c7c84f8f770dca0f2c481873511f90f2e7b985d883f71b1436d86a5089212940fd86050bb20f2c2eb8f770dca33422ebcbf30852300a1e5c25b0c62112484f82bf06ba0e2415292f305dd07ee36284490022008447a837b11f6154c46380ed019e07ec2148d6486f71d2c47e41fb889235a45bc909e838318341bc82f70c62037c257849d0796070432a84190c96184c30891711f2a15ec0fd837b0e921d1c4b58e5b0b1e23bc4b180fd0fce151c4ad41fb8af625d44c1897d12561d2c2db86a312da175c72d858f109223c44b28ea70a8e480c4ae41c18c1a07ec0e080de879718340fd80df03820de417b86310892112c36384190dca45c41e58ee68c1b07ec48481fb11ee037c25289410c1a1b54367c60519a118360fd837911ee3e544908643127a1a8c17b863108921b1c32a84190dca24fc8b885b70bae206c43f918f12861a947bb83cb905e0e221bcc1fb01be0de443e869486f307ec06f837911ed0bde0fd80df079623dc17b837992021d0447e42f781be06fc0fd83cb11ee183436288f308921a9447e873505ee240c5f983788c1b23dc47f874711f90f2e0fd83cb122a037c25784a5123a19743a38605123d0f2e36784af094a183432f81bf0892006425286c70796427c0528bf305ae2d7a1e5c631095e112425286c7213e19741e5838890fb12bc24e860b0c8d20566fe82d71a711b3e0fd81bf01be112436788ad085237f2367c4491bee22b406f8449085a36ec45e80df0e9619ac17b914312310f2e2528607229a396c8b341fb837e12bc256849d0896228c1c581fb079610fc1b3835d081e102440a460d895e1274252865d0c02191a1e5c60d114607ec1e583cf071606fc06f84af095a127422586cf088a0d7420788158dee3b9c32346cf895e127400c84a50862191c305860109c21974101825b21e1183625286c90d8e33421e5c4af093a19320fdc8a3071606fc06f83cb087e0f9c2ec8631095e127422484a50c9618340fd909f09e20e222ecc4af093a182c32543cb894a102c207914c877322f445f872d11850e260338c0c86ff1b1c1bcc6e51eed0a5e0678d5e837f037c22481bf052e304c2a0429785721b140fdc6c7110906fe25784a5239211240df80df03f60aec67b41fb85e22bcc257849d0c9a112c3258ee70dca129466885fd079506fe0df84491c2106fe257849d208a06fc0fd41ff88f601fc7708eb083f711246f041bfa4e60e24150844901be0dfc0df849d05e2) (q (ReplayFast.packedGroup 6 0x22f439688bf0aa2080c2fe86588663037c182c73311790436451851101a212bc252810d0cb21814300860704060cc2086c389021a0e2c06884af003212948b88069088a45a46a7865d0c02181c101410d895e1294182865d0c02181c08643b183ce0ec21e1c4790ce90f0636392a0849b137c12643bf805e4d221dac2eb0db10de62418f6686ef0c7c5e1437586ce43ea181c2a30f8d03163db80c4815b0c740564297898e3f12126c63117a1081e2448464838326847be40d181a223020dfc167255d034606f80d11111052633d8526821b080c03440d186ee15240df838f0d8a05240688069021a1cec220835d081e3ddc3538551038104361bb855106ee15240688069021a28ac0e085fd0a7a26042348968821b05240df8377071e3b44362806905e20fcc2a082070a920934181820306ee06fc20781490d4e0efc8c68297021a227a126c6c505e20fcc2a0830d05620f0c10142078a9201a43058203917222bc22888b083f706c46c1410d893a004401085490aa603a408692ae829306fc0fd83770a920de410181490d1616bc752420381a2230a0a4c43908620edc10280210a92081c256820302c60e3c36280190a7a043c1b7824d076a22ac0a48feb11490526010801101d212b40b1814911da232c46c88e512490526010801101d2127404484ad02c60dd48b5814911410dd618c88df11a62314470840306ea03dc66386c30fbd0de610280210022081c074849d011212b410181630b423af4070437781be008c0088019004222f439f88b4848f071432b41bf837e22b20fdc8bf01be1ce445e40e181c2081444f40d181a2230406f8725117d034606f81fb0a92091c06880690a7a15444b3895108a225dc2fe854c81a3037c39381fb0a9201a429e855112c6253c06885fd0815091e4af872712b507ee0fd87270e5225aa0fdc9850e6625ba0dfc8c101be13c41bc854903f6037c3a0806901a206fa0fdc0df0e82107c2fe897b0a7a258c23485d68383254c4bc845112c106fe2a8894e81a325cc228895a80d3037c22481bf07a613841e081c103f601a412383771ada1524068437781be01a424a83d303f60704395892d06ee176c468437789c2037c1e08069037e154c123c3cb128e2514394893a80d3138435281fb07a605ac03484af093a112400884a50e261c347c0860283f7070427083d302d600440108608838313841e9816b037e01a406f84ad093a1124008802103f60f640b3871307da023c0e08377048e242439b890a848f00440108553048d07ee06f83c111021384362831f0d563ddc1e083d302d606fc03480df095e127422484a5128e2514394893b03f6388c7c087031c210f0627083d302d606fc06f84ad089a112c01083fb078225142ec86ab1d72059c0fd893b0e7e25022ecc4e107a605ac00880210bb2182693880ee8bb306fc1fd83c11242251427083d302d601a406f844d0892112c8bd83f71d721aa42ec893887f713840348306878313841e9816b0022008430783fb0a9e03bc1e083d302d60044307802109c20fec2a780ef089224b42ec895e87f718d41e9816b0c1e004401080e70783037c1e983c10c1e05ac0df84491c2218241fd92b91b820adc2168dfc8c6b0f4c0b5860f0022008407388d1125a176e06585da8c1f13841e9816b01be12b4226844b00421aac75c816703f613c22a6c46912fd13c627889850e9625ba278c7410e8625aa086c10d24922c2a0fdc4e107a605ac24e80110042154c2a480e9021a2c2c92481fa89c3037c19881bf0d290a5e256802102ce0a5c0b143318a9a0cc403481bf01be1c4c1f683770e6224221bbc31f0d620dfc1f6891086630cc41e9816b0022008407786af037e01a406f870d045a1b9427884e112750cc61e981bf00d21124225860f12420ddc34d8713076e463c43f87e10662183449c460f81be112422587310c1a0f4c0b58069093a112400887130bb603443048089257118261e9816b095a00843048167257a1c8a304c16b093a1124008860381120702068c96101a224ba1ecc6b10dd60f64387454d81be0f4c0df89430a9a05ac034844908961c4c30186af0a4e1824116460380d21c4c1e986030c130fb4487460392ba05ac0088021125603bc06885db889235b22a6c54d12d917660688d6c8a9b1d2c3a4898289e313c44b8873112d913c63a4873713151386397894687a70f4c24ac1bf11590f4e06f83d30e8222f21bcc37901bd102e234897a87a7227c46080690e260fc445243c3889a112435385f2877f113422485f30c164c22183c6a51d6906fe18381bf078608141df806901be1124389917b11d50c1e1df81bf0786080c1028021095a058c1e9840f093a0044044820708920c1c21f838301ce0702183c1bf0786081401084ad0406058c1df83d3075e12740088089040e01a422482f10816229445588a71142226c18382cd06320524451822717460df4301440b860622921e9c3bf00d21c4c0df83c3040a0084256820302c612740088089040e0efc03480df089245ec4c288eb131a3af439680e90a9226221e1c3d307860efc03480df08921c4c8bd898512de1ccc4c643d3877e01a406f871309c10f0e1df80691f42037c224917b11810efe0df806901be10e445e84491bfa199c71142478a9203a20fdc449038106fe45e8069037e1c4c0fd81bf00d2) (ReplayFast.packedGroup 6 0x20343b582df174a466a304cff9001213745ea808b09424722301cdc10c62131c23d84df2556174c40192e7101a4b042fa8fdf0c3a4ccc4308b0c8aab19dc87144839ba21554079803f08f6180c2f38b4f0c4e0ae40ed84831a42336403f8f0b0ee609b429387a50ca601a4309460381e6155423d848319b2034c6e04483a67217d49608483101d176e4118821104a20143b5845708aa017c11486768bb305d43cc45d78b06466a2aac0f30aaa03cc6e8847b0bad1506008803f08f6208441287a50a4e1dac25384d90ca21b9402f826d0a81175e15d84c120a217240328dc1179a115c5ea8d21206615668748dce8aab2e2c6e845419d4a0c2a270c40f22e11036206854109c203cc2f782950ab2155488f455981e641e46e885ef052a447c2fa91b919b513862a080f305e22ed45dc8ccf09c207fc68c44e18a82333c07985591b6613849a84559a67215562fa832e8a83103494c8db08a4f00fc3bf880d23b22f14960450380ca0faa1a6cae504ae11ec91d8bff06fa0d32206c5270a82370c2818527081a4d4466a45418a4e03cc6d6847b056a17a482d82951dde30b431383d91a3a2df46ff8c6b1da5149e20685270a8113ee263847b10ee2b949738c932476208c41088250b6e1744437901d101a1dac42a885b09f6466c8f8883f107603e490d454da2163b622a0c0f31ba24bc466c453d8cca336a293cdb1081a03cc23d82b50bd2416c77782950c4e0f640698b7d061a32c46358dff00d230d21ecc2b505823bbc14a83d905d24902281c6651b89139e15982e909ba2f8a206c0f3081a139c6e884f18cca374a273cdb105660bc414a8dc108f6131c43b8821101a466c412876b15ca00c401f92e7192647c491d85c906fa03e4128824504fa08543e2879d150d13863328db4881b03cc6d890b509820aec82282951dde17a4315840c895f461c572882310423c1c3e5880d0c423aa4737901d22ea466c36f869d0b6e13fa252c03f098e11ec43b923b25ce208c13685c91d5910fe9738e41192503ce079843f094912b662a9320894b36e46e891871046120e770807f19b110fe079843f090636e224ec76b2336017407c84958432188489f9376890709dc91d86691ba110fe079843f09064a646d5448381e610fc24a86690905125621f848310ee208c783848527121f52241d2991b65112e16e8876887f131c26f8dd11b8236e4030918725523482079c43f089603ca232c80d23324b02225ccd91b723fcc3c68db081e710fc318803f08f6370466c8db900fe3a4c7f987731e1603cc8e7443f889610fa228c03f08f6208c410882522762014003880d0ed61b5c22b845509fa4b0402f87110baa1b74314444d8c4e1374668865d00d20bac61a92470ab1112e6dc8277247611263358dd2887f218c6d8440d96aa090a205c4c708f64b9c649908315c9100e195834b14cd0fae008803317da12fc03a82e909ba0fac25a43fb8c42086478387b50f9618ec53b823281ef00f4265923d17fe13948c2827104f2208c4108f070f961dfc04a80f7080a1d4c10c8621233a18e431b86e10d3a173441f80070a0640721f5c4bf0066440c377865e87c317e466842dd807a132c41088250efe1dac04b8095238e42fc16e82db01ee1f921ecc4dd0c4e0b04174865f0dca31ac76a431b86360c743a843498d6e0e141a443d38c4208643e8880910061d6c3c593070ea10f2e195936b1f650d1633284e6821305c46a64101802202dc017840702c61f040f1864102020424856834501cd0ee603f8cba84d30e1411e930084c70044131826900490e260088f971cda0eb21bfc47b195d0dce6dc816f1b1909ae026826a86670f54071433187d62c2a197d2c1060b2efc03f42f78d96155216cc4c70556457c237425d85b248ea116c6a50e19080e33591fe821b11dc08641e99f5e384a06fc18b263103461b9832e804711e423b8ca080433ec430d401988ee3202008c0df004600640688011004208b445688bd1152080c3a38e5b117e22842a486a50aa622c41bf889b01da0d7406781e922e216bc5b9422d81a20c7c358837f0407037c00c88ad0da222f2070c6c51e3501a63728e468047037c45b8019115a1d2c45e401980d208b400c8383071210fa00cc0e101a2006445886af0046080a116c0e101a2006445886af00460f8c101c4490022112c01088330a4d0386068806905ee110a034c06901c2037c18288b680d30bc403483f301a2080c357837f1185038600c88b100460344257849d0892112c3578527045a0f8c93590450e25008e068801100420fa407080df04ba3db401183e1066246348f4844101da0e3c91c83b884bb097445b433187d212b4204840d26690976198825d01c203441f4820303361abc97184ad01be0ccc397838f117d0cc606883e90032230c372903f1161097607080d107d21274008808b04061abc12e83311185097675f844284070064458410d88f2327a070c0d107d205ac00c88b101c222f406f8733207e1b94461402381a20fa41028f6d07c2067a00cc0d1089a008c008844b0032008406f82030d8e1b94207810d116a22f41e587450d261a9445f410d81a2080c72d88a1232a22cc07e840f22e215ec37286c7021a113422583cb0d261a9412e88be879701a4068835307e60bc417b843e840701a406f8511095e12944618331116e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe1e1c38ce318b633ac13b923b089b19ac683438781e60e1c228844d1922359c08c8edd1775113626084770c862a8c155866b195239f422687690586449a226c5a10cd6189c23b84c71cfa1da43b388050efe203422b845516e24b048cd85c90a2217d4294921d089a3522321c4c10c4e11dc41188250ff220143b584571cfa17246389051243a0b0c37c86630c8511466468d6302321cec5dd438781e60e1c6eb8fc919222fdc31384511dba0aaa228c21908ee208c2288805213248721c3c6a90e962a8c3358fc908ee38642138ca91cfa1da440291231f92386431387f9100a115c2e4921d0df23d746d383bf1f520e1c934474b9f920304260862708ee131c4118827104220944028f2b0efe20343b5845708aa190c73e85c90baa173c2138b07160648744458c6309ba1bfc2b087e90c4a224c23585f519a2197403482d11f4a184a354cc8d0d5234ac8468d890e76390a354c62709ba1aa439dc5a91be11aa601f8477098e479c16c88270bea3cac32e8df105a2108a331c42702f64d5a321cdf91cfa325229ecceb19c639f462d44498c4e136405c914d0cba1c7439085f91dce1a4c36b80208483136c024806505460a3c885809e81e703cc224853d09120a8412085ef068f186c24485ef244e1aa415092a70db6153c81b8af71f4e0ac41a3424181e614f43218241219a131c03f877b0ee61d6c3bf8db1043218848ce878b07321584690804322621d440d0814d014e198a120c0f3089214f432182411fe236cc8668d2300861224150861900ca086403f877b0ee61eec3bf87512262398c05381a105a21cec6ae80ab1b0600447e8816302d2067c1ed83d106151cee01692a70a4204e42e48c268e6710d42a687228dab0b9c1868311085e0b32008c02d17da12241508f87244e185430d849b0a3e14642fd85f90b861b6c349801106de0ffc38f865e8cc705a46c140f381e636e2305c1a105a2198a079c0f30c86182c9a68d2081e7190c305844901e601fc3b9877f0daa222c69146d59fe2320a31ad10d0da1182e6dc844901e6320c02486d5089203cc12086430c6a320c03285c1098e36c403f877b10ce19a4788860b0e66168c6e947339b9e1d6c43386310592188410c8ea926ee0abc37c82d107320e6c426819714b9182e33493888b83121c024802d09ba01dc82181390a424a9c43a8eb309420a3c300860b239220b42ad836f0b82041a31ac44901e618d4641401180223b3231fc0110c7d1cbe00890308e1f00445c2426180220982083c011020d018e008806284b3004412c46ff80223a3a37bc0112185194600886508ddf004479946e780221b9a36cc01121a912d60088e7e8667004425a402580220092071c4890bde178c14d86d525ae3e1c913925923ca127c25080e306660e1c1f68fcb20921c7c37b46d589122ba2369c26d051e0a8c17e8fb720091b46032910b1e451b3e334932083530b44987842f086a3f2c0d492b48d570a4c0158e89154e3d8400b8b7f1f4d1a9e18582e7256909962b982651e391a9615f920a8cf701241cb46539f16013c20d81de8893370422486430a7a11dc348464384823362224c24119b236e46e084491385132e15084891bb601c21a5c34b14050b1e8e0907082b30b5c0ac42418a7a0b1c26582408c730cac31c44cb9d3e0adc9658dbd1b62132c7ea85591ab518e62439023081b10345014559865640440b584bf054212247c3807124021724088851113561e4c06d44cb897e410c15342c784823a7c321853d058e0b0c33d8db8858f132c1208e9f058e14f2265c639048314f401384cb2236190c12082b7008637046e884770ab236c4149830d1ba60b443329184848314f426582410c85187623b92ab0d461ea430e4241804e446c6e08dd10ab209046d8455988ee4aac3518558848340e415984910481132e2658db88c733fc429e44539ee2114c94944ff88ee188402184c715464614411882105b63c1c80e880d0c6e18e48da91dd0b96174442386ff09fd032611780c9112505661ce8567036242bc3c087a10f96194c0ac46a388ee40cc955467b8cf6374234dc4c708ee19ac33a44cb8996190a34cc027030e02dc09c93450c82428a265cdc108ee132c445877f10421124272469582720efa321c6431a4119ee62793471b6119d68ea888a8cab131c23b914125ce115c17a8ef88ca70014154464381e6429429e906f09ba44b4024864300ca2f34792464d80223f447ec46438a7a009c26f864d2576190a326c53d09be1934321864f802241bc2608e8f02be42e2326c53d09be360c008869705a241bc0d08dc11b7a27fc60d839d098236c474790b9043215840b587cf05510b1e62782c68c8701846e046359fe23742301c39d0432208c41087b50ff23ed411783c585e60f1229ec0f3190513c614f8c2a890717bc5f4440d8a3e0d2a079c483081a131c23d860301e614f427893208a7b11ec58d8b19196214f407b40f381e6103424182f1007e131c23d80910c6a127603f832f1e161dec3b987770d8209c413c875b101a0c6c24e46358c063362315c6650e063e7c43b461da1d23852301c483081a180c690847b17962f1c27880f68c1f01d403290888c0703cc241840d00ca0ba430482b70c06140c200c6c923c10b7e01f84c708f621dc91d8ae513fa284c410882504e209e4360831b0802) (ReplayFast.packedGroup 6 0x131c334846916d20fac90c4469804e012423446fd8c1e131c03286fd1a7243346fe8669182e1a5c9a782d108ea4ddc3e984e48dfb131c26f847713fe1bf23c9c02709be34ac866804913fe375c6f08669097e12247c3920108d33e3c03586010a7628e45128469145d183e03284df1886351c4ff8e2309124d3a281c31b09290fee0c59010879713642b9818b00ea00bc05b917d0f82023c8cf81cf0942098476342df85d2100216ec2dd00ea03cc03282df07f6140c3078b09192e12fc01984852112436c9008463194a31c428885c90fe21e043c787a10f6a448463c903d192a05ec1e5460f8086019423d860f1ede06ac2748aab0b42389471c807521121b2e26c91cb1e8906ae23d80431ede131c41088250efe203418d876b1cc601040d592c12336471c360825704f21fbc42e883d0ce5183e23d8e23097e183c71b8d290232436c6bd460f9886183a326c1191a51140e28191b11921140e23d85030fbe1dac412918709d2382a281d2811c110fee021807500ca32346f08be708f63dbc1cfd0891bd90b7e16e80f3073e193416f8b0918c6140c64b42df80ea019416f8b691a7212143d98d1302322eec1f5c5a52112351216fc79308f6131c03282df250e13a427185a10c120adc71284bf20220fac86d86cb187645740cc42df89be00fc23d82f100ca208c4108825101a1dac960805f0bea09b430482e9056e196c18884151fd20b7c3098b0d0b920fea3c9c0651886351c1f58e228c9b01d407980650f262c246488c63192e329c334864d180a4224652464d90461e8401984bf00ea03cc03284dd10923294584848521b6118c638864d224231e2424cb0922791e4e03a847b0f261f7c3b58825230e4a1c5fe8dfd1077422470347df807e11ec85e837f1ace44dc6fe47939c4638241bf876b104a310c23d8075250e422471b439f991a37845f38d2b1bde140c1cf47858c5637c21cfc4bf1bae19a486e90db1ac50b7607987df05e211dc1cf80431ede0b743c282ab0f26174c955883320663292419d14903d64c123c9c47700863dbc3c282ab0b522a8c2638ca70f261d9c40190bd2586115422b811703d6175489890e30f06206e40891a885bb11dc1788c8d1bde0b742748df085bb2f945f082dc873f11dc26380f300ca206c1cf8d470dfb174c97385cf8cca35221cfc4770c120ba47fc82b700760e7c55182ab0b5238ec26f87a916190e7e23b84c7104620844128805101a1dac22a8457255611b423785d50b9e329c61e8c411c2e17d485e865b112638ec3898415073e1bf450a481b991a2f845f28def0fcf13ec3f2c6651be11f7e23b87df0fa2010c7b787850fca38dc703918719491f9615587d108ee1a8c8198ca71c121f8690a845706fe16e43b347df89be018423b8c8d1bae34ac6f7825d8cd209723c2c8230f0a20149558ca68fa3137c0308d470d1e34c23e7c4d90922189c15091ad2262398c0d082d1229a197418587210bf6100c88987c48f8f0f6c18547c5801a4542201cf1d04ca067a18bc4911dea112204dc09b01e60c5c8d690cd196e3fc40218cf708ee1f1218bc09b01e6019418b8ce31686316c23d803f0f8a33dc24284bd21b644245e78719033e330c28f840319e51f1631387c5196e1afc410854105551f1699c85f505b215062d48d06862f0bc407980650576130482885c90f320c5c032879909820aec8c0862700ea41843548c971a7211ec2a08aaa8f6f136437383e8862f11dc31884c7062e010c7b78f1715460aac2d48793259d0c5e23b8c631a564c6c3c283168f330aec30447938efe20347318041236a477412b866c8f0b00fc23b84c7104620844128805101a1dac90a845723364b0c85e85d5170104162fc81048d7f010c7b787a50c6b136468140c9884e274a04dc0c901e618d47f8809b19ed198e3358cf88c8719ac53a43e989b2472474383328137019424886270c86009c2608ff11bfa34e4354809b1ada0fa4708817b0cc50fa626082c32632460471283e90cd610b4554409b9a7237f42608fc90136198c70846a98b52389204dcde11f9234e42608627242612d434c88151c420e6410c81ad0135198e6368e210dee365458781a30f0918d631a845199ee316c675848508f6114231ad061192e37f46f0847b06fe1dac4128e611c490e1e3358e24819303cc064838689e70e749118a0a8193032427942ad809212446768875051e0ab2279c49108ee33ac228c44d14490ab6032931d0c69032603284510c4e12443218477019234c40218f6f1c0e13643d28e0b10420ab2064c6270922190c26384f30cc62a8c3358d49008603243c0887a8193010c23b87b50f96201422b84550baa173c10c888b05ae001c3c19027063a13f44088625236a477431486c10191198e260862708ee131c41188210ff220143bf84570b92487482886f905861afc68986631a6913ce31384910c8611dc06081390d521e4c15585a109e640cc96344f38272009c260849108ae11542e4851120a2157c5c884f28f2711dc0218f6f098e208c41088050efe203422b8455008247742ea90e28d533f2423b8d35084e1aa4411876395461d2e3358d488d533f2469a86270ff2201422b84550b92144490e83bf0df23d7468b464389ba47249a7445189220194313847717ce375c9a78d2b00863dbc6f684d90f4a37c4410866b1545)) (q (ReplayFast.packedGroup 6 0x2cf45a0860f09f506be3188c5b09be33ac334806121ba33dc9698cc28327137403b85e31686089c6828627032633dc82f90970a0e076a0c9cc5b0a82026a0c5c0f3109206bc94c803100ca062c23b847b182e325c14d81931bfa21f417383a483271aa4875418b806201940c5829b032621f442582e7093612848e483a5892240520c9c9d51bfa3154020c0431ede131c8c284e519264b9c16d88210b72172c3bf880d05b217dc0208bf123b9062e0218f6f006201941d282b3052a064c1e58b07192e2c0c6528c712066115c2e49091048a32a410a86650b5221a427f878918f232540d0818b1e390f2e1e586651c4a10ac6be43cb95ca43743608d6d170613ea0c9c0431ede0f2c5838c97160632948198193192a13fc3328ca88327064c22943cb8a5e19940218f6f098e0f2c6d381a3161e1e043c1877f100a1dac41084e31c4a452490a85d10b350f2e1598187016e21b424d849f0942059c3d291c91bfe1054401845307963882297c4c709ca2b9441188210d8240743bf8561161e44c40d0917d1b2a2e9c27d43a5874a27546fe8c910856359a1d2caed0c4227546488df90c56382a0d7d29900ca06bc171c47508ee11ec69c8c17269e325a0d7c849006203cc032884d053606bc15990cd10fa2da417382e30d563c0c7e592b4835f01940d78d39182e4e320d7c4c709be306c5b48b6716c634c43348aa3104620844148f070f96201440687b10c4240747548e6f0a5e158436f869d0b96345c41a8d1308aa144c41f88170ffe21542b687f322ea16940d78f4b08de0e948f54835806201d40c380b7080e4e0c3e083991f96467410a80248a5f19a45518821101a208c3e58f07098e188480e8ea91cde4c5c2b4856b0d3a172c41f8855106a45d4237846b008a14ba426c4af109a2d9c5b18d3918c6173c27d44af898e214460a8c11192e37f433484ae90a318c426f806116ce2d8c6318d310cd213ea424c0f310a2212243fc66b1c5121f614d82b3061921be23b847b1931214694c885090c315c4317833290a3218c1138d0d0086388c23b8f6f1c6e2aac3c482d9104620840d081a3100a1dfc6d28e630ae6095c8be8d7b08aa292422b484980ca2122426c2b30c11212642488631a8d212694c84df10c6310c273883d80c2388a229c29508a520ee14d8fa71d1120e63c68d04887f11ec263923b04a210fa3efc4891e851c6e26084bf1c451bf6216842305a22c440d081d3197e07d22cdc5a508ee10ac85f81eb022e44c48718b7488d311a444542dd85ba32622c7c66918a9102e205923a8857010c23b90bd02321da43b3901b23ea20142dc8454843f11dc2638c9315464bbc2dc882083e7095c38d8ecf0bed06ae0648e0b085637e2078c72b147d026e01f847b098e0aac16c8bbb1046208408c8805101a485422b821f08d90046079809b01e207cc2cd8065035629bc37e8b4319c6010c26387df199600443f282d10b1e340c3078f128b1f00b45f68485096a116c2c747e59896398a3efc62119c608645a1802d17da121480f81a32296330c8158d03254e1484168858e8357338c62d847b035613a237ecce319ee4a2423b86a32636340a369d0491e3e163e26c865d0cbe17ec2fe87212226156c2c7855e8ab304e405b81891e71132e26e804900ca15cc0e98f231e9215620f9c59b013603c426380f309be32dc37e8c5b13fe33dc5a1848900ca13748668ceb0cd2012407985c10a8246ec41388291e561ec40f986d31e7a04440978143221a3c8c0d0939f1a0d07ce2a08cc319964abc24490cd19d601245a180652376208c41487a10f62448468182411e7a0444097814303e6443426546d380921b4a37ecce3196e131c23d803f0dfa1f7c3e5821926ee467498682d10732332c1cd8d030b4a4a1c5dd87e50232128486d8cc28fcb00fc23d8821104a20343b592c1181617d47ef8cea8fbf11ec41184e989d2341a37ecce319ee4cf4307c6651a0d166e04d80f11a0915667eb82eb256a444c7d885330176043a265c1a1162111a616b92790f010fae15b818b25050e7e3358d4a85bb34ec8668e0081e30b7407983eb08d203c41cf8489008601949a3859b18aa0a84265901100e20a9c0b5818b0222183c2ac85a51fdd15662658d790ab23852307c6192279166e03284bf1f0e17249a385eb0bc212240218f130432188431b885f0efe3a5489882af03420e642cd82a109962b2430c8cdd054d166e03a8bfd10750e7e03287e517ce010c03a8f13073d03c6234860f0dfa03c43328e25008611dc3518f6f1c7103c6021802700ca137c789933d182e38846fe82a109b227ac15b80f10ae61f4c23a806d00e20134889872103aa14fe29f859a8fa7124451240f19c22365490980f08dfb37846eb82a117ca2f843f286fc81e32c3c0d180f08dfb11dc021918509fe0b447d68ddc8c1f4d1c4fb8de088d301946f78469097e12247c3860f1c12132c80882a71af6062c2ac8e168c1f17246218043098e086443d82d70f021ed43e582a907321ecc6bd88691356001c6d28e17014e3f440c5816688d3010c2638e2308ee3dbc2348823104220143bf880d08aa115c7318041236a477441c871a88d311dc2638d0d09c50fae16e80f300ca183c3c986fd09120fac2348d3109963a7c68982b70ab234d2234d0cd17fa4d3a1f5c4bf1f0e1724244920100ea) (q (ReplayFast.packedGroup 6 0x2ac01f81e70bb616f410b8e071a622a249858df905a205c210bc2ab154600fc2638e7d04ee19ac3b38f350b56203410d821710861fec23745bd807e159c2de8a891bf2180e0ba80ab04320e743aa87a31f3116f6055838088fb14bc23e8dd70817102c3358df088fb15e4055803f0bb60aac2cf847d2066381a2cfc03f0b37485422b912502a915e6055821f21d206c490a80cd252914be0398d631ace09dc91d82c78cd635f20aac781101e2dc2095c12b1f7631e403981550156019c65384c122360aec859800902d60b1c65280c318c641448199098858f0bc472b821f80860b1a0aacd7b235a31c2095c12b192201cc6b38e091bae2a2410f8df8825701cc26f812b00c22a240aa90a922d24c2c63c803b05a232346388c95015605c61ce821924510556095929709be0184544807318f232346388c95065605d43018da1055504ae039812b02e2055210fc32b092240ec89741718b5e05c46d3866b043e28c20b8c17101560876021888b0f021e0c40280071022115422b8219043a29248da417180e6358c5c18b870a5d04ae095807302ab318c0138d131a8e34ac2608a892172022c69a832b092244bc9cc8a02825705546d18155194a04ac2608e368257009c03380732172064470a812b008602ac6f6888b04324b52095cb8d073a0b5c2488a0d13f21044095415582e206c40aa878909820c762d18e3a82e3222c3bf882124aa2a8a0aad0e9008606c4838914b0ace1e243c087830f4220448da91dd0d8216f46d090b902d63c040aa831d01561b8c22a84570d42224a0a8c1a3073a05c40a8456d88fa222c90a84570f061a843b58811028e471a103c207055515064ea8dfc8857137c0308c9118c62754653439fa546451a103c47d0fc104c672c8e7c80e701ec2638041040e0e7c22e8af502621304215847508ee01cc7328f6900e2380469d803b04da0b5c43f924e885701ec020839f15ea081c38d807b00820e7c57a84c10942126c103818d005e137c4ff8d470262019c3d28821055616848e48dff0426103c248812a873f081c03d8041031a0e7c859845d10de01ec02082071d461c6c03d8041040e019c1cf8ea30942126c8e49085031a42cc178802f0856351c01f84c70f4a1d9c401882123b6471c90a8f7f08ae0aac1be86a1014e168488e8007253d10ae03d8041040e0e7c0c690b3194d0e7e03d8041031a10ac8d1839e8857081c23b847b085611d485d84648a5f222c23482190f021e0c31186250caa201440885d508aa224c8ee439f873e081c6538e0916460e92215d13719310e7e1cf820700f6010438d852f0a82436c2154541840e15043b388630e36436c6fe837f1bc115060178fc90c4e02443bf880d1cc646d416888150bea179c23381db0cb61b9481f452f840e1c6c86d8e22873f081c03d8041073e11dc23d845d141e32621cfc20700f601040c684df0a5e468c0308d3318ca0e7c1d2452f840e01ec02084df0a5e1174507883c8a5f131c29791371a5e13943358d3c8a5f081c412876b226e34bc62f8d3b06fe218c693450788a61c42103c07b0082081c7dd807b0082081c57a84a10936131c283852f08ee1e94410858f09c914be283807b0082081c098845d0a5b37f43348043012220548c287e508ea4b5c6f0450780f60104103845d031a14b431885070fa2322c3c94507982e34e4171d0a705463e0a103c07b008206341718bd9251a1174751849b0942081c24f84c708ca1e946ff88031042105427284e3080e19942d08507191a187464b45078086131c28392ab1be1141e6f08d95261a4a7a103c2f115e64724842820709f734ac69a87a91a7113a695586a321d2381a171d137005e01ec020818d0af20b8c23289d517ee2fec6fe8c9118aa13ea232c47708f6325a171c2e3095d114e26c8860887f3eec653442b8e362bd464b4423a15238821f1c5a1253d0f2e8bd8e24869b00fc23d84c709ca46149738c93069a20842dc8788874b2b9491d8277087d081e23b847b18bd06be7f882cb040d064e0cf8719088606ac538418b857e4bb2020c011031603cc0c98cb7035e316c14d83a51a0a010441083cb09d211dc1f143cb9686019467580e30cd22a8c67b4041996e0e94682829b0efe0f2c02083e399ee0d1e2f78489068d010623b8d070cca01021e5ccb7111633aa1d2c6271fe2150467b847705561afc41041af8022062c0c98cb701e611ec0d784e9196e11ec07980431ede340c26c84c7104220943bf880d0ed62c3c898919b216e332c0d0852919864c0c2b9859f14f210520d7c47b0086089c6828627035e1d9c40190b719860e9482b8cf6874b026c90a88330d42166a0d7c77f0f4a1fc431a41938022062c26380f309be064c866829b009233ac0d78d0500c233dc2448f3d02220e942a091ba874b43346758d0710521ec44138f2b25b60e949cf41af898e17a47f88cf708ee150427188290f62433467581af19e6109c02483b507960f8c38c8cad03f10f8e41487b1104e3cac8668ceb168601941f18f2305a2108c68343e3816e06847db81f502d64e0a1e5c8290f6220846758cf319963d341ce93751f6a0e960d082d11e4506be14d82bf01f61a94280833b07c60fbc1488d07255e10b432141938022062c26380f300ca316c23d8193035e0e9467b83cb0a82138a1e5c5ef052a119441043a598b6) (ReplayFast.packedGroup 6 0x4ac0579011032201cc113834b055e0d2c058812b015e40440c884bf00e6131c0558381076643341298d3500861f32129c22704a50ece113807309490e061138319816218c418c812a869702c409580af2022064425f807300ea354c6b5834b1ace433468980430c420e748a58d79069f114c1d9848914190d2e113863106330bc410240b1815e04ac0588c4f01b33fc46f740b1816204ac0579011032201cc11380d9055f18e46c840d9816204ac0579011032202ac06c91ad219a385c6a381d784320e7402182ae81b3089c095821d015d02c609580af00e63fc46bd40af825600cc05780b105e248d496580d903ae377464686210f09075e09580730652075c1a58d9083af00fc26380ab04324c3480f81d71e6a1d643b48319073a09e4138875b00ba3024196c11509290ca663c8c95015608641ce81d70076010c72b40d9825602c40199235015e01cc1948c70816302bc09580b11b1a31e45cc92991b1102c6057812b098e0cb405880d905b24a646eb42d9807e188426391870cd20b644118821104a2b9490b85670ad615a4783880d06361dac36085b71d52466c02e869d1ce503666488c8d0cd20b644ea84ff09ca159c6318c95104232940ba839d16424c2a058c32d01b24d7c05840d9865a4d7c05584c719223254334817506561394411878f24ce0362196c0731ace31c45cc8d6309fe0ca66b586210c5635f2057c12b006601cc057923522364b2c70b8da5194e35ec6f7803f01560e7410c82af8c061d6424b9236815f04ac05790611b4902be09580af01560abc6538e0907024a646f742afa0c204aa058c03f015608641c087591bf21d6c1ce8e330c0502be019807317062e1c6b38c711af610346b5839d2022218c0b58d63043209dc1bf834f0ed21d9c05780b10f6a1f2c7da822f055e0b541698329065a18943118e70825701ec020812b1b2a01cc6b684c7095e009c0ab8631078a433491a8d391c22010c80f839d1bc20acc4f18ad7079627ba1e2c12b00e635b46ca84af02ae131c6fe82d913aa159c2118d3882af009c0558e230e3646b42068863217237f47088de102d60cac1ce821908d234e48548e210ace055c3d387bb0eb61ff411783c5055111a60218469092e180a257c12b1b2a01cc6b68c970af212bc310859b1bc2071c708862b1c49166e01f8c171826131c80f90851a7112be0958c97098e37f48c392a9095d15e609580731ada3654711871b0af20aec4318a891bc23844195839d13c2278c77291808af304ac0398d6d1b2a02ac6fe838110c637821a5c32b069508ee74f84871ffe08ec3ea44ff83223b2a252c6391bf1113e013840d18a6363a206c19126310d2e242840d24010b66334900e84a73e1c244832b0bd60d2a10ece9f26be44d2102d35f255904ae03d812b008106ce01384c125760664044412b825606cc018821d246a08141298d171b22433463c86210c56369a129cc2f056600c403984c704a602ac16c92e7094a172441d84e885b3212c250849b185e19946a491c909cd094e5c491551a2508160d9821d1096128424f849b207200c491a8c2f056604ac039820517562e9c6c88a9309fd0816021816b098e113c055821f040a2a8c8c292e71926208441282530b7220343c482d915664772102c665052a4c9418683131c7231241ff820503fa195a227cd6b073a278c1d78dfe843b06cc095821d0687322c428421d844e18c44ea8bfb17ee08741a68c8b085508764ea8c54836704ac0d98ba91b122eb434792ab1b1a421468b90e90d46368a0d9c12b068601cc10e831d089e0bc457984fb04364cf433281b2843734ac5f39084836700fc26380ab03ce174c955880310161fac72a880d0ee2209415585a12036466c960805f06361d44088811d022a1b0c128821b0bee216c42e88450fde16ac0d990f902d605d491f821289f713a401390cd246a13ea274cb09210a318a1a1c12b00e6087418e80ab05e213a41a1933d0eba2f941a643438cca0d0c6f844e9825601cc10e831d01560d0c23ecfbb19190d0e02184c70f990c761788af31ac62e2495590851a2643a43518d78843b18c426f8061043a1f44695421d93aa06e62748dd682e3214c753867281fb44c473191b523ba101412b80fd037220dc3d5412b80e6019c09581710566218c4258da5188635ec24d849f043a329c18e84e71a8d0c7601f80ab05e215e452d8e37242a115c2d7851524221d9c41091db00be0aac08e916f02a9087603988631af602ac425849f093640e40b580310566137c60d82931a8e087c71b8f8508ae17247d38ec0842f089c2b64171825601cc26f8171042e36940308e09015608746a3421790c604aa0b8c8631af504ae03981710256354c6d28d8905762a241a18d90825705c4095803f00ce01cc10b8d7b1bde02ac2ed82ab0816351c061831d1c6d102e01f80731af637bc2ed82ab0816296c2cd440b807e01cc6bd85db05560adc70b82190656414c00381551d15085e0b8812b00ce085c20587991a55102e20582bb151201cc3cc8d3506874c94195834313c1085e15d84c1042d102e88d800915120aec26080731ad6085c6899327088e3cb210bca5b223105c609581711b1a362413b9255247505c6095803f0a5e079c26f80ab02e201847048d471bde15e42ed821682e304ac23e852f02e2375c205812a82e3)))) (q (q (ReplayFast.packedGroup 6 0x305c609894c815b37f46f08ff3192d01960f5815700ca019c0f880ac84571d040fc40ad890a2ff469880ad1c1107c60ab81eb00ca019c242807304563fc4016807f0ef23b843d78823048203cc6a38c430b8235ec0bc82f31c6e132c0cb81f085e72c8c60242419fe23fb46a3422b82ae07ac0328067090a08ac7f98ca7161202b4631422b890a37bc5f38d2b015b189c88484bd0bce076c03b84dd05e901962638065015a090417980f31a62381c76e802d09960dcc11542f39fda34c2120c0ad17f2131c6988fed0b8203cc2d28d6702f208ae62a91a0815b131c648847b09590196318848500e6131c056802d00fe3c443bc85a10f5e08ac07980650b52352426e80490b824b1c26592af032e07c41b6836b0d061a147a280bf044a12ca0f8c04900ca09040378111028604bc8868f23034207c41648a5105e6295a115c303098e3c4403f877b10ce3cac1a58485027e3fb43bb87910ee61d6c01686691a8a352410c8ea926e246747a587430b920e6469a8301244e4a9c774826d0a22344c68b806f041e02ac01d822a86973fb43e14303898e0c0c079873b1e210c0e7f68d2a815b4d6426383031e2202b41a1cb1f01e502b603f877b0ee6131c788935906864c4c3ad88670cd22c1c652862104323aa49b89377233a1e2c34e86e10b9217341688399254e37641cd8c710076083c056916c86874d646314303a6b232320f5c01102ae01cc0f58cb319be2cc46738b33129a315c13b8663247507ae03981eb19d50bd63738463060641220f5c1eb05e90c0e007810485eb019c2428073055e189c88484bd0bce076c28f851908c6003c0828cb71686417437f42af80e634120f5c01100e607ac5cc82af1fda32da0f5c07319c5055e18181570086024426381eb00fe1dcc3bf8815012d07ae446807f0ee6131c7f88e0917f20bd47038e0b0cca2b4c2d085a903d604fc07942f59c1619942d18ad283d71dfc89881a125f21364021809705a200b45f682f506861c8438e851903d641247f1865706950dfe32f865d0e3a17e4369434d8732029c57f434b8bf2171c7d8801723f50d0e244802d244e11842af85fd229d0c0e0398ceb02ae01cc67b8ce31fe24d1c68241c589b212240168043027e16bc7ed831d093e1c748fc8595034207140e583030a5243bc89886db0f06157c408845b065b1d9423943299f621f1218cc5970aba1b5c1e042f580861dfc40680970c1644c20f5c49f0ade3f8c7c3415782ae3244446832882af010c263847b0652055c0b5807d20f6410443c8eeb0ee61ddc77086c10efe203418d876b1046025c8cd805d09c60bd42c181eb1d620c6488a8aae82af0ca423d84c702ad0ca60398450863b412433742af80e6316a0abc07f07fa3c5477083e301e504ae64880b1898e2cba057cf750f0d01ce03d807302ae02bc09580b0843b20f46a340b1843a055c05880af00e601ec0208b5d055e0d2c70442af8306161485a8d46843b055c05880af00e6089c03d80410306161408e90b51a8e382465392990ada388a0abc07300f6010464584751eae1192058c07300f602bc058812b808204760c19038816301ec02080b100e60d0c0398c8b016201cc3188227085627545fb8bfb025502c603d8041015e161403980b1253234e2058c54100e63d5c23a811c80e701cc03d80b108ea11ec23b8041043a37846b68c97004e3b7c7dd912f1a7237f413682af1c46055c18e42af843a02c423b847500f6010423d8c97027e009c76f8d391f7614b210ec07b0162010423d82af069a3eec058807b008211ec157821d06990abe03d8041055e3eec03d80b100820abc019923503720bc423d8073191a0ca463842af80f60abc020431d96ba113c742888a823b4a64058c31d016202bc039807b008216140c18d1316c62d9c5b2837f05e206e48598d391a8e4aac4048803101613ec3ad880d0ee200fc96092c300be094408e832c86ff02bc03d80410b0a0c74058837f18c627cc5ae87d11a710dfe05880af00f601042c28d31063a2e641bf8d470ed6209483087631a710c7605880af00f634ac2c28040840f1c4c4de41b983064042058c07b008206e40578183016242cc21f80af030602c485981b92022388c0398d7b1bde010c263840b0bb6138c2d0929f100a48541038456837302bc0c180b1202201cc0dc831d07024aac35190e9194a0fac30e4381815e060c808834f9f76325a18ec043098e0c741a785db2556138c40283e2869f305460880f70cca389218ec31d1ad906e605781830162404423e8be51bc22f843f340b1869e06e40588bfb17ee375c62a80f6837302bc1a781b913e632420dcc0b1037237f21a7c9d501610c663bf880d01f902c6058831920c2382218cc0b1063241846038dee81630c640588e090632010c0578073098e130437b8e071bfa375c6b385db21d2138c90a8457040e167a058c0b125023782058c52f0ada010c058434da0c2329a18cc3190982382418c84c10697131c5918674863302bc4e88c91098e19d405789d104a719ac65442078b72031c3b391f0825731541a640b18bb6081a057c07b008204ac74f80b1063202bc6c482b31b1902be09580af047601cc09580af0162094c0558319202206440b584bf00ea37746eb90cd1a56087c1ce834f1bd90c6609580af04760c62157c6310409094e6278d628163) (ReplayFast.packedGroup 6 0x3d407c805d01ed053626c907281eb017c023805d0022030e03982f115e6030c65b405f81f2017400881e700e605341288d03007e11ec26390e908ae03d43bf880d063605c47319131241a0aac0db81b50d82095c412876b00be211c13c835081eb11ec8748457242a1a8401f87671042001e961805f055609e41148155000e03d406384fd03ed09460a6805d00e6340c07c804700ba01cc07b8cf70c4e076c5a7847b098e442417a851f0b463afc2718527104103de03980f705ea199468240f7807e11ec0398ae510ee1b04410831b01ee341210dc4850abd05c63bf880d0bae44c20a6c05d0022011c0398171029905ce5a5908482e30bc45798b432109048e1788af3024505360398cb682472d1c84240f9808e0174008807301b33eec62d405d808e0bc402e92f101b203e408fc07f01fb11dc26387730eee20343b587eb241a39ec961845508ae09441be85b70d421e6a07cc0d9008e017423b908b01a5036602e80d92272036403f804700ba11dc3488ee110462c7c15540d980ba03cc06c807f060a11dc263803f08da1dcc3bb876b0fd639ec961845508ae09e411480f909f2175433b81f681b3011c02e847701a61a4403f82f107e63b8441182ab0186368202ec04705e2048c06c80fd00fe00fc23d84c70ee61ddc770880d0ed6208c906919b00ba017c272928709c603e412885a90cd903f609180d9008e00fc23d80fd05e2131c03f87730eee0534406876b0af648348cd805d00be03e408f825104fa05c43df414d88f6131c7708823015a4a1c6fa40d9808e03f40918de101b2121464682a102e6358c09c87c51e7205ac04084c7029905ce2638f27029b3b8441180ad1be1048e07e812301e6011c23e804705e211ec021807f065e1dcc77086c106363ac2091c04701fa03cc1788af3043503f613880fd0606011c138812300fe1dcc3bf87f1218a05347f884bd18f21bdc652414d80fe3b8441184c7029a0dcc653414d80fe1dcc3bf91310342398c16882f102960534418834e829b01fc3b9877f0fe23b8441184c71c6e02b471c412384e20c0c02380f31f7601fc3b9877f2262398c3bb87910ef61eec178814b161205348849057179e14446388c9504320b6c1958173024608ba0a6cfbb00fe1dcc3bf913103421dec3ad8043098e329c10c8621233a1d443c58399029a029c2b0816918f10c5e95b865c860709c418180fd88f62bc407e4303808e09c464b83031c4601fc7dd80f3218a365424882a1182e0bc4579804300e6131c3b9877f101a1fc473191311c420b440d085730c4e136432e865f0bea17ec3908473222614a43e283171e3a05a459687ce86073eec07984c700fe0b767708823015a3892138c04704e20b74181847b098e0dfc01f847b05e2052c26383811886421407990ff1af600dc5f6834b1fbd0e0601f847b05e2131c24e437f80fe00fc1bf4303807e11ec26383031a8e01fc1bfcf0b0ee609b4406929114010c0e23d84c70b9e4c8216ec271008e0c0c16e84850bce12f4231800f22124334178814b1612412c26e82e90dfe041472942dd808e0dfc16e428d89b60a3414f854c86ff011c86684c7194e01fc770882306e702b4654430384e20c0c7f88c628607011c138830305b90d3e26c802d17da12141bf4303898e351c03f8ee1104602b46a442dd81e63eec178814b09d109c602384c704e20b74181847b007e34e499c834b8bea4834407881310223b843b8882500fa01740f684e28607436469c42dd898e0b7423d82f38d523c5216ec2f1098e0b7403f8ee110460bca138c04701e609c4079834f08f6131c03f8773101a48342fa93391a7109c67dd8c97007e11ec263807f0ef61dcc3bb875b101a1dac785920d2336017413c82710d8203e471182f10a050bde26e8d3885e702b464d90cd1a7905ce195817f01b503f602184c700fe3c543b9877f101a0c6c89891b523ba1b042c1931101fa05cc88a41f185e22bcc150802d0c323f3a032c2e908024212023c04703e2011c6eb8065008e0bcc23b807f0eee1fac22b85d50ed61dcc40691cf098e3c547e98e0b0b46324401f8f3723364b0c13c911d01f21552179c06514a6011c03282f31c1603cc23b84c70b523c52179c04717f22ff44a68d30808f0bcc023866b05eb01cc68342f380ca011c0398aa3104a1dac29e806508ee1f4a023c2f3008e01942638477264219ac647814780fe1ddc3b58773101a11dc8e78e930d42131c36781471cf50bce0328047098e11dc990866b1fe632a2023c065008e131c23b86cf00ce3c548e7807f2642294c74985110ee619ac2e4880d055a11dc8e78511098e3c542d0813f01c225346964047898e11dc3678a5300fe3c548e78511264219ac74985c90ee620343bd87bb00ce011c156c0f30b42131c24882f71a924b1c15686150c3617d42fd86db08d6442c3688529219d0ab6024849105ee0a8c147910b0da23f5c88691130a66155a023c477239e131c78a81e70b9214442d08477098e04fc24885570a5211b42358003008e01142fa88470c2a216c136879d045e462c4ce41f180e633aa06cc0d9191907ae0398cf682af382c056c66514d101960328dfd02ae07ac03280ad00e6137c69c81f1084603cc60b8e2100fe0ab43bd87791e561ebc71288bb0df907c60f880f300fe3b844118387180909060e68b1483e3)) (q (ReplayFast.packedGroup 6 0x17bc7d38f3d022247bc193802b048a085400e90910446489c35b8511235603d417884ab0082004426390d1010227341cc87730eee3b843bf8791104644c406d80ad034233746aa413d80be004402092f1098e070207ac00700be0ac486682930082004426380e3091217bc9138fa723de144479e8327022202043bb8ee10f22208c06d80ad1a29038e02f801100824bc48668d0f1e4e3b8441180110082017c97890cd098e02b469e40c98676063c8e2405f800e2a7c02f40b182fa05ac09c80b11c2204e4403924a8163121c2908f39027a3c7c11e87c480bf001c00880f501c6017c5fc8489053617bc8d580c9041e05fc0bc80b08193017c6b340b19bf203cc14d813f01921f1495f405f81c605ac07a8011000e12242f78f87093e02c4107817f02f201fc079877300be1dfc14d813f206e1f1457b8fa702c6059c0d083d5226234d2058c0b1000e03d43ef8d1281c7131c07a8489000e17bc913829b036e010c008807d0ee620340c98ee110463bac0d0815701c601040da8e0b0b420d120dbc0f5000e038c0ab805f1a61055e07980e3098e004402081570101038e07a8041000e004426381b708ea0a6c2f791ab01c506d614d813f206e157457b8fa706622c2c1ef8ed681c70a6c3ee80e2832714a429c832c81eb064c6fe80f5016301040588010832703d4091ca53002103d60c98dfd032603d40038073257206d423a8122836b010458b801083270104090c6310022131c26f8477032503d600881b5024237f407a81b482af3b844118156836b001c0da847508ee048c0da84770082004426380f303830b7404041b58082131c00881b7036a37f20dbc6691f8106d631884c709be064e03086cf1a61062e7dd80f282e705e46bd4155a306197a020c15500220104866806702e6271c7114173800e0ad41498cf5000e0ad4149802b0bd20b047779173050e3e9c76d86a6808301040aac007053612242f791ab00ce038a09ec521027203aa07dc17f20cd032614d802b092204fc81b91bf009a10dc19a85808083010471180411bfa010403380c9027a11d40218091000e131c07d88151c2221ec3c38e251e5619ac9b4413d808200448ac8387239903d683380108193001c008807301ea11d406480f302471e5469c40c988ea0a6c8c880fb1c2205f471285a903ce032422181231a7a19ac50e4123853600ac024806f0aa629cc33d819e81f70a6c8c885e30bd246ac01582bf01f61a947d390910a020cf4384806f0d2615142a7850e81eb001c2f4829b22e603d4079813d1a7103d6003829b0022131c07a8e11070e048a07ac1e7000e17a4008818b24fe080c71240418022294c26f821d0022294c00385e90536019c8b9804101ea11dc00884c71dba3c5207ac0f3027a34c2020c007053617a48b9806702aa05cc079813d01ea19ac23b8011000e01cc26383b91e2a473c3b985a10a2220340204173800e17a423b8011098e079c07a866b1e2a01fc8e787730a222034156415582aa001c14d85e922e605cc079813d0e9603d20b9c47700e6079c248819282ab001c14d85e900220afc07d86a5031614041f78edb052205541078bde82ab0b1c07a412382fa3f0207ac9c3002103662f48006808312441cb81390076145a008c01103ce0102023cef506dd004606c815500e6004430788768023011c00880d908f605540798073098e208c410901d1a06158426c8b12808f004407a80f300e632dc8ab8122802301cc0088173196d004606c847b02aa131c0088047203905ce06c847b02aa03d407980731e5206f417a86650992208431093171995011e0238aab10421dfc40691310b0e4772023c57f0afa011a06cc07301e6036407a4171890a07c20aac0731a0a06d400380f5056a189c0b9817105e211dc0aa8af300e617a482d864923922e5c6ff86e50ece200c8e3921504da144484882431a06431c3588856836b001c07a82b50c4e05cc0b8847702aa01cc87484570b92416c5cb88210556168c683417380e6341407a80f3000e01cc62d82b50c4e070414986790d024724619871125d505c615780f5000e01cc83c8cf682ab01cc00380f301ea055415a92f7196d055607a82f115e603cc0398173197105360c7870481f31c746ff40f580e603d407c847b029a33ac67b825d08f6085c003414d80e603d407c847b000e1e340a689d51a09053623d8007044e01cc5938b2b19de315422540f981ea01cc07c8ceb19ee1a6c68340f9800e178c07a80f300e6131c01c878d0bde121423184a3094234145a18b3f19d6316c0e28d03240a341a07ac073196e03e4318807309be018467b80f901ea11ec00385e301e601cc26380390bde12147e38463093e2d0c59e8b3f19d641248c3866905b21b7407b882710422b9491d8ccb1a06206440685f504da06f48cd86170a56341c36685490b462b2c54686290b161c043a640f981ea001c039883919d633dc22683a481eb03cc003807301e903de2d7871d209d03d65a18b3f196e04f462d40c3830a0ea40b2405f89121e5202ec00d23bd011e5ba91308023131c3c0880f1046405a005c1bd2349001e02e807319c603e402e8011008e017c00580c3007e11ec0f385af2066053490a84570ece208435080068017017c02e804701ea07ac1788af30bce12f42428463001e002c884851f0c4e04143db81da81eb) (q (ReplayFast.packedGroup 6 0x40a981a11ea900460248ced263a3ec2005c007003a380c6b8800b1c363fc464e80111a7e03146f2807301f6384a062c4cf008b00fc13b887b1cb203143c14011800e002c70d862703b612f437f878d1bca01dc26e86e71fe2327401f8b4f1ae2308c60f801d00f6086416283f107ba1c2c022857500220f843494045800e366c10790648017001c701801d001600864468d3e801700740038d711c0618c40058c9d007e11e483b807f1e6e3a4c8e790750ee61ddc13985130a2a0454063880d17ea1d5487a85bb0d75002e00e80071ae230746108c23183e380c024800b1b36083c055807d0ef61dcc3bb8f2b0eb639543c887eb129a371c8908e2b1c5e10b49b180211bca047c16882fb04de45b402280f6823f01249b1849109ba189c32e914d014a17ec2c8910b0b26444c43840f7843202ac81382a905f6188c31283a104ea1d4c067906d08b1033e2898515107d0086024829b00560ed495a400b803a001c701807b183e308c6b8800b1b8e047c6f28f270ef21ebc3bd875b0f7612443bb81790092137403b8c1d1842189c318821901be0b4432e914d014a00842fd841b0342074c7db85c9222638ac09083711de226ac11980a926c21bfc31f80ff0a2a033c3228a4b103a1c1a06fcc1f1846047c6f282190016012426e862705520e6407b81211d36124417682eb2226090406f41219c56371c6118c1f1c06127c2bb85751dce140432382c507ce0fc471785b50b4e10b453940f7809215cc0e9839b02d24d4c7eb82eb01ed047e31385e9053600ac1da804909224e0401040dfa6a60ca40b4402189ba4724791865d039a07442fd918900410076003801d1c0635c467d88631bca037c64e811f180e386a08fc00710c6379406f811f1939037e00388631bca130403a8c1f0c4e009c06f8d9b015604842ef85e5024638ac10f816b02ea4c64709412388a60fa2090c4c1000e048432540df804e001c2608b5d0dee037c6e38e2b1c2605ec84a8c6c82430b0c2348e12818b031402d411f88f24a0207ec5fb2311007631380071c0635c467d8d3f10c637948308e1b003a327423c8e7d04ee1da43da88052132130432582c304323144709401d8c9e06cc013840d0982007437f40f79f62003495a40f5a22a360a079c043000e43245878d9c81c7064485940af815e21ea06dc42d05fe44140fa40d98d12052205fc0b7031203ba058c079016e009204dcbb30cb9017e70981ab1f4636da020c03501da4b941cf401d89ba01dc02486971ea2009c85c82eb02be066485481c30b8a009428680be80231bdc1d681d11fae00540b04007802201fc00380410bde007401f847b098e017a039c627057e17c202fc7730eee20343b58bbd24190076020809b08ea001c01c801d0bde118c24d80111f8e017c0218073098e02c414a807f0c3632a431087730a72152433291111b422b4a058c01d0022017c095807280bf01cc020801d0022131c02f82f1029601fc770882309d202c202fc05f0ee6131c0038011003a01cc3ba8823013611d402086210f1615842f785e30b3a2c146488b0918c646ec8248da101ee02c61b980f28137026c05891cd0cca007465440b190461dd4008409b81360074653804120f2001a04dc05f1dc2208c8e6858f00e7001c00e80410f1a329a02fc07f00210106003807305e2010402f8123182a3044008822703fd01ce020805f024600446fe838726a1017e0208091003a004464b89c7002200744468c908083010402f8d3900e6305c1788af3210901ce02f801100e611ec26382f301e501ce039805f80820bc45798011000e11dc141805f01b2026c4e38c43210a05ac23b828301e62b8c0b983c305624bea04dc04108ee004402f80d3000e02c4178847700220a0c06c816b000e43fc1e1880508aa115c28885c901360aac94385a9076209246be409b800e089c412876b013607b496140d98022001c11380fd00f9017e0208011003a318c8ac805e81630b84079405f800e007423b80110506329c15582e10685010600e8011098e010402f80b102d634e4708846502fe05f40bb8f151ada03cc6ca85a1016e06f4840813525a20bdc7468160816302c4008887900be0e1c6fe40b180be01ce00e8c9680bf0044263847700e6017c367824d1a61017e0398011000e089c058811e80830074008804100be37f49ac8c9680bf0484020c04100bd019e1308ed880bf007400884c71bfa11941c393208083017c0b5801d000e137c23b8067043a0afc319880b0fd61dc4412889900822a8a059c135100d019e02f816b00ce004400384df043a0afc03980d90c9214040588d671a622ff40bc820f01e60a44919932b074e092a058c011000e089c0a34073803a004402089c280bf017c00e80111bfa325c1c3887880bf001c008801d052e01f41138041028e03f2020c25319210076003801d25a6017c0c5801d0022010402f92f1000e01cc0f380b1027902b626c8374803b001c02f8293068e017c0c5805f00220104978801d098e0b74793401d803a0044020805f25e2131c6b48f4f1dc2208c0568d6e803b001c02f82930562036c02f818b0022010402f92f1003a05e45bd80e3000e0bc42558293005618840d480b30021038e003805f05620a4c06d805f01c6062a00ec05f003a062a06dc4890bde496200ec00700be0a4c09e84890562) (ReplayFast.packedGroup 6 0x1f5a034c0350676063c09291c280330b9c219830e801f1ad430d4001803200041788af3001e1e640904019801e00045c5800700323f2407180bb1c35006600780011716001c0348e1b001e006484680bb801e130400082bb230201d482886ad05e22bcc31385df0f6e001c05d84791b8e38ac3268d708177000400791ad004900660038e13001e130400082bb230201d482886ad05e22bcc31385df0f6e17248d680f30f021e84402845708f2043400c8b1d18ed01a60038e13001e130400082bb230201d482886ad05e22bcc31385df0f6e46b48598ea3030600947158d710bb2366a012c0071939003e0038cfb0002003c0128c6b16f90096012800f00020ad483c80070bd2482c16082951f4e30b41ec812b206e33b48874025801e009405d84d9000e384c000800f056a41e431385e924160a5499b8e1b0122034c03e84750ee6186c3bf806902a902ee0078105004b02440009079000e3eec01240a3866e028a007c00719f6037c0008627001e0ae45a782f115e6001c05d80f509b2472407b812b05d24ce41cd914d0bf60e9c399828d061502ee0008627001e0ae406f80c500fe1dcc3bf82f115e6041426c85732262398c0d082d114f20c3c18684f10cba100c21780bb04bd047e0038e1a820b001c6e386611c55037e0008627001e0ae45a782f115e6001c06f80f509b2472407b812b05d24ce48a685fb0e420a34903854c81eb000415c8b4f01ea0c1408f40f58002001c07b40df818a037a079d13100e6001c0798dc881bf001c6e390c51b3503160008627001e0ae45a782f115e6001c6428123004b009470d400f801e00760038cfa801f007400082f115e6037c062862703b6179c25e90db221212140cf8463001a003c86081050aee472c82440c5800e037c062801d000204f407a80f7025503d617481d301e904f60038e1301be4cdc062800101061dcc40680f7023d04ae69b89c518c1047e00080071c3638ac64e8d3f099a00fc23c907f267103de8668d3e81bf0314003800105e22bcc31381231a7d03160038e13003a031499b804301061dcc3bf91311cc6068416880df01eb13642b9914d082a4a1206fcdc7219238aa062c0071c26031406f817f20ae35c206fc0810c4e00040ed82f115e61dcc3bf91311cc6068416884010bce12f4884848508c6003400781050d5e41243758cdc818b00040038e1b1f760244012d36701a500862d3933e803b001c6cd800719f6000406284d9000e384c07a8faf0336009408f80071c26189c00e84bd0bce076c01b8467113a1494283401d8002189c26c91c905e22bcc0038083139a1dcc6df801d0f4a0e8c5cb847505a2008464040c581ea066c0038cfb000e384c7d7800101be031417484dd01ed03ee266899481eb000400382f115e6189c09180f519f6189c00082f115e6048c0038e1302ee03ea07ac00719f6001c70980f50241048e26e91c9210904860038d3e81eb05dc06fc007018e38aa012c00719f6000475e802501be13640ce80071c26020c3b9877f01ea047e69f82e901ef45341d780f681eb001c0218b0f1b5e03d46ac40df800e384c000915701be03ee04187731a7e20343bf80010c4e13648e482f115e6133c02187a52262398c23a81a105a219748a685f50bf617e439084730a5216bc8bc8318804b3af40ce8001004a0ba426e914d075e001c70980f7873a26c200ec0010c4e13648e482f115e6001c3bf801d0f4a2c3c64084791b7d037e6708cc1196a02ac0eb40c59a3e35048e98b1c804b001c7098025000e384c02180c50086001c7098177018e379c88a8d72818f38f477b4025996a35046888567004903166708cfd1982159c30140a58dae156a039c1ad03f5011e2538baf0cbd00961ce8a948043012c224401d8efe44c40d08e6305a2010c267880d0c4e136432e914d0f4a17d42fd872108ea11cc43a8529008d004605b81812145002e0e588728003002c0038e03000233ec4318de5002234fc00e8c9d0086001c6038e591cfa386a00ec00709822bd46e380111a7e010c26788631bca3f24709887b05ae08643c087a10f9605441548d9b07321bdc34c4011800e3f2470984dd141e371c2138011193a00748308e1a803b001c4318de504ee00fc21384c10c4e11e473e87690ede1d9c3da87f91e5620348b082fb0b920b4490e865d0df217d47ae846f1b36133437b8e2a80233f2450784dd1c2613046118c1f0c9e1a5c89689f51b36111c17584f31d5d00060038e030042001c701800b00ee13740008c9d007e001c6118c1f0182189c31880111bca178c00e8e1b08f201fc79b8e93239e1dcc3bb82730d4220343b58bf523e2483423884cd1701007625e81db20be1b9c28e4011807e001c83b8e1b097a00dc2f3846308ea41f2000c0070016000433d8de48003001c113800b183e308c1718dc70052012426e80770c4e000499b816f1c26366c5ab80b7004a170c668882d00210006003807f0ef61d6c113800b0052012426e807700f6189c00080b7004a170c32e82d101bd0006003804909ba366c00082d11d35000603f87731caa1dec3ad82270052012426e80770c4e409c24b80010cba02942e181a11f560092000c00700fe1dec3ad9027092e1dcc10c8e55044e00a402484dd00ee308c60f82ed05d600043a880a7004a170c1128cd10d0e004600883ac8003))))) (q (q (q (ReplayFast.packedGroup 6 0x10e400c8313011a126c24f84a12466472471f417182e204b2179c2f3023d11a631082d708d1125e9a68248892b19f491744898c423cc21a2c3451fce2a920bac56709a205d424c447da69a37f223dd21109622e5a215c4a12512115c2678803100a2034215909d132911de250825c88e319f4812446f911a36e222dc2f108b511ae9a68c5a88d313442b3920f2295119e1cf9347061d11960b7833488b70b2c4f24347a18a0d1a229c42d0cce28721a0c7030ed90bbe15882ee85e71ea41874137826e0d0207cc62f01f104de14984d5091e2ba496b8bb7009a012c09b82f28683123c1508e770daa0d0216dc33905b51146862833484cb058c0b482650f8d0cf60d1833c889f0fcc57e444d82fa2192225c7f1070d11260bc835e838f071c1f742b582220ad212ec40104b90a5e0c482968203061c0804241896209020ebc56f03ad07c61ab81f0836f15d4904401b803606da223c5ff0001108e21186fe887f40b400044339cbe000218ec4850639088e2008222820301e4080443189b61532056c35d0159030e2bb80c288571e044078b6e80e701cc1bf44238972000219ec1ad06790cae1f98b3084df06b40d18ccc846709dc18c4005865600141194007800e09ba20ec00720c5017e003805e83d3001c0f44417800e3cfa206c00726c908a600382288817001c99b4403800e3eba1fec00718450fbe0038e1287d7001c59b43e9800e2cd21f1c00716710f860038cfe87b3001c61043c5800e30721e1c00718b10f060038cd6877b001c66443b9800e34021d9c00719410ec60038de8875f001c71843a5800e372a1d1c0071c090e860038dfa873f001c716439b800e307a1c3c0071c550e060038cfc86ff001c6e44377800e387a1bac0071c390dce0038dbe86e3001c6074369800e35ca1afc0071ae10d460038c6e869f001c6bb434b800e36da1a4c0071b8d0d1e0038d92868b001c6a84343800e367a19fc0071b0d0cf60038d9c866b001c6cd4331800e31da197c00719450cb60038c808653001c6ef431b800e37aa18cc0071b5d0c3e0038de4860b001c6704303800e33a217bc00716750bd60968db8842737e41098e0a85e7128454842ef85ba0c4a162c56705890b8e5978db885c3121c01682a125623d842f08619009a012c0a191130d262fb41ff8a910e3e0eac188922109510b7621a8c7c80070b5c0018e6e85b7144402042d99f8e178c82442c780b2263a0c8c42903210b160d89034810f00bc03a818724a6021c24f810085831b2433c86830d8a17cc309421b8db6086a15fd30d0f01071695e81c481eb3e4c37980f485771c640cf89bc838b15cc966841503890ae61588adc856b09b456e4297852e29e2130c573165108ee7fa8ef684271c0c70441e59e9634d20c8c17f1d2d04fe1d59162825b00040968191047604fa0c8c12d040a04fe003812d1fda0982096c0071c0638b470d82b5057206440e3812d027e09d4333912f04da07944d189b9019603345048349145907963de8d60825b27fc09f82b5004e09d4751818d093e021c15c82bb025a005402580e901ce0f7c1ea821316ee101c2d7854903ca106c08242bb804e0634043813f07da0f9c07580e70426151c5c842b5856a34fc0308e1a857309d43338e1308521c0c50e89eb244228f215ac09104c10abe30686af245d0ab621b843106dd0aae14d8af684c338b47018d3f099e09820a4c33f0291035e70881771b29001600280d6842704d40c78212855347dc3b98f5a852f1f0496e8806851b174c7c89132824f3fec3e0812703c50a261b0835f00a61bba001cf0910be000c9d5428780464a0213ec55f0aba141408342798302082a06fc0df254d09d60038e2e84e3063c79d426f9bca0cac6b8426199f62cbc69f425d8cba04ac762406fa3a20d2403741b7803e06da12bc26d15b5095636486c50c21094e42787ad2365015e19585670c060e740ba8f990f4e015c3d14251830a0592126cabb159a1cc45674249800e380a07ac0f5088e01e419941d78a62075a0c9ccc50325090e26e8d8a8483129c5d840478962011a11ec07b23f906be62781ae83af136c0eb41b7801a06da0f8c35f03e108a65b08af2844713641bb421d81c219ba10bc6c31125080e01a8afa83ff1af43f141fb8d823a720fbc5ad04a907c61b48fe483db0dac1b382ef080106ce2da80f7036507ae39781e481370a24302809a83b7146c84941d78392402a0e5c721083907162d7904e838701748e241b78a16041a0a8c1511451041e083853481ef03dc0db81c31c5506a60d481c50e821d1c52041c5943e1ce451040f781ee38ba0adcf531466056c3a48a428387169c6e341c1937a26dc3a189b2836f16a42d18dce836b49144de41b3943228c439a8a3681e328740788a3c827b04f40d987470e6a290a0d9ca3b0e6228fa0d4ca3d14761cf450e419984ce0a020c9c41524c6111a0c5cad103162b543a38ac283171d0439f8739158105ce5368a6314d60eec532415f93b627744ec415788360e220aacab7152e0ef4550415395062a145404151944e1c9451541498a4603aa0a3c1d11fad04f650e8a1f0e5a288a095c41b082e197a092c1fd0625048e7af8162820b142497440f7a58e374a07ac6f51f2503ce0e587210b31015e3dd879100ad038e20d917081bf172472640c59e1e027a05dc2d7035a) (ReplayFast.packedGroup 6 0x30423c84cf066a068c5879149205e1e043c185d1022e201408540f9803215cc203917f039e075405b81871d420bc41f984d907fa047423c80f91f25071e1ce8b00834f069c04341ad8d2a151c44841a780323a845538024823b00bc15b919f011e0ffc23b4087803a000c04385ad023904c629190870e2617b2085c45521c6206a043c2f107e6006400e813718b5003e36c85230dae003c0764003804e071c0018ea10691000e0e380030032021c08540bb81760902085cea1070e3a841f7803d14c21e043c187a1100a1dac0858131163a0d0a098c03d1d420fbc5308781100a1e0c3b5810b0f961e840d681e9189a0cd2085c02f030e02dc0ed4087803200f4085928d010e12ec92181a71c1a04c46f941a79c72381c6f686671421021e00c8091034e021c039410b803202440d6810b034f021c0ee81a683b711e47bf41c799b2000c0e38d0282eb05d430a41c7803a042e2458a610f0620440d684d108f245244ca8fcd243d03a60c48c19096229e43e081e325ba0db4085814903b63e32001c0030306000c62d8b9d000102ee2fc8f5e8007000c75081c718b633646828d0309a202ec1378ccb03e633aa05dcd051a0600640748ceb19e6109c26880bb0cce341a074c0b7027200a4403818901d21444675828d19c5071e0018c5b05e20fcc09b80188007071c001839e83e7159c31082d7203a404c3c088968007000c1c3415982b20cd2001c24909320f141ec82750086000a0e3c025154e00620d3c5b501ee27220c1cea10001058e417800080330064013c84100010066013801917ba047a013c019004e454c08f412f8bb20fba013c027025e006493f807d02871dcc3bf8e2114c23702097c019023e00c62458efb19ed006600c8bdd0061006600c8d7b0062009c00c8ea1025e454c01e8e3709a63742097c0191a0900c61cf801980620d7c018801881fb122c30d80fd0c29006600c812f0f2e125a097c0270032058c87b934d069504960bc86211fc218ec39f822a823b122c84d84d9167e11e40a180f9025e10ac40181110bc61154288821c80330064018cbdd0239006600c811d004e049400e84cf007a09240c18335228a0c3c018849d048a0fba0c1c1830dd20e6474141258af6069c1a44019823a009c00c9153214215ec0d38cd880330bc41f9811d0af6009c01e801d07fa133c23c81a70692006419a812507a60c3a092c5af09b20acc14a884b20724c941868125093e195c1ff41a788f2133c08c8bd7205e1da43b381a7100a1dfc406845708aa398c8d489950b9607ca097c4d908f247c423d8766823b04bc6bc8027023a13440978163165e359a08ec11d025e3a8466141758bea2652097c02702ea04bc0b1934d1c0d05d6097811d09aa41ac681412f804e0474268812f007a134c0b182e309aa122c2d984ed09422e5c96f416381222712097c027023a454c2458efb19b211e4326411d86be04740978797070e13445978248823b0d7c08e83868127188416b8ea910be1dfc74a80930de206847b5411d804e047424c803d07b20f1413a800389a211a47419021015e000c2b28563085210942e885cb0fe904760978027049211e400c801d066a058c0ba81c68033007408e801905e60fba0b1c4d1066a0b14187412f870e009c23c864d0691009e0138c97025e009c6534143891608a2097c12f17ba050c4468143004e324402184cf0f2e058c6398c69035a3aac77541638f2e010c64184d31949050e0978ea1004e316a097c025004f009c7118027025e11f408f8c2919ed04be0138341023d009e013812f02c6050c4468d6682c704bc01381630286207c2374163804e04bc0a18162845316b426a822923c5058e793877309aa058c2d6909b0453127c250831682c7010c269888d1c0d050e04880d308ea13d472e84a109aa0a4a097c35f004e058c17a8f270ee61dfc0b1913103420244731822905a2010c269838708a201ec096812f05360af2097c4d90ae63d24248807115922b1c0a1812f1e3a05a4135836f074e067a0b1c39f0122034c3cb834908ea3c9c3b9877f2262068473182d10086134c3cb807b070e11441788af309b20a842b981cb033e09840b184150a7e1f120e5c57308020a841328015003e1f1478c9113074e10bc0e542f5911a0bd2013c0271852341440f8cd906820dea18bc043099e1dfc40691311cc60684168831686f733ac16b888b0f0e3cac96d8d06868313542468e5d09ea1284149c2f109560a847b0821f828604bc2a9935d1521009e149821f073e009c15e433d87de1c4c221808d14410af62338248804f009c0968348804f092401383ef084e010c2678499015d009e1248027048b0af424c8043099e222c92880030f0209b42e487cb048a0854895421f8086133c19e416da68e0c12055c0ab02da087a19ec3e1025a0f0418182d710f61e1c79592db07710a4e149801d073e009c1788af3054212447dd8b951ec20b0480a82e706220c3420782dd244208041f7808d067a13641bd84b10a7d0cf62da80f714690a4e1788af3003a212c159849b09420a4a177c62106810a4e1498e890d564724177426b8bf609aa039c33d00e50936515824d0e6a1cb455e449d85e20e747248e9510be023413a929d1d5112663338274856b063415e863310161dc485f82b5238d023638182748033060c1788af3056e)) (q (ReplayFast.packedGroup 6 0xb2c0c985f508e614a47dc85570bfa3c3452e80e508d60fd2008c48b0b664a6c250849f026a135402992d100223732025c01300be003c001807b00960c7c190835306ba19fc345843d0e2a0eb402684c5033605cc70a80c7173d0136048836106ba078c190832509aa30640b4816b0962020432f877305a2021a025c00300d20064001800f00be004c0258e230006003c02f8019002611f4025c48b00f601cc167804d0096279a026c13900e601fc3b9809700fe1dcc03c848b09aa024431681ed009a18b409c80290cfa148c36b935d0ab60894083409789aa4724406877f0916133c0218e6305a219742fa85f908e601342948523014901ce03f8773091613542f18e5d026212848e4804c8027003c24584d50006004c2d9929b094201cc1ae868b075a197c168807f0ee6021e3bf8e6280e7017c001808700e5024e04891311cc60b5c5b64087801e122c00985b32536128400c881f09aa000c043809300fe02563b9877f172e44c463d81b11955024e00c8003001e017c0098087091616cc94d84a1103e13540488093003204d40c7814903de000c267804300fe1dec3b987770eb61dfc4068b970fd644c473181a105a2083432e865f09c217d42fd85f908e60ab42f98529016a46f42ab80e70a220f7c8998a5d1912026463a4093891616cc94d84a11dc604d40c784d5006a0cec70780c90a22007c13e807f0eee1fac22c85c90136070a043c48b0b664a6c250849f026a135405b92bf00a64394008c0110e46099a009c0030032004c048806903123062009c0190006004c007407388fa388a009c4d50122004c034c04300d2360c03f87730efe41c46e74069a18a19846d1405f801e00648a9805f14be000c64b814300fd017e00782f1000601ec00c83f3026e02440699153009711e4025404d901a1dfc05b84cf008644c473181a105a23374391865f0cb63e342fa851b200e06da009c0e92392004a025cca50cc2320a009c0b701d22d5c0c48013075a196413385f921a6052409186930c824bfc28d81b680270e9c0958160801f003c00980028047110c02f89e480272234124400f80060244049811f00060244069801900f601a423a8013001e008c02583ef059a02347b2404b80060244069801900f601a423a8013001e0bc4579804b053e130c0268573031229e425a87c1039e18b471f825f0cf22faa025c0030122034c00c807b00d211d4009800f01720bc457982c1098601342b981890db21f0402586d726b6434a026c479065a4314198404b817206240a486d8801f02e41788af3005204e415087c50582012c261804d001e066a026d0ad01ce437c2df404b854233b402582c102720b7402680a307fd0136676804b009a0b0409c87c50052088c0768523015a40a42df401380060244069809d099e000c04880d308ea01a41788af300f6006401481390542004c67682c1002e00ec025807307de021c205807d0ee61dfc04b82d101ee1c4c2da80f904fa437c1668155027e0c2a039c03b0122034c23a81390f8a00a41788af305ba3f9c04b809505a20684039830b0312039c1ea927c80d3000c048806901273eec08f87970046034a034c2f115e6000c03d8019012602e4034837306e204741a3406981260a5400180190122034c23a861900d20fbc553802300fe1dec3b9875b08f23954001801901720bc4579807b065a042408e83308127000c00c809306e619841ba40938122034c049809d821a11e4330832c8127024414a80d308ea186403483ef099e178c01a82f115e604e41cb80130f8a005c01d8ad9010e102c03e8eeb0ef61dcc0d087fd0efe337404b8399082a0b4432d85b504fa17f41558327079202341cf408780f601cc20b8eea80d30a541788af306760ac47b8922d0b92088418682e721a60ae48f6816b0fd9014e0c092328023122c0f7836f0db602747dc40038006454c0018053002200740348001073d01a6034801922ee0fbc124849d066901a6034808707420ca4000934706ed021e034812d0002021c1d183b3050e0ec2043c069025a09240129145061d01a600c8135031a0c8c2d7924900d24d5424f8f470016092a029c0030022007408f8053010e0fbc1248159070d021e0298019025a000404383af07460ecc1a18aa50f061dac0498e7d0761024e00083b300460ad2043c05304920e1c234833480a700041cf805307de00640c6812d003202dc012803d04920e1c24c84d1015e3a0c1dd809280a7006401781351a360c9c1df8511025a00040598053075e0e8c1d983b109a209dc10c88831d0a08ba029c249051a0c3a008c11f000200640018091003a2f64017923507de0044018c39f011a0cd408b830e802300bc91a8135031a3a8c24f8bd905e22bcc0088dcd0f8248cc1ad835702663e4c0d68687044a014c0584003800600c408f80038006058c001808701822f7415e839f00322bb402f833c8183000c5ee810b010e000c00c80c107c20f041f183e90606133c23c816d077a068c88b914915361e043c185d10b9609cc402881108aa26548d484f921da07ec3f4416d80320f841819145060a0fac17b80b9023b130c09886d88217021c001801917ba0f0c18183e1153e05b207cc13900523ec48df86db0d7216fa043c003010e069c07c8ea1073d03e607c80191d42042c1a441178ba6071a085cea10af6) (q (ReplayFast.packedGroup 6 0x9402e800113fe047c034852106bd001e000839f004a0174024800113fe047c243802d09ba01a4290844901061dec79587770f221de400387af0a220cd486584991e5e036c13a400780020e7c012805d093201a400089ff023e1484224808307fa1ddc3c8877b1e5601ec00383ef09123f8437c85c900ba00044ff811f090e01240a380690a4200b4206851100ee01bc8fd81112226153c06a80a704c6185a037c05d0092051c000840d219a27fc08f802d00d209b417e830105a2107c79181cd02260b2403792fc81930dac3dc4007800e0092063c52100d101d694c811e800f0174003830f00ea01748668049076e06ba003c227076e079c012805d00d243341cd83fd000227fc08f8521090e0c54003835f269e05ec0cf82cf14b10306040877b0eb644a410a88671cde3a642e482568007000c0f240bb8006395a05cc0031cd502ce0018d46815f000c68b40ad800634c2055c003196d02960018b668147000c5af409d8006344a04dc0031a6902660018c62812f000c6a4409580063482049c0031a8902460018d2a811f000c69c408b80062da2043c00316c501a6034805d00eb00044ff811e80e7393c31e4069805a121c230849b0942121c02e8493005a47240814067863639341dc405f860610b41dc405d80060482029ca4f0e4a293200fc42d003d010e26b8f40807b2f74012402fa26e047a00fc5a70cce2afa00dc02f030e04040474013852e152c27740119f7604b2007cfbb001d002e1ed92cd032d001603b80668007000c002937900020e7c00280030026002c29085af026a038401b83d7090a086c5f685570a66014a005c05d0086024400180050026007c008807b083a0674005801b004a0d7c187803d2229002e24283ef003616bc26c800100723f1c2f784630946127c7a38289048e002c16c824b0e3a1654389808d0a7614e453d8a4714fa29540a98059065d007e0018005002616bc00f80370a4202e409a818f04e203841eb80eb029202d419b8f8d00a7148401b813507ae16bc07080b909b2436c953849f1fc6002c38e8198803f010c00180050026006c00f805d004a00f4008835f061e083c88a401f8122000c0028013003600e42d784d9090a3f1c2f784630946127c7a38289048e002c16c824b0e3a165429d85390c2e17ec1568c3906dd006e09684210515004e1c3801300860fbc00882a90669004e1c3805d0362000c002805304e202d400f8521031e355c01b813507ae0044048848521b64a9c24d84a10036156c36285fd002620b413a81eb253a272a02ec0110669014e0088043000a000c0b8805d00a60cd202ec369068a0d42029c04321620e1a022cfc30ef5010e0218045003a01d40018033000a04b4048828900a501160218003003a12fc86d8003000a4a64096835f070e0924012830f09a20112021c003140e001402185af0d9601a2021c003099e121400281710022017429087b31f8e0ef41c083c300860c1415f8aa480bb007419a835f070e00940199235025d0046000805f0022017444683a280bb017c24b801180061214000839f000600140088171004a133c01e805f061e01fc3bd87730eb61dfc89881a104323fd43a8834d23390046002800300720bc40a58e4b1f8e17bc14a85e322e6147c23186150c3641247af8bed093617ec36d854f0a7201cc585805d23ca1c5c00883ab02ba043c14040119ebe06ec0088cdc80e7061421c82b107520a441fc4069a27a007202fc01d000606e4002c00500020e7c02f934d00d1017e02f824880d301a4002c005211e000a034c003000a00741fe839b2279017e02f8003000a423c1a4405f80d2017c00280730006423c2328eec80e7000c84781a3066901a602f8003000a423c03483ef02fa01ec000839f01023bb43bd81a10ffa098413a8399009901a6002857300be000c847807307fa0094034844906be046401e807f0eee1dac02d826d00fe1dcc3bf8eed1cc606841688311061a0f3c1f2816480e7017c0018005211e0004178814b090e15641cf8449099e18844478eed05a206840e5405f80060014847805e80d302dc29080370ae601e4178814b2592062453c8413262a3ce407781cf07fe434c1e683d504b20c2202fc003000a0bc40a5801d00a70ff489e400580060a74002403b81760cca002c349070e001401d80251fce298201dc0050076119419a8e3d0ee646ca01dc00300a6410c24f85211e3e121c09c8005006e024405b8559024e03b40b582691d6600ec7df90c880a70d24002835f070e010c26940058006001489b801c800b014c00e834900be000c1fd83ef06be0e1c22581190f0219343c787b508ea48043ea85110b923d5c002830e80a70094029801c80bf0d7c1c380ab0669014e0298003090e000c7ab80010579014e00190230a3e146424387d5097e00b40008481054e0b84045404d82fa2f4a025d077061d003e40f812c8007009c0078bdd00050066094813b21a60ffc80140138db617f43af401187fe0972001c00f0916012c2d9929b093e0064001818125c20042001c00f0916012c2d9929b0942207c00984d5000601346ba80531c4e031c6cb4053812a01f2026c00f0096004c02f80030032013406b80810ee61dfc049404d8b66207c09a807f0ee620343bf871309164a6c25084d500f6133c0218b971cc608f4168865d0cbe) (ReplayFast.packedGroup 6 0xec05184d7008238fc0f8836f00ee17242d98ea1053a433400b80451c4a38646e98d0702fa01cc3be82db033d011600180770b92013475088410e260a748668017008a0f2c381927b19e50116001803b0146135c02081f106de16cc02690cd002e0aec05b8339238a05ac0228cf708f20bbc6794045808a01f203bc0030076135c02080030146135c0f88255184901ce4da806f858e26b202ec00309ae074c1748f8a809b000c26b906b00060a7405184d70082210401d81f11ff20ba420080151f160dbc71f8ebb091603f47fb86db09e2127c25085c90cbe080420a93310ab6059c288816b1c461df468240418006013c0e6809e807b154409e403b8006135c17281d11f15009600182e9062100864d1899b05f2264200dcf3721ce47c2009c07700070174245800300fe01ba001c003004a017492680ab103e005c002809309162d6404784cd0079000e00180af002602ac04a8087015a01040498253012d004e0578095010e02b404080b300ba122c0128b59011e00ec03c809303ba025c0d2866708f22a3a001c773101a01740128b59011e000c05584bb007601e400d8093048217d407d400380821dec04080b300ba122c0128b59011e024c00180210ba602448438013100d008604380ad010202cc012805d16b2023c7788511210e4dcc0484003810e02b404080b30172008404b80030cce01ca010c095010e02b404d84270172020405987790f5e1dec40c87fd1e5601740128b59011e174404b80030b4e199c9b4804d00421d3c0fc85dd049e07fa043c02500ba3a840558b59011e297c4e2801680f301746148016804b0094020cbdd00b900ee850805c804b00ec0478093013a010402e8079010202cc7cd805d002e30a4055881f091613542d08097004a39741508f610942087a012c09502f2021c05280ad00fe10b4333877b0eee1de479580a90f5e4b6c18081f903ea1014127811b1d920092040c84100b901e602e848b0126133401e806f9df602aa01ec47900fe1dcc79b8e93101a09b42e481748077024c020805d007a02749bc80950a32147c0458f8d00ba135428884b7235e005c3cf80af00f200ea020c06f00b900f604e803d26f2017201ec05d06f212dc23f845f240202ac2e480170bce025408c8097016601fc3bd877910ce1ebc09240258f7e4dcc13f4017802e026200fc4d7013e13dc1758fb6802f02ec00f803d0082009c6488ca7194a18840408c9701a21dec3b99373191a005c8438a9918f1005e0208017004e007c01280bb160a2c240408ca71922325c068877b26e6323406b8c830ee6395401e8ca5192a2c7463c80b70ec2005c0138041003e009405d8b05161202046538c91192e03443bd9373191a035c64187731caa00f46528c95163a31e421382cb076a00d43ad862109ae3edc05884cd0f1615847fd9335082a10245568589151502c67db836f1db2013c16893a30161035e1da803501a6464c12182cb1ef20a6419c8cf081a301fc06b4081810202ee06b92730176009406d8c9701a221ac64640d18082324401284b7003e03449b840db804e329c01291530082324465486670c422c0c583803d194a31c406b8c831d563c9c2d3842d1e421dec3bb87790ba63cac3d780a925b60c040fc82d305aa0df49c340d381a6090a068c5c923e502065ac8024803f009404c80411922035c8a98c8309aa144401e80bb0c4232a465285a70cce020464b91cf1de201fc22684750b921dec64a8f2b01c24b6c13682d30c3603442a48ab9003e0f7c55a40818cce00f465285a7096e11fc5ac8eab01023f843bd87790b923cac3d784630012036a070cca90cce4d0a06bc01718b502ee0138ca68083009c653801718b60bc40128099029e113c64b84d703e200f401380170f2e0a0c64184751d022fbc2508b0901760ba45ea865f002a013c7c5872304ba106c14f84f103be3fdc07e8d81059a059c8b291e90b92067c3f68040819f0a1418940438882041200bc025097639742458024800b001400b882f00b9005e00280970166010c06b808f0f2e02b4333862100ba005c03f84890ef61ddc00186fb10ce3cac9b9876b0fd618dc04885c90b9602940438f37203247c4136827b04e614440a6809d019e04543a980ff084a0bfa06bc005211e0172021c00500ba2bbc0554017800a4dbc04c400581c216bc02180d7002e1c740e492f9008645a40eb8004802f072497c804322d2413c8fc85710ade03a4002c005002d010e8ab80430002039a021c043093e03a62d88aea808745a4004801503923bcc07480ef0b62010c0e280a3048605041058211258a10dc7ac40ef8846455c07340e98b5e108c8ab81c909b6165c29b919701cf018408f40e5803a083c1af40e181460e6a002c04f001200540e485af25f2136c0a080e107360012070c5af0e4203cc8fc854326d9005e00b80091fc62fb47b1831c81bb10241e880f481af135c5ad40d582820822069c437171d032625d8b24814f076499640a397ba01be245806f22a610cc61f835305e20d742228bc908a6311a041c4cd047501be26a868b06ba052c5fc83f301460ba42458e5d075a19c2034c5ef00724152031c233069500b620c8388800f0094034805d000227fc08f8007081a0074243802d00ee012494c906f1cf23e3c9a7806b019203740314007804a01748668249000e)))) (q (q (ReplayFast.packedGroup 6 0x26a00dc01108f2025404f8fd30106017c2e4807f239e1dec3bb85110ffa1dac05f801b064e0cec56280ce80bf3a4c008404b805e025a01bc6a1007e1334906846d0f1616dc2b28216805f00bc008809b008a43dc8a98094805f3a8404d401181260a7404d4009806e002401780648013012c89b804b25a60044004800700aa028401b83050096415c13b803b139e02141c5805f13c9012e08f80610306007401bc0110012001c07a809b009603d418780110012001c01f809b04ee01fc3bb876b00b604443bd87bb1e5600dc07a807b21b61484953849b0b9208d419380ed002a02a416882fb085a019a008c06301e6026c07c80c70022005c025c04b023d03e606380f901f6283c00e40fb80c20dda07cc0c70c62037e030811e818f117400e92a70b920c3c00880171c9a09dc04d400980c6047c01783c1018e005c07a83190012037a07ac06301e74b4c08f40c780c6031c08f402f805e018e000806080a7036c1c68088803f014c1804003803e000a004c00900c5034e069800280bf002402f400b8016000a011c009004503be004821281d3002410240e78486000a062c0c50005038600481aa81bb002477f40db8d3e000a009c0130e1d035e0048f0481a3002494e40cf801237e205fc0091c1502f657c800281773e7400140b995c2000a030c00300120182059cfb7000502c60098650815f002492b40ada326000a050c0a1000502ae400800281533a6c00140a783a2000a028c0510005013e0278002814b1374001409f8012382204ec0091c0d026e0048248813300245fe40978012359a04ac0091b71024e0048dfc812300246c6408f85da000a045c009088502260048444810f0024165408580120a92024c0490005020e0048dd681033e2c0014079813e000a03bc4f7000501be0de800280cb0024181405d89b6000a02bc4d70005014e3ec87db0f6a08c2026c99b142e01644eb40478006014412d84f6808b0024675404380120d5c1b1402d8026000c0ab802d1f1500ee00482c880331c9c0294009800600640044031870e159c19a400980860114004803b06fd00260228043001200041d24009806200240228d8300fe188454c8772808b010c02280430002011c021839e808f00c40b780470ace020a023c04300760e1a022c0090669010e0018bdd09ae3aec250800309ae0ba402380568077000c5ee803b05e22bcc174844709b600c403d8009219a005c7ce80a703e23fe4218801517aa3fdc14f84f123d20e0c20b82cd009a479408f85c90efa1d5c288806f0ec20652018c003006232f40218031008a12e468240458006321c01840438062454c0188043008a2f74681405780060ba432f4043800600c40a78045219a005c021847919ed010e00180310af6053c02284cd00ae159c178832b19b22d0c67b80432696338c67982b117a9015e02280091995011e00184d70012194c27b40459d4200c2021c0030432135c00487c927520b4413684f706223e2c02791d6806301141788af3003a011c01883fd0006212c24d81f105664cec82c83590876010a018c009066a000c022801d008e017491a83ef000a433400b803108ba0e1c187805706bd00c6022801d023e011c02e923507de0024018405d9436000a023c00300ba00ec1788af30012433400b82e91e523fe40508047009e0dbc8eb841b0622196c30286010c0e1f5408f8479049a09d202ec39f0006136c0f8803b05e22bcc0538f9d06de0ba427384f107de002479481a104ea1c0c2018ff7083e01741ce833480bb0f1c3fb8e551d2a46746268219067d011e1ac90fc808b060c00e4025800603dc2da8f8b034226dc0b5818900fa1de43d780f706be399c1a4401985e22bcc032400980060bc45798065000600240e98f288013000c0048019004a03dc2da82f115e6137400082e90802017402380450cb6197c2fd84a100ee0d5421a83830e260fbc07a89fa80ef000c1788af31f6e0dbc2178409266a2e6a022c00300260bc40128af305d2100426e80011d4a103c0228389086a130c026c00305d210045ea848305990026001801300320bc40128af30306137417484011ff21824050805d0d3e011c00a8009056e488441583ef009a1c8c1c4808502cd013600184dd01ee16d432f84a1011203744fd4019804a09d4012803b003203dc2da82f115e60004026815b031612548b886e500ee0d943578b48809b000c01d82f115e61b5c03c8723009a0eb403b81d10d1a02f2026c7230db600ec2bb804d1d86011600186ed05e22bcc26e8fdf0e3e17ec0224079804a06ca00cc00305d2000c01290cd00f2006400180f70b6a062c0ad80e322e21b94722836506aa00043868009028a1c4c35786b1017d01e601282748033000c2a790cd0a8a06dc1ca803b05e22bcc26e805d028a1b5c7c680770cbe1c7c00c407780061a4c7c685f91fbd0176001835906ca073476c404d800607349a9404580063edc76c40438006212c159849b2676033a01dc2df00050096001804d0146135c020803b03e23a84021814f008a0dbc71f84350049011600190cd002e305c93d8b428087122c7cd800310821c4c05184d7008200ec2d980431c7e01148f4802480870d6c36286c700863122022c00300ee00ec26b804100ba210414e80a303e20dbc71f86db008a16fc23886b300e714d42ad40458006) (ReplayFast.packedGroup 6 0x6c0048e5d09ea12e42a48011002603b2008c0010006001c008800924ca0084023806a802b07dc000400f8002002c0018009001e2f74000400f8d8a028c02b801b005a12e4050802f21a60eb4043803b16ae080c2a484f48017000400180090146015c00586c7001e005400d802d0972028401790d3010e00ec19d91c5015e06a200ac8590001003e02b80290b5a00e4025400b8012002c007813c802700d401d400f87ce022a005c0010006001c00480a300ae054408280db0116010c044804521a6004c0af4007812e003a002c05b008a0e3403840038016001c0028001053a015c0018015005a00bc1d6868901b206a402b80dd00b60e3403984eb169100560018007000a000402b810500b601141c6815f002a122c0a88059134e00644d44015812e01c2009c05900ea26a2001c007001200f400e80050002015c362800d0db600c40098025004615441ed81970006029c05e801517de05a2001c00100ae00740cb804101460dbc0288002802700c436d800100ae001400686c50016001c004803d003a028c01684b9014200bc01d806d06de065c027801700ee01e411f8237002500c636d86c5001200f400e80050002028c02b92af006200bc03640318002015c004803d003a00149578041001a1b1400380a3004a154c2a88031009201c405e805e8063000402b8009007a007400292af008205ac36d800d0d8a001c0518031008e01ac059836f07ee104404040318002015c002800d000e00942a88553053a002401e801d2572013423c8a290e5628aa010c05300a9005e1fb8723004500361c7805a8017001c004803d003a001400080570b5a002c05592af00c626dc02d838f0369001e004803d003a001400083e707e200342d680ab255e26cc4db87370e9226fc4dd8007060d003601e800907da0f741f883e7003a0014000829d00ae00a4030849f097200c4157800d1cd204f4957822d0082059405380210916005a010c04707260a0200bc00109ea154c008804d004210b46ad80cd0065003600080a300ae0124054809700f2021400680171cd101865d08000807b001400080570116018402587130b5a12e4014803d1cb90186000805700c2019425d90a10059019603080050116002400080570e32067c031802d0972021a031c0010b5a0702030c0050116017438c819f0045017600f88410001015607889db05f22882029c0f10e821c9c511404ba05a1c4a01cc3ed07e202ec05186c7000e1b9438680a10e421abc356836f007603ac1c88704806319e4340870c805f106c04780808053497c0718080804b00945118a210e522862012c025148a1d0c51b40258e561cdc51a4023937e26cc39589bc803b0b0c00f401782d606fa007c09d0052005a004c00913e2003c4f2873513d5003e00489f1000a000402b805b071e27b439689ea8013000402b800f001200b2007c9eb000212e400789e50e8e1d044f6830713dd003e002800100ae035c025805b071a27b4007874509d627a2007c993139e279c02c8070801300bc4e04007897200bc21f4005a2a600060008007000a0e1c1cf801f003a03441fe839b00c601fc3b980a5014202b40738359004618841569179153202e419a40078136018c00780090692001c216811913ca01544c9400f80020094031839f00c2047c808801d00720fbc1fe839b00120294050800f012211240208349055a039c03780d4801f0294007802500c6026c0188005069210b408c89b300a6263a018c061023e018c1cf9011003a00e41f783fd07360e1c266803b05b208ec018806501ee16d44db4039876e05fc0468206804b02540008087014a003c04a801d0012002c1c3816b00fa00041cf80d101be1dcc04d83db007600e4310805d00d22a64168849f066a024c01240958306007a007c00f000e0d22005c005001502261ad83670111020e236861f042d01d61db8011008a016c1c783df07ce26444d28997134e09dc0f0405f816202d41b7405b81b60222022c0db008900ce50280cb133d007e7508061023e007c7509299012a0d2200fcea1073e3a8400f80070232018a00fc05f1d42026c02d866700c2047c04f84bf0066001c24284630136172400f830e80bf3a8403a405581ba0e3402a405b9d42027c003805f0232016c03ac06100e9016e04d831b04ee00fc02d876f1e56020c180409f813610b413a406b870a08e4035402387de026c214817f010e26bc011819108b60b440fe808080db0104050836e805700ac04f809700d902a602b8049015102160368b6b002d015602a814480d70154042401780d6005a036c06d002d01c60388016816b0a8c00b40b1851e005a04fc29b002d027609c80168133124400b4097891e005a007c00f002d00a60148016805700ac00b40498092005a02ec16b0181007e13b801e8017002c0cf40198df2006200dc0b7003500be02e802e812b4184074409380de0942048c00901c901ae024806a80db012403640838932026a033c0c90011019603780c280c700241af405f80120d3a025c40f008b0e2c044401b802a02d406240118136006c02584bb164a015c00892a501de1c4c23c90e0805f16342c880b10101006e022802f012e006c002809d0136210400d809b0b6604d402f8af3099a0264048856700c605dc06980ce80c708ec04f405f80de09e200dc01b1082)) (q (ReplayFast.packedGroup 3 0x3a4c350880d0fd6172c04180028027009c009400d97ba0032002c0a500090056015800c800f001c4f2400180023112007c00f00023892009c0011c75003e14e800c800f000413a8001001e004c07080671a0e00040078007053a389423c848b1e6e000405f82f91449003e00780150033007c00bc0011a0d005600081831a0d003e000800f0026009c71d8001017e35f403f877b26e637c487b802a801f00040074013801200468a9800c801f0a74712400d800209d2005c0011c7100260008dd28007203423c90f7006e4062000c00122a60004245805d0002002c001855309e9000e001800100ae002c006800f002a) (q (ReplayFast.packedGroup 1 0x400a800100f6004404c8005004e00ec0034001800200340054001802618c400f80110012003c23c8013099a00fc000801700fe43dc8e787730eee) (ReplayFast.packedGroup 0 0x270032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34345 : (runProg 6 (evenMask 217) (s34345,get4 s34345 0) p34345).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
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
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z5951 := (m.poolC false [63] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 45] [58] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u99 := (R u35 Z1765 35)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have good : Claims4 f s34345 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3620,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z809,(R (R Z4827 u8 8) u72 72),Z809,Z809⟩,⟨(R u27 Z1564 27),Z6482,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2677 116),Z7649,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3860,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R Z1014 u52 52),Z5190,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 Z1856 116),Z6785,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u91 Z544 91),Z4308,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1227 u8 8) u22 22),Z6000,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u57 Z2080 57),(R Z7015 u128 128),(R u57 Z2080 57),(R u57 Z2080 57)⟩,Z3169⟩,⟨⟨Z698,Z4708,Z698,Z698⟩,⟨(R u27 Z1404 27),Z6204,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2388,Z7299,Z2388,Z2388⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3689,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z859 65),(R (R Z4857 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1610,(R (R Z6607 u46 46) u110 110),Z1610,Z1610⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7754 u46 46) u110 110),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z3984 u8 8) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u116 Z1034 116),(R Z5447 u22 22),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 Z1892 101),Z6860,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z588 u44 44),Z4428,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6046,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2158 108),(R (R Z7076 u46 46) u110 110),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u119 Z3257 119)⟩,⟨⟨Z724,(R (R Z4744 u8 8) u72 72),Z724,Z724⟩,⟨(R u21 Z1461 21),Z6254,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2435,(R Z7376 u128 128),Z2435,Z2435⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3756,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z930,(R (R Z4901 u8 8) u72 72),Z930,Z930⟩,⟨(R Z1655 u128 128),(R (R Z6663 u46 46) u110 110),(R Z1655 u128 128),(R Z1655 u128 128)⟩,Z2796⟩,⟨⟨Z459,(R (R Z4044 u8 8) u72 72),Z459,Z459⟩,⟨Z1140,Z5735,Z1140,Z1140⟩,⟨(R u101 Z1941 101),Z6909,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u108 Z610 108),(R Z4540 u120 120),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1353,(R (R Z6079 u46 46) u110 110),Z1353,Z1353⟩,⟨(R u108 Z2257 108),Z7147,(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3279⟩,⟨⟨Z754,(R (R (R Z4769 u8 8) u22 22) u72 72),Z754,Z754⟩,⟨Z1516,Z6318,Z1516,Z1516⟩,⟨(R u121 Z2523 121),(R (R Z7447 u46 46) u110 110),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3509⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),Z3811,(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,⟨(R u91 Z973 91),(R Z5100 u22 22),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1760,Z6740,Z1760,Z1760⟩,(R (R u119 Z2857 119) u120 120)⟩,⟨⟨Z498,Z4160,Z498,Z498⟩,⟨Z1180,(R Z5951 u128 128),Z1180,Z1180⟩,⟨(R Z2032 u38 38),Z6951,(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u57 Z3112 57)⟩,⟨⟨Z665,Z4620,Z665,Z665⟩,⟨(R u91 Z1385 91),Z6138,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2276,Z7207,Z2276,Z2276⟩,Z3337⟩,⟨⟨Z774,(R (R (R Z4800 u8 8) u22 22) u72 72),Z774,Z774⟩,⟨Z1538,(R (R Z6377 u46 46) u110 110),Z1538,Z1538⟩,⟨(R u116 Z2570 116),(R (R Z7525 u46 46) u110 110),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z824 u72 72),(R (R (R Z4834 u8 8) u72 72) u120 120),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1580 91),(R (R Z6511 u46 46) u110 110),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2687 116),(R (R Z7675 u46 46) u110 110),(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R Z295 u72 72),Z3864,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u116 Z1019 116),(R Z5210 u22 22),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 Z1860 116),Z6794,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u91 Z555 91),(R Z4328 u22 22),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1248 u72 72),(R (R Z6008 u46 46) u110 110),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u121 Z2100 121),(R Z7030 u128 128),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3193⟩,⟨⟨Z703,Z4724,Z703,Z703⟩,⟨(R u91 Z1424 91),(R (R Z6212 u46 46) u110 110),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2398,(R (R Z7314 u46 46) u110 110),Z2398,Z2398⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3696,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z887,(R (R Z4866 u8 8) u72 72),Z887,Z887⟩,⟨Z1621,Z6611,Z1621,Z1621⟩,⟨(R u101 Z2732 101),(R Z7767 u128 128),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4000 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R Z5460 u22 22) u120 120),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u101 Z1896 101),(R (R (R Z6873 u46 46) u110 110) u128 128),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u108 Z595 108),(R Z4456 u120 120),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1318,Z6054,Z1318,Z1318⟩,⟨Z2170,Z7087,Z2170,Z2170⟩,Z3267⟩,⟨⟨Z731,(R (R Z4750 u8 8) u72 72),Z731,Z731⟩,⟨Z1483,(R (R Z6270 u46 46) u110 110),Z1483,Z1483⟩,⟨Z2455,(R Z7391 u128 128),Z2455,Z2455⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3775,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z934,(R Z4937 u22 22),Z934,Z934⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R (R Z6672 u46 46) u110 110) u128 128),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R Z2801 u120 120)⟩,⟨⟨Z469,Z4068,Z469,Z469⟩,⟨(R Z1144 u85 85),Z5750,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1960 37),Z6924,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z621,Z4556,Z621,Z621⟩,⟨Z1357,Z6090,Z1357,Z1357⟩,⟨(R u108 Z2261 108),(R (R (R Z7162 u46 46) u110 110) u128 128),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3283⟩,⟨⟨Z759,(R (R Z4777 u8 8) u72 72),Z759,Z759⟩,⟨(R Z1525 u22 22),(R (R Z6326 u46 46) u110 110),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2541,Z7463,Z2541,Z2541⟩,Z3517⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3817,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u91 Z982 91),(R Z5123 u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u35 Z1773 35),Z6749,(R u35 Z1773 35),(R u35 Z1773 35)⟩,Z2875⟩,⟨⟨Z507,Z4180,Z507,Z507⟩,⟨(R u119 Z1184 119),Z5956,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6974,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u121 Z3137 121)⟩,⟨⟨Z670,Z4648,Z670,Z670⟩,⟨(R u91 Z1390 91),(R (R Z6148 u46 46) u110 110),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2294 37),Z7238,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3352⟩,⟨⟨Z783,(R (R (R Z4806 u8 8) u22 22) u72 72),Z783,Z783⟩,⟨Z1542,Z6382,Z1542,Z1542⟩,⟨(R u116 Z2580 116),Z7543,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z828 u72 72),(R (R Z4843 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1590 91),(R (R Z6545 u46 46) u110 110),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R u116 Z2694 116) u120 120),(R (R Z7691 u46 46) u110 110),(R (R u116 Z2694 116) u120 120),(R (R u116 Z2694 116) u120 120)⟩⟩,⟨⟨Z300,Z3875,Z300,Z300⟩,⟨Z1026,(R Z5317 u22 22),Z1026,Z1026⟩,⟨(R u116 (R u108 Z1864 108) 116),(R (R Z6823 u46 46) u110 110),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u121 Z2944 121)⟩,⟨⟨Z565,(R Z4368 u22 22),Z565,Z565⟩,⟨(R (R Z1252 u72 72) u120 120),Z6030,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2117,Z7045,Z2117,Z2117⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨Z711,(R (R Z4735 u8 8) u72 72),Z711,Z711⟩,⟨(R u91 Z1428 91),Z6222,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2418,(R (R Z7347 u46 46) u110 110),Z2418,Z2418⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3713,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z906 u2 2) u22 22),(R (R (R Z4885 u8 8) u72 72) u120 120),(R (R Z906 u2 2) u22 22),(R (R Z906 u2 2) u22 22)⟩,⟨Z1635,(R Z6626 u128 128),Z1635,Z1635⟩,⟨Z2753,Z7809,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4016 u8 8) u72 72),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1132,(R (R Z5469 u22 22) u120 120),Z1132,Z1132⟩,⟨(R u101 Z1901 101),Z6886,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2979 121)⟩,⟨⟨Z602,Z4476,Z602,Z602⟩,⟨Z1330,Z6062,Z1330,Z1330⟩,⟨(R u108 Z2197 108),(R (R Z7112 u46 46) u110 110),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3271⟩,⟨⟨Z739,(R (R Z4756 u8 8) u72 72),Z739,Z739⟩,⟨Z1496,Z6282,Z1496,Z1496⟩,⟨Z2470,(R (R Z7405 u46 46) u110 110),Z2470,Z2470⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3783,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z945 27),(R Z5073 u22 22),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1726,Z6716,Z1726,Z1726⟩,(R u119 Z2847 119)⟩,⟨⟨Z478,Z4116,Z478,Z478⟩,⟨Z1148,(R Z5847 u120 120),Z1148,Z1148⟩,⟨(R u37 Z1973 37),Z6934,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R Z3074 u52 52)⟩,⟨⟨(R Z639 u5 5),Z4584,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1377 27),(R Z6099 u128 128),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2266 108),Z7180,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3317⟩,⟨⟨Z764,(R (R Z4785 u8 8) u72 72),Z764,Z764⟩,⟨Z1529,Z6338,Z1529,Z1529⟩,⟨Z2558,(R (R Z7476 u46 46) u110 110),Z2558,Z2558⟩,Z3524⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3833,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z992,Z5138,Z992,Z992⟩,⟨(R u35 (R Z1789 u33 33) 35),(R (R Z6758 u46 46) u110 110),(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,(R u57 Z2918 57)⟩,⟨⟨Z511,Z4244,Z511,Z511⟩,⟨Z1201,Z5963,Z1201,Z1201⟩,⟨(R (R Z2060 u72 72) u120 120),(R Z6981 u128 128),(R (R Z2060 u72 72) u120 120),(R (R Z2060 u72 72) u120 120)⟩,(R u121 Z3144 121)⟩,⟨⟨Z674,Z4672,Z674,Z674⟩,⟨Z1394,(R Z6168 u128 128),Z1394,Z1394⟩,⟨(R u101 Z2316 101),(R (R Z7266 u46 46) u110 110),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3359⟩,⟨⟨(R Z798 u8 8),(R (R (R Z4812 u8 8) u22 22) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1546,(R Z6399 u128 128),Z1546,Z1546⟩,⟨Z2586,(R (R (R Z7556 u46 46) u110 110) u128 128),Z2586,Z2586⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3665,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z4852 u8 8) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1597 91),Z6550,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R u116 Z2698 116) u120 120),(R (R (R Z7722 u46 46) u110 110) u128 128),(R (R u116 Z2698 116) u120 120),(R (R u116 Z2698 116) u120 120)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3891,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u116 Z1030 116),(R (R Z5439 u22 22) u120 120),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z6845,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,(R u57 Z2949 57)⟩,⟨⟨Z576,Z4396,Z576,Z576⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6041,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2145 108),Z7068,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3211⟩,⟨⟨(R Z720 u110 110),(R (R Z4739 u8 8) u72 72),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1447,Z6234,Z1447,Z1447⟩,⟨Z2431,(R Z7361 u128 128),Z2431,Z2431⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3721,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z920,(R (R (R Z4894 u8 8) u72 72) u120 120),Z920,Z920⟩,⟨Z1646,(R (R Z6655 u46 46) u110 110),Z1646,Z1646⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R (R Z7836 u46 46) u110 110) u128 128),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4028 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1136,(R Z5634 u120 120),Z1136,Z1136⟩,⟨(R u101 Z1934 101),Z6898,(R u101 Z1934 101),(R u101 Z1934 101)⟩,Z2998⟩,⟨⟨(R u108 Z606 108),Z4520,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1347,Z6071,Z1347,Z1347⟩,⟨(R u108 Z2252 108),(R (R Z7131 u46 46) u110 110),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3275⟩,⟨⟨Z747,(R (R (R Z4764 u8 8) u72 72) u120 120),Z747,Z747⟩,⟨Z1501,Z6295,Z1501,Z1501⟩,⟨(R u57 Z2493 57),(R (R Z7428 u46 46) u110 110),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3493⟩⟩,⟨⟨⟨Z161,Z3789,Z161,Z161⟩,⟨(R u91 Z964 91),(R Z5089 u22 22),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u38 38),Z6723,(R (R (R Z1737 u2 2) u33 33) u38 38),(R (R (R Z1737 u2 2) u33 33) u38 38)⟩,(R (R u119 Z2853 119) u120 120)⟩,⟨⟨(R Z484 u2 2),Z4140,(R Z484 u2 2),(R Z484 u2 2)⟩,⟨Z1156,(R Z5870 u120 120),Z1156,Z1156⟩,⟨(R u119 (R u101 Z1998 101) 119),(R (R Z6940 u46 46) u110 110),(R u119 (R u101 Z1998 101) 119),(R u119 (R u101 Z1998 101) 119)⟩,(R u108 Z3094 108)⟩,⟨⟨(R Z644 u5 5),Z4604,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1381 91),Z6114,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2272 108),Z7194,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3325⟩,⟨⟨Z770,(R (R Z4796 u8 8) u72 72),Z770,Z770⟩,⟨Z1533,Z6358,Z1533,Z1533⟩,⟨(R Z2563 u52 52),Z7507,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3546⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3841,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1003,(R Z5153 u120 120),Z1003,Z1003⟩,⟨(R u35 Z1822 35),(R (R Z6773 u46 46) u110 110),(R u35 Z1822 35),(R u35 Z1822 35)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u27 Z522 27),Z4280,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1219,Z5982,Z1219,Z1219⟩,⟨(R u57 Z2067 57),(R Z7000 u128 128),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3158⟩,⟨⟨Z682,Z4692,Z682,Z682⟩,⟨(R u27 Z1399 27),Z6194,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2325 u110 110),(R (R Z7278 u46 46) u110 110),(R Z2325 u110 110),(R Z2325 u110 110)⟩,Z3376⟩,⟨⟨(R Z803 u8 8),(R (R Z4816 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1550,(R (R Z6470 u46 46) u110 110),Z1550,Z1550⟩,⟨(R u119 (R u116 Z2621 116) 119),(R (R Z7637 u46 46) u110 110),(R u119 (R u116 Z2621 116) 119),(R u119 (R u116 Z2621 116) 119)⟩,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3632,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z813,(R (R Z4828 u8 8) u72 72),Z813,Z813⟩,⟨(R u27 Z1565 27),Z6494,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2681 116),(R (R Z7661 u46 46) u110 110),(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38),Z3861,(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38),(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38)⟩,⟨(R Z1015 u52 52),Z5191,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1857,(R (R Z6787 u46 46) u110 110),Z1857,Z1857⟩,(R u121 Z2936 121)⟩,⟨⟨(R u91 Z546 91),Z4312,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1229,(R (R Z6005 u46 46) u110 110),Z1229,Z1229⟩,⟨(R u57 Z2083 57),(R (R Z7022 u46 46) u110 110),(R u57 Z2083 57),(R u57 Z2083 57)⟩,Z3173⟩,⟨⟨Z699,(R Z4712 u120 120),Z699,Z699⟩,⟨(R u91 Z1421 91),(R (R Z6209 u46 46) u110 110),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2389,(R (R Z7301 u46 46) u110 110),Z2389,Z2389⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3690,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z866 65),(R (R Z4858 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1614,(R (R Z6608 u46 46) u110 110),Z1614,Z1614⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z7756 u46 46) u110 110),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R Z350 u72 72),(R (R Z3988 u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u116 Z1035 116),(R (R Z5450 u22 22) u120 120),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1893 101),(R Z6862 u128 128),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z590 u44 44),Z4432,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6047,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2159 108),Z7079,(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R Z3260 u128 128)⟩,⟨⟨Z726,(R (R (R Z4747 u8 8) u72 72) u120 120),Z726,Z726⟩,⟨(R u21 Z1467 21),Z6255,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2443,(R (R Z7383 u46 46) u110 110),Z2443,Z2443⟩,Z3445⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3760,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨Z931,(R (R Z4902 u8 8) u72 72),Z931,Z931⟩,⟨(R Z1656 u128 128),(R (R Z6664 u46 46) u110 110),(R Z1656 u128 128),(R Z1656 u128 128)⟩,Z2797⟩,⟨⟨Z460,(R (R Z4048 u8 8) u72 72),Z460,Z460⟩,⟨Z1141,Z5736,Z1141,Z1141⟩,⟨(R Z1957 u110 110),(R (R Z6911 u46 46) u110 110),(R Z1957 u110 110),(R Z1957 u110 110)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u108 Z611 108),Z4544,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1354,(R (R Z6080 u46 46) u110 110),Z1354,Z1354⟩,⟨(R u108 Z2258 108),(R Z7151 u128 128),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3280⟩,⟨⟨Z755,(R (R Z4770 u8 8) u72 72),Z755,Z755⟩,⟨Z1519,Z6319,Z1519,Z1519⟩,⟨(R u121 Z2529 121),Z7450,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3512⟩⟩,⟨⟨⟨Z175,Z3813,Z175,Z175⟩,⟨(R u91 Z977 91),Z5115,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1761,(R (R Z6742 u46 46) u110 110),Z1761,Z1761⟩,(R u119 Z2858 119)⟩,⟨⟨Z501,Z4164,Z501,Z501⟩,⟨(R u119 Z1181 119),Z5953,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z6953 u46 46) u110 110),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u57 Z3123 57)⟩,⟨⟨Z666,(R Z4636 u120 120),Z666,Z666⟩,⟨(R u91 Z1387 91),(R (R Z6145 u46 46) u110 110),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2287 37),(R (R Z7209 u46 46) u110 110),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3339⟩,⟨⟨Z775,(R (R (R Z4801 u8 8) u22 22) u72 72),Z775,Z775⟩,⟨Z1539,(R (R Z6378 u46 46) u110 110),Z1539,Z1539⟩,⟨(R u116 Z2571 116),(R Z7530 u128 128),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z825 u72 72),(R (R Z4838 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1584 91),Z6522,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2688 116),(R (R (R Z7677 u46 46) u110 110) u128 128),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R Z296 u72 72),Z3866,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1021,(R Z5211 u22 22),Z1021,Z1021⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6798,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u91 Z557 91),(R Z4344 u22 22),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1249 u120 120),Z6010,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u121 Z2106 121),(R Z7035 u128 128),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3202⟩,⟨⟨Z705,Z4728,Z705,Z705⟩,⟨(R u91 Z1425 91),Z6214,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2401,Z7333,Z2401,Z2401⟩,Z3401⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3707,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z892,(R (R Z4867 u8 8) u72 72),Z892,Z892⟩,⟨Z1622,Z6612,Z1622,Z1622⟩,⟨(R u101 Z2734 101),(R (R Z7803 u46 46) u110 110),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4004 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z5462 u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u101 Z1897 101),Z6875,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z2976 121)⟩,⟨⟨Z596,Z4460,Z596,Z596⟩,⟨Z1324,Z6055,Z1324,Z1324⟩,⟨(R u35 Z2181 35),(R (R Z7089 u46 46) u110 110),(R u35 Z2181 35),(R u35 Z2181 35)⟩,Z3268⟩,⟨⟨Z732,(R (R Z4751 u8 8) u72 72),Z732,Z732⟩,⟨Z1489,(R (R Z6271 u46 46) u110 110),Z1489,Z1489⟩,⟨(R (R Z2458 u44 44) u46 46),Z7399,(R (R Z2458 u44 44) u46 46),(R (R Z2458 u44 44) u46 46)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3776,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z935,(R Z4964 u22 22),Z935,Z935⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6678,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R Z2802 u120 120)⟩,⟨⟨Z471,Z4072,Z471,Z471⟩,⟨(R Z1145 u85 85),Z5768,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1962 37),(R (R Z6926 u46 46) u110 110),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z628,Z4564,Z628,Z628⟩,⟨Z1358,Z6092,Z1358,Z1358⟩,⟨(R u108 Z2262 108),(R Z7171 u128 128),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3284⟩,⟨⟨Z760,(R (R (R Z4780 u8 8) u72 72) u120 120),Z760,Z760⟩,⟨(R Z1526 u22 22),(R (R Z6327 u46 46) u110 110),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2547,Z7465,Z2547,Z2547⟩,Z3519⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3823,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z985,Z5125,Z985,Z985⟩,⟨(R u35 (R Z1786 u33 33) 35),Z6753,(R u35 (R Z1786 u33 33) 35),(R u35 (R Z1786 u33 33) 35)⟩,Z2879⟩,⟨⟨Z508,Z4184,Z508,Z508⟩,⟨(R u119 Z1193 119),Z5958,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2048,(R (R Z6976 u46 46) u110 110),Z2048,Z2048⟩,(R u121 Z3138 121)⟩,⟨⟨Z671,(R Z4660 u120 120),Z671,Z671⟩,⟨(R u91 Z1391 91),Z6150,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2296 37),(R (R Z7242 u46 46) u110 110),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3353⟩,⟨⟨Z784,(R (R (R (R Z4809 u8 8) u22 22) u72 72) u120 120),Z784,Z784⟩,⟨Z1543,Z6384,Z1543,Z1543⟩,⟨(R u116 Z2581 116),(R Z7545 u128 128),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z829 u72 72),(R (R (R Z4845 u8 8) u72 72) u120 120),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1591 91),(R (R Z6546 u46 46) u110 110),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R u116 Z2695 116) u120 120),(R (R Z7706 u46 46) u110 110),(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3876,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1027,(R Z5431 u22 22),Z1027,Z1027⟩,⟨(R u37 Z1879 37),(R Z6828 u128 128),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2945 121)⟩,⟨⟨Z566,Z4372,Z566,Z566⟩,⟨(R (R Z1253 u72 72) u120 120),Z6034,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2126,(R (R Z7047 u46 46) u110 110),Z2126,Z2126⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨Z714,(R (R (R Z4736 u8 8) u22 22) u72 72),Z714,Z714⟩,⟨(R u91 Z1429 91),Z6223,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2427,Z7354,Z2427,Z2427⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z908 u2 2) u22 22),(R (R Z4886 u8 8) u72 72),(R (R Z908 u2 2) u22 22),(R (R Z908 u2 2) u22 22)⟩,⟨Z1640,(R Z6628 u128 128),Z1640,Z1640⟩,⟨Z2754,(R Z7811 u128 128),Z2754,Z2754⟩⟩,⟨⟨Z429,(R (R Z4020 u8 8) u72 72),Z429,Z429⟩,⟨Z1133,(R Z5471 u22 22),Z1133,Z1133⟩,⟨(R u101 Z1902 101),Z6891,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2980 121)⟩,⟨⟨Z603,(R Z4500 u120 120),Z603,Z603⟩,⟨Z1331,Z6064,Z1331,Z1331⟩,⟨(R u108 Z2203 108),Z7115,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3272⟩,⟨⟨Z740,(R (R Z4757 u8 8) u72 72),Z740,Z740⟩,⟨(R Z1498 u85 85),(R Z6290 u128 128),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u108 Z2479 108),Z7408,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3488⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3784,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u27 Z947 27),(R Z5084 u120 120),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R (R Z1733 u33 33) u38 38),Z6717,(R (R Z1733 u33 33) u38 38),(R (R Z1733 u33 33) u38 38)⟩,(R u119 Z2849 119)⟩,⟨⟨(R Z480 u2 2),Z4124,(R Z480 u2 2),(R Z480 u2 2)⟩,⟨(R u21 Z1149 21),(R Z5848 u120 120),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z1986 101),Z6935,(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R Z640 u5 5),Z4588,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1378 91),(R Z6100 u128 128),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2268 108),(R (R Z7182 u46 46) u110 110),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3319⟩,⟨⟨Z765,(R (R Z4786 u8 8) u72 72),Z765,Z765⟩,⟨Z1530,Z6339,Z1530,Z1530⟩,⟨Z2560,(R (R (R Z7478 u46 46) u110 110) u128 128),Z2560,Z2560⟩,Z3525⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3835,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z995,Z5141,Z995,Z995⟩,⟨(R u35 (R Z1791 u33 33) 35),Z6759,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,(R u57 Z2926 57)⟩,⟨⟨Z512,Z4260,Z512,Z512⟩,⟨Z1206,Z5966,Z1206,Z1206⟩,⟨(R (R Z2061 u72 72) u120 120),(R (R Z6986 u46 46) u110 110),(R (R Z2061 u72 72) u120 120),(R (R Z2061 u72 72) u120 120)⟩,(R u121 Z3149 121)⟩,⟨⟨Z676,(R Z4680 u120 120),Z676,Z676⟩,⟨(R u27 Z1396 27),Z6174,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2317 101),Z7267,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3372⟩,⟨⟨(R Z799 u8 8),(R (R Z4813 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1547,Z6454,Z1547,Z1547⟩,⟨Z2592,Z7558,Z2592,Z2592⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3666,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z840 1),(R (R Z4853 u8 8) u72 72),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u91 Z1598 91),Z6558,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R u116 Z2699 116) u120 120),(R (R Z7742 u46 46) u110 110),(R (R u116 Z2699 116) u120 120),(R (R u116 Z2699 116) u120 120)⟩⟩,⟨⟨(R Z326 u5 5),(R (R Z3976 u8 8) u72 72),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u116 Z1031 116),(R Z5441 u22 22),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1889 101),(R Z6847 u128 128),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u57 Z2950 57)⟩,⟨⟨Z577,Z4400,Z577,Z577⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6043,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2147 108),Z7071,(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3234⟩,⟨⟨(R Z721 u110 110),(R (R Z4740 u8 8) u72 72),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u21 Z1449 21),Z6238,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2432,(R (R Z7371 u46 46) u110 110),Z2432,Z2432⟩,Z3436⟩⟩,⟨⟨⟨Z88,Z3722,Z88,Z88⟩,⟨Z922,(R (R (R Z4898 u8 8) u72 72) u120 120),Z922,Z922⟩,⟨Z1649,(R (R Z6656 u46 46) u110 110),Z1649,Z1649⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R (R Z7841 u46 46) u110 110) u128 128),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4032 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1137,(R Z5713 u120 120),Z1137,Z1137⟩,⟨(R u101 Z1935 101),(R Z6900 u128 128),(R u101 Z1935 101),(R u101 Z1935 101)⟩,Z2999⟩,⟨⟨(R u108 Z607 108),Z4528,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1350,Z6072,Z1350,Z1350⟩,⟨(R u108 Z2253 108),Z7134,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3276⟩,⟨⟨Z751,(R (R Z4765 u8 8) u72 72),Z751,Z751⟩,⟨Z1504,Z6306,Z1504,Z1504⟩,⟨(R u57 Z2497 57),Z7434,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3495⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3791,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨(R u91 Z967 91),(R Z5092 u22 22),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1755,(R (R Z6725 u46 46) u110 110),Z1755,Z1755⟩,(R (R u119 Z2854 119) u120 120)⟩,⟨⟨(R Z485 u2 2),Z4144,(R Z485 u2 2),(R Z485 u2 2)⟩,⟨(R u21 Z1160 21),(R Z5871 u120 120),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1999 101),(R Z6945 u128 128),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨Z645,(R Z4608 u120 120),Z645,Z645⟩,⟨(R u91 Z1382 91),Z6122,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2273 108),(R (R Z7196 u46 46) u110 110),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3326⟩,⟨⟨Z771,(R (R Z4797 u8 8) u72 72),Z771,Z771⟩,⟨Z1534,Z6362,Z1534,Z1534⟩,⟨(R Z2564 u52 52),Z7512,(R Z2564 u52 52),(R Z2564 u52 52)⟩,Z3547⟩⟩,⟨⟨⟨Z247,Z3854,Z247,Z247⟩,⟨Z1006,Z5155,Z1006,Z1006⟩,⟨(R u35 Z1825 35),Z6776,(R u35 Z1825 35),(R u35 Z1825 35)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u27 Z528 27),Z4288,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R (R Z1222 u8 8) u22 22),Z5986,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u57 Z2070 57),(R (R Z7010 u46 46) u110 110),(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z3160⟩,⟨⟨Z683,(R Z4696 u120 120),Z683,Z683⟩,⟨(R u27 Z1401 27),Z6196,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2382,(R (R Z7280 u46 46) u110 110),Z2382,Z2382⟩,Z3378⟩,⟨⟨Z804,(R (R Z4820 u8 8) u72 72),Z804,Z804⟩,⟨Z1552,(R (R Z6471 u46 46) u110 110),Z1552,Z1552⟩,⟨(R u119 (R u116 Z2627 116) 119),Z7644,(R u119 (R u116 Z2627 116) 119),(R u119 (R u116 Z2627 116) 119)⟩,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3633,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z819,(R (R Z4829 u8 8) u72 72),Z819,Z819⟩,⟨(R u27 Z1570 27),(R (R Z6509 u46 46) u110 110),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2682 116),Z7664,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z293,Z3862,Z293,Z293⟩,⟨Z1016,Z5192,Z1016,Z1016⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6790,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u91 Z550 91),(R Z4320 u22 22),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1232,(R (R Z6006 u46 46) u110 110),Z1232,Z1232⟩,⟨(R u121 Z2093 121),(R (R Z7024 u46 46) u110 110),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R Z3181 u46 46)⟩,⟨⟨Z700,(R Z4716 u120 120),Z700,Z700⟩,⟨(R u91 Z1422 91),(R (R Z6210 u46 46) u110 110),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2394,Z7310,Z2394,Z2394⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3691,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z878 u85 85),(R (R (R Z4864 u8 8) u72 72) u120 120),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1615,Z6609,Z1615,Z1615⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R (R Z7758 u46 46) u110 110) u128 128),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z352,(R (R (R Z3992 u8 8) u22 22) u72 72),Z352,Z352⟩,⟨Z1036,(R Z5452 u22 22),Z1036,Z1036⟩,⟨(R u101 Z1894 101),(R (R Z6869 u46 46) u110 110),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2973 121)⟩,⟨⟨Z592,Z4436,Z592,Z592⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6048,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2163,(R Z7081 u128 128),Z2163,Z2163⟩,Z3265⟩,⟨⟨Z728,(R (R Z4748 u8 8) u72 72),Z728,Z728⟩,⟨Z1470,Z6262,Z1470,Z1470⟩,⟨Z2444,(R (R Z7385 u46 46) u110 110),Z2444,Z2444⟩,Z3446⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3762,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨Z932,(R (R Z4903 u8 8) u72 72),Z932,Z932⟩,⟨(R Z1657 u128 128),(R (R (R Z6669 u46 46) u110 110) u128 128),(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2798⟩,⟨⟨Z462,Z4052,Z462,Z462⟩,⟨(R Z1142 u85 85),Z5742,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1958,Z6920,Z1958,Z1958⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z612,Z4548,Z612,Z612⟩,⟨Z1355,Z6082,Z1355,Z1355⟩,⟨(R u108 Z2259 108),(R (R Z7158 u46 46) u110 110),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3281⟩,⟨⟨Z757,(R (R Z4771 u8 8) u72 72),Z757,Z757⟩,⟨(R Z1521 u22 22),Z6320,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u121 Z2532 121),(R Z7452 u128 128),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3514⟩⟩,⟨⟨⟨Z177,Z3814,Z177,Z177⟩,⟨(R u91 Z979 91),Z5116,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1762,Z6745,Z1762,Z1762⟩,Z2873⟩,⟨⟨Z504,Z4168,Z504,Z504⟩,⟨Z1182,Z5954,Z1182,Z1182⟩,⟨(R (R Z2034 u8 8) u38 38),(R Z6958 u128 128),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u121 Z3132 121)⟩,⟨⟨Z668,Z4640,Z668,Z668⟩,⟨(R u91 Z1388 91),(R (R Z6146 u46 46) u110 110),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2290 37),Z7228,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3341⟩,⟨⟨Z776,(R (R (R Z4802 u8 8) u22 22) u72 72),Z776,Z776⟩,⟨Z1540,(R (R Z6379 u46 46) u110 110),Z1540,Z1540⟩,⟨(R u116 Z2578 116),(R (R Z7540 u46 46) u110 110),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z826,(R (R Z4839 u8 8) u72 72),Z826,Z826⟩,⟨(R u91 Z1585 91),Z6538,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2689 116),Z7679,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R Z297 u72 72),Z3868,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u116 Z1022 116),Z5270,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u108 Z1862 108),(R (R Z6800 u46 46) u110 110),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u91 Z558 91),(R (R Z4356 u22 22) u120 120),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R Z1250 u72 72) u120 120),Z6018,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u121 Z2109 121),Z7038,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z708,Z4732,Z708,Z708⟩,⟨(R u91 Z1426 91),Z6216,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2411,(R (R Z7337 u46 46) u110 110),Z2411,Z2411⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z898,(R (R (R Z4872 u8 8) u72 72) u120 120),Z898,Z898⟩,⟨Z1626,Z6618,Z1626,Z1626⟩,⟨(R u119 (R u101 Z2738 101) 119),(R (R Z7805 u46 46) u110 110),(R u119 (R u101 Z2738 101) 119),(R u119 (R u101 Z2738 101) 119)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4008 u8 8) u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R Z5463 u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u101 Z1898 101),(R Z6877 u128 128),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u108 Z598 108),Z4464,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1325,Z6056,Z1325,Z1325⟩,⟨(R u35 Z2188 35),(R Z7094 u128 128),(R u35 Z2188 35),(R u35 Z2188 35)⟩,Z3269⟩,⟨⟨Z733,(R (R Z4752 u8 8) u72 72),Z733,Z733⟩,⟨(R Z1494 u85 85),(R (R Z6272 u46 46) u110 110),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u108 Z2466 108),Z7401,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3780,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z936,(R Z5051 u120 120),Z936,Z936⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6686 u128 128),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R Z2803 u120 120)⟩,⟨⟨Z472,(R Z4108 u120 120),Z472,Z472⟩,⟨(R Z1146 u85 85),(R Z5783 u120 120),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 (R u35 Z1969 35) 37),Z6927,(R u37 (R u35 Z1969 35) 37),(R u37 (R u35 Z1969 35) 37)⟩,Z3052⟩,⟨⟨Z634,Z4568,Z634,Z634⟩,⟨(R u27 Z1372 27),(R Z6097 u128 128),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2263 108),Z7177,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3285⟩,⟨⟨Z761,(R (R Z4782 u8 8) u72 72),Z761,Z761⟩,⟨Z1527,(R (R Z6328 u46 46) u110 110),Z1527,Z1527⟩,⟨Z2548,(R Z7467 u128 128),Z2548,Z2548⟩,Z3521⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3828,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z989,Z5127,Z989,Z989⟩,⟨(R u35 (R Z1787 u33 33) 35),Z6754,(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,(R (R Z2881 u52 52) u55 55)⟩,⟨⟨Z509,Z4204,Z509,Z509⟩,⟨(R u119 Z1194 119),Z5961,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R Z2058 u120 120),Z6977,(R Z2058 u120 120),(R Z2058 u120 120)⟩,(R u121 Z3142 121)⟩,⟨⟨Z672,Z4664,Z672,Z672⟩,⟨(R u91 Z1392 91),Z6158,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2299 u46 46),(R (R Z7251 u46 46) u110 110),(R Z2299 u46 46),(R Z2299 u46 46)⟩,Z3355⟩,⟨⟨Z790,(R (R (R Z4810 u8 8) u22 22) u72 72),Z790,Z790⟩,⟨Z1544,Z6390,Z1544,Z1544⟩,⟨(R u116 Z2582 116),(R (R Z7552 u46 46) u110 110),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z830,(R (R Z4847 u8 8) u72 72),Z830,Z830⟩,⟨(R u91 Z1592 91),(R (R Z6547 u46 46) u110 110),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R u116 Z2696 116) u120 120),(R (R Z7718 u46 46) u110 110),(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3880,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u116 Z1028 116),(R Z5432 u22 22),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u37 Z1880 37),(R (R Z6833 u46 46) u110 110),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u57 Z2947 57)⟩,⟨⟨Z567,Z4380,Z567,Z567⟩,⟨Z1254,Z6035,Z1254,Z1254⟩,⟨Z2137,(R Z7052 u128 128),Z2137,Z2137⟩,(R Z3209 u110 110)⟩,⟨⟨Z718,(R (R Z4737 u8 8) u72 72),Z718,Z718⟩,⟨(R u91 Z1430 91),Z6224,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2429,(R (R Z7356 u46 46) u110 110),Z2429,Z2429⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z909 u2 2) u22 22),(R (R Z4887 u8 8) u72 72),(R (R Z909 u2 2) u22 22),(R (R Z909 u2 2) u22 22)⟩,⟨Z1643,(R (R Z6653 u46 46) u110 110),Z1643,Z1643⟩,⟨Z2764,(R Z7816 u128 128),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4022 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1134,(R (R Z5490 u22 22) u120 120),Z1134,Z1134⟩,⟨(R u101 Z1904 101),Z6893,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u108 Z604 108),Z4504,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1344,Z6069,Z1344,Z1344⟩,⟨(R Z2222 u99 99),(R (R Z7122 u46 46) u110 110),(R Z2222 u99 99),(R Z2222 u99 99)⟩,Z3273⟩,⟨⟨Z742,(R (R Z4758 u8 8) u72 72),Z742,Z742⟩,⟨(R Z1499 u85 85),Z6293,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R Z2485 u110 110) u128 128),(R Z7410 u128 128),(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩,Z3489⟩⟩,⟨⟨⟨Z141,Z3786,Z141,Z141⟩,⟨(R u27 Z953 27),Z5086,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R (R (R Z1734 u2 2) u33 33) u38 38),Z6719,(R (R (R Z1734 u2 2) u33 33) u38 38),(R (R (R Z1734 u2 2) u33 33) u38 38)⟩,(R u119 Z2850 119)⟩,⟨⟨(R Z481 u2 2),Z4128,(R Z481 u2 2),(R Z481 u2 2)⟩,⟨(R u21 Z1150 21),Z5850,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u119 (R u101 Z1987 101) 119),Z6936,(R u119 (R u101 Z1987 101) 119),(R u119 (R u101 Z1987 101) 119)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨(R Z642 u5 5),Z4592,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1379 91),Z6102,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2270 108),(R Z7187 u128 128),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3321⟩,⟨⟨Z766,(R (R Z4787 u8 8) u72 72),Z766,Z766⟩,⟨Z1531,(R Z6346 u128 128),Z1531,Z1531⟩,⟨Z2561,(R Z7487 u128 128),Z2561,Z2561⟩,Z3539⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3837,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1000,(R Z5144 u120 120),Z1000,Z1000⟩,⟨Z1818,Z6765,Z1818,Z1818⟩,(R u57 Z2928 57)⟩,⟨⟨(R u27 Z515 27),Z4264,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1208,Z5970,Z1208,Z1208⟩,⟨(R (R Z2062 u72 72) u120 120),(R Z6991 u128 128),(R (R Z2062 u72 72) u120 120),(R (R Z2062 u72 72) u120 120)⟩,(R u121 Z3150 121)⟩,⟨⟨Z677,Z4684,Z677,Z677⟩,⟨(R u27 Z1397 27),Z6178,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2320 101),Z7269,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3373⟩,⟨⟨(R Z801 u8 8),(R (R Z4814 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1548,Z6464,Z1548,Z1548⟩,⟨Z2594,(R Z7560 u128 128),Z2594,Z2594⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3668,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z4855 u8 8) u72 72) u120 120),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1603,(R (R Z6605 u46 46) u110 110),Z1603,Z1603⟩,⟨Z2700,Z7743,Z2700,Z2700⟩⟩,⟨⟨Z343,(R (R Z3978 u8 8) u72 72),Z343,Z343⟩,⟨Z1032,(R Z5443 u22 22),Z1032,Z1032⟩,⟨(R u101 Z1890 101),(R (R Z6857 u46 46) u110 110),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z2951 57)⟩,⟨⟨Z579,(R Z4408 u120 120),Z579,Z579⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6044,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2152,Z7072,Z2152,Z2152⟩,(R u119 Z3251 119)⟩,⟨⟨(R Z722 u110 110),(R (R Z4741 u8 8) u72 72),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u21 Z1455 21),Z6246,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2433,Z7372,Z2433,Z2433⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3724,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z924,(R (R (R Z4899 u8 8) u72 72) u120 120),Z924,Z924⟩,⟨Z1653,(R (R Z6661 u46 46) u110 110),Z1653,Z1653⟩,(R (R Z2779 u22 22) u38 38)⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4036 u8 8) u72 72) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1138,Z5714,Z1138,Z1138⟩,⟨(R u101 Z1937 101),Z6905,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z608,Z4532,Z608,Z608⟩,⟨Z1351,(R (R Z6077 u46 46) u110 110),Z1351,Z1351⟩,⟨(R u108 Z2255 108),(R Z7136 u128 128),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3277⟩,⟨⟨Z752,(R (R Z4766 u8 8) u72 72),Z752,Z752⟩,⟨Z1507,Z6310,Z1507,Z1507⟩,⟨(R u57 Z2499 57),(R (R Z7438 u46 46) u110 110),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3496⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z3792,(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,⟨(R u91 Z970 91),(R Z5096 u22 22),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1758,(R Z6730 u128 128),Z1758,Z1758⟩,(R (R u119 Z2855 119) u120 120)⟩,⟨⟨Z492,Z4148,Z492,Z492⟩,⟨(R u21 Z1162 21),Z5878,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u119 (R u101 Z2000 101) 119),Z6947,(R u119 (R u101 Z2000 101) 119),(R u119 (R u101 Z2000 101) 119)⟩,Z3105⟩,⟨⟨Z647,Z4612,Z647,Z647⟩,⟨(R u91 Z1383 91),Z6126,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2274 108),Z7199,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3327⟩,⟨⟨Z772,(R (R Z4798 u8 8) u72 72),Z772,Z772⟩,⟨Z1535,Z6370,Z1535,Z1535⟩,⟨(R Z2567 u52 52),(R (R Z7516 u46 46) u110 110),(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3550⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z3858,(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R Z1011 u52 52),Z5176,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1831,(R Z6778 u128 128),Z1831,Z1831⟩,(R u121 Z2933 121)⟩,⟨⟨(R u27 Z531 27),(R Z4300 u120 120),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1224 u8 8) u22 22),Z5990,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u57 Z2074 57),Z7011,(R u57 Z2074 57),(R u57 Z2074 57)⟩,Z3162⟩,⟨⟨Z685,Z4700,Z685,Z685⟩,⟨(R u27 Z1402 27),Z6202,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2383,(R (R (R Z7282 u46 46) u110 110) u128 128),Z2383,Z2383⟩,Z3380⟩,⟨⟨Z806,(R (R (R Z4822 u8 8) u72 72) u120 120),Z806,Z806⟩,⟨Z1553,(R (R Z6472 u46 46) u110 110),Z1553,Z1553⟩,⟨(R u116 Z2675 116),(R (R Z7646 u46 46) u110 110),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33),Z3635,(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33),(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33)⟩,⟨Z822,(R (R Z4831 u8 8) u72 72),Z822,Z822⟩,⟨(R u27 Z1571 27),(R (R Z6510 u46 46) u110 110),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2683 116),(R (R Z7673 u46 46) u110 110),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R Z294 u72 72),Z3863,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1018,(R Z5208 u22 22),Z1018,Z1018⟩,⟨(R u108 Z1859 108),(R Z6792 u128 128),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u91 Z554 91),(R Z4324 u22 22),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1238,(R (R Z6007 u46 46) u110 110),Z1238,Z1238⟩,⟨(R u121 Z2096 121),(R (R (R Z7026 u46 46) u110 110) u128 128),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R Z3184 u46 46)⟩,⟨⟨Z702,(R Z4720 u120 120),Z702,Z702⟩,⟨(R u91 Z1423 91),(R (R Z6211 u46 46) u110 110),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2395,Z7312,Z2395,Z2395⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3694,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z883,(R (R Z4865 u8 8) u72 72),Z883,Z883⟩,⟨Z1620,Z6610,Z1620,Z1620⟩,⟨(R u119 (R u101 Z2729 101) 119),Z7760,(R u119 (R u101 Z2729 101) 119),(R u119 (R u101 Z2729 101) 119)⟩⟩,⟨⟨Z406,(R (R Z3996 u8 8) u72 72),Z406,Z406⟩,⟨(R u21 Z1053 21),(R Z5454 u22 22),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u101 Z1895 101),(R (R Z6871 u46 46) u110 110),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2974 121)⟩,⟨⟨Z593,Z4444,Z593,Z593⟩,⟨Z1307,Z6053,Z1307,Z1307⟩,⟨(R Z2168 u110 110),Z7085,(R Z2168 u110 110),(R Z2168 u110 110)⟩,Z3266⟩,⟨⟨Z729,(R (R Z4749 u8 8) u72 72),Z729,Z729⟩,⟨Z1476,(R (R Z6269 u46 46) u110 110),Z1476,Z1476⟩,⟨Z2445,(R (R (R Z7387 u46 46) u110 110) u128 128),Z2445,Z2445⟩,Z3447⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3763,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨Z933,Z4919,Z933,Z933⟩,⟨(R Z1658 u128 128),(R (R (R Z6670 u46 46) u110 110) u128 128),(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R Z2800 u120 120)⟩,⟨⟨Z463,Z4060,Z463,Z463⟩,⟨(R Z1143 u85 85),(R Z5747 u120 120),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 (R u35 Z1959 35) 37),Z6922,(R u37 (R u35 Z1959 35) 37),(R u37 (R u35 Z1959 35) 37)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z618,Z4552,Z618,Z618⟩,⟨Z1356,Z6084,Z1356,Z1356⟩,⟨(R u108 Z2260 108),(R (R Z7160 u46 46) u110 110),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3282⟩,⟨⟨Z758,(R (R Z4772 u8 8) u72 72),Z758,Z758⟩,⟨(R Z1524 u22 22),(R (R Z6325 u46 46) u110 110),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2537,(R (R Z7462 u46 46) u110 110),Z2537,Z2537⟩,Z3515⟩⟩,⟨⟨⟨Z181,Z3816,Z181,Z181⟩,⟨(R u91 Z980 91),Z5117,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1763,(R Z6747 u128 128),Z1763,Z1763⟩,Z2874⟩,⟨⟨Z506,(R Z4176 u120 120),Z506,Z506⟩,⟨(R u119 Z1183 119),Z5955,(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6972,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z3136 121)⟩,⟨⟨Z669,Z4644,Z669,Z669⟩,⟨(R u91 Z1389 91),(R (R Z6147 u46 46) u110 110),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2291 37),(R (R Z7232 u46 46) u110 110),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3351⟩,⟨⟨Z777,(R (R (R Z4803 u8 8) u22 22) u72 72),Z777,Z777⟩,⟨Z1541,(R (R Z6380 u46 46) u110 110),Z1541,Z1541⟩,⟨(R u116 Z2579 116),Z7541,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z827 u72 72),(R (R Z4842 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1586 91),Z6540,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2693 116),(R Z7681 u128 128),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z298,Z3874,Z298,Z298⟩,⟨(R u116 Z1025 116),(R Z5273 u120 120),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u116 Z1863 116),(R Z6805 u128 128),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u121 Z2943 121)⟩,⟨⟨Z560,(R Z4360 u22 22),Z560,Z560⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z6026 u128 128),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2112,Z7043,Z2112,Z2112⟩,(R Z3206 u128 128)⟩,⟨⟨Z709,(R (R Z4733 u8 8) u72 72),Z709,Z709⟩,⟨(R u91 Z1427 91),Z6221,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2414,Z7343,Z2414,Z2414⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3712,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z904 u2 2) u22 22),(R (R (R Z4879 u8 8) u72 72) u120 120),(R (R Z904 u2 2) u22 22),(R (R Z904 u2 2) u22 22)⟩,⟨Z1634,Z6620,Z1634,Z1634⟩,⟨(R u119 (R u101 Z2740 101) 119),(R (R (R Z7807 u46 46) u110 110) u128 128),(R u119 (R u101 Z2740 101) 119),(R u119 (R u101 Z2740 101) 119)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z4012 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R Z5465 u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u101 Z1899 101),(R Z6882 u128 128),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u108 Z600 108),Z4468,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1329,Z6060,Z1329,Z1329⟩,⟨(R Z2193 u44 44),Z7108,(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3270⟩,⟨⟨Z734,(R (R (R Z4753 u8 8) u22 22) u72 72),Z734,Z734⟩,⟨(R Z1495 u85 85),Z6274,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u108 Z2468 108),Z7403,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3782,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u27 Z941 27),(R Z5052 u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1712,(R Z6706 u128 128),Z1712,Z1712⟩,(R Z2805 u120 120)⟩,⟨⟨Z475,Z4112,Z475,Z475⟩,⟨Z1147,(R Z5785 u120 120),Z1147,Z1147⟩,⟨(R u37 (R u35 Z1971 35) 37),Z6932,(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨Z637,(R Z4576 u120 120),Z637,Z637⟩,⟨(R u27 Z1374 27),(R Z6098 u128 128),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2265 108),Z7178,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3290⟩,⟨⟨Z763,(R (R (R Z4784 u8 8) u22 22) u72 72),Z763,Z763⟩,⟨Z1528,Z6337,Z1528,Z1528⟩,⟨Z2551,(R (R Z7474 u46 46) u110 110),Z2551,Z2551⟩,Z3522⟩⟩,⟨⟨⟨Z191,Z3830,Z191,Z191⟩,⟨Z990,Z5136,Z990,Z990⟩,⟨(R u35 (R Z1788 u33 33) 35),Z6756,(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,(R u57 Z2916 57)⟩,⟨⟨Z510,(R Z4240 u120 120),Z510,Z510⟩,⟨(R Z1195 u85 85),Z5962,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2059 u72 72),Z6979,(R Z2059 u72 72),(R Z2059 u72 72)⟩,(R u121 Z3143 121)⟩,⟨⟨Z673,Z4668,Z673,Z673⟩,⟨(R u91 Z1393 91),(R Z6166 u128 128),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2313 101),(R Z7256 u128 128),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3357⟩,⟨⟨Z796,(R (R (R Z4811 u8 8) u22 22) u72 72),Z796,Z796⟩,⟨Z1545,(R Z6397 u128 128),Z1545,Z1545⟩,⟨(R u116 Z2583 116),(R (R Z7554 u46 46) u110 110),(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3663,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z833 1),(R (R Z4849 u8 8) u72 72),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u91 Z1596 91),(R (R Z6548 u46 46) u110 110),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2697 116),(R (R Z7720 u46 46) u110 110),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3881,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1029,(R Z5436 u22 22),Z1029,Z1029⟩,⟨(R u37 Z1885 37),(R (R Z6842 u46 46) u110 110),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2948 57)⟩,⟨⟨Z570,Z4388,Z570,Z570⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6036,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2140 u44 44) u46 46),(R (R Z7062 u46 46) u110 110),(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,(R (R Z3210 u110 110) u128 128)⟩,⟨⟨(R Z719 u110 110),(R (R Z4738 u8 8) u72 72),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1446,(R Z6230 u128 128),Z1446,Z1446⟩,⟨Z2430,Z7359,Z2430,Z2430⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z914,(R (R Z4888 u8 8) u72 72),Z914,Z914⟩,⟨Z1644,(R (R Z6654 u46 46) u110 110),Z1644,Z1644⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7834 u46 46) u110 110),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4024 u8 8) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1135,(R Z5492 u22 22),Z1135,Z1135⟩,⟨(R u101 Z1932 101),(R (R Z6895 u46 46) u110 110),(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u121 Z2982 121)⟩,⟨⟨Z605,Z4512,Z605,Z605⟩,⟨Z1345,Z6070,Z1345,Z1345⟩,⟨(R u108 Z2251 108),Z7129,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3274⟩,⟨⟨Z744,(R (R Z4761 u8 8) u72 72),Z744,Z744⟩,⟨Z1500,Z6294,Z1500,Z1500⟩,⟨(R u57 Z2490 57),Z7426,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3491⟩⟩,⟨⟨⟨Z149,Z3787,Z149,Z149⟩,⟨(R u27 Z954 27),(R Z5088 u22 22),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u38 38),Z6721,(R (R (R Z1735 u2 2) u33 33) u38 38),(R (R (R Z1735 u2 2) u33 33) u38 38)⟩,(R u119 Z2852 119)⟩,⟨⟨(R Z483 u2 2),(R Z4132 u22 22),(R Z483 u2 2),(R Z483 u2 2)⟩,⟨(R u21 Z1151 21),(R Z5869 u120 120),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1988 101),Z6938,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨(R Z643 u5 5),Z4596,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1380 91),Z6110,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2271 108),Z7192,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3322⟩,⟨⟨Z768,(R (R Z4788 u8 8) u72 72),Z768,Z768⟩,⟨Z1532,(R Z6348 u128 128),Z1532,Z1532⟩,⟨(R Z2562 u52 52),(R (R Z7506 u46 46) u110 110),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3545⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3840,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1001,Z5146,Z1001,Z1001⟩,⟨(R u35 Z1819 35),Z6771,(R u35 Z1819 35),(R u35 Z1819 35)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u27 Z518 27),Z4272,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1210,Z5974,Z1210,Z1210⟩,⟨(R (R Z2063 u72 72) u120 120),(R (R Z6995 u46 46) u110 110),(R (R Z2063 u72 72) u120 120),(R (R Z2063 u72 72) u120 120)⟩,Z3155⟩,⟨⟨Z679,Z4688,Z679,Z679⟩,⟨(R u27 Z1398 27),Z6186,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2322 101),(R Z7271 u128 128),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3375⟩,⟨⟨(R Z802 u8 8),(R (R Z4815 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1549,(R (R Z6469 u46 46) u110 110),Z1549,Z1549⟩,⟨(R (R Z2616 u52 52) u55 55),Z7633,(R (R Z2616 u52 52) u55 55),(R (R Z2616 u52 52) u55 55)⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3670,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z4856 u8 8) u72 72),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1606,(R (R Z6606 u46 46) u110 110),Z1606,Z1606⟩,⟨(R u37 Z2708 37),Z7745,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z3980 u8 8) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u116 Z1033 116),(R Z5444 u22 22),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1891 101),Z6858,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2953 57)⟩,⟨⟨Z582,Z4412,Z582,Z582⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6045,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2157 108),Z7074,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u119 Z3252 119)⟩,⟨⟨(R Z723 u110 110),(R (R Z4742 u8 8) u72 72),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u21 Z1456 21),Z6250,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2434,Z7374,Z2434,Z2434⟩,Z3441⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3739,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨Z926,(R (R (R Z4900 u8 8) u72 72) u120 120),Z926,Z926⟩,⟨(R Z1654 u128 128),(R (R Z6662 u46 46) u110 110),(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2784⟩,⟨⟨Z455,(R (R Z4040 u8 8) u72 72),Z455,Z455⟩,⟨Z1139,(R Z5734 u120 120),Z1139,Z1139⟩,⟨(R u101 Z1938 101),Z6907,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u108 Z609 108),Z4536,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1352,(R (R Z6078 u46 46) u110 110),Z1352,Z1352⟩,⟨(R u108 Z2256 108),(R (R Z7146 u46 46) u110 110),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3278⟩,⟨⟨Z753,(R (R Z4767 u8 8) u72 72),Z753,Z753⟩,⟨Z1513,Z6317,Z1513,Z1513⟩,⟨(R u121 Z2516 121),Z7445,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3508⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z3810,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,⟨(R u91 Z971 91),(R (R Z5098 u22 22) u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1759,Z6738,Z1759,Z1759⟩,(R (R u119 Z2856 119) u120 120)⟩,⟨⟨Z497,Z4156,Z497,Z497⟩,⟨(R Z1173 u55 55),Z5943,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2011,Z6949,Z2011,Z2011⟩,(R u57 Z3111 57)⟩,⟨⟨Z648,Z4616,Z648,Z648⟩,⟨(R u91 Z1384 91),Z6130,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2275 108),Z7205,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3331⟩,⟨⟨Z773,(R (R (R Z4799 u8 8) u22 22) u72 72),Z773,Z773⟩,⟨Z1537,Z6372,Z1537,Z1537⟩,⟨(R u116 Z2568 116),Z7523,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3563⟩⟩,⟨⟨⟨(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38),Z3859,(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38)⟩,⟨(R Z1013 u52 52),(R Z5179 u120 120),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u108 Z1855 108),Z6783,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u121 Z2934 121)⟩,⟨⟨Z534,Z4304,Z534,Z534⟩,⟨(R (R Z1225 u8 8) u22 22),Z5998,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u57 Z2076 57),Z7013,(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z3167⟩,⟨⟨Z688,Z4704,Z688,Z688⟩,⟨(R u27 Z1403 27),Z6203,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2386,Z7297,Z2386,Z2386⟩,Z3382⟩,⟨⟨Z807,(R (R Z4826 u8 8) u72 72),Z807,Z807⟩,⟨(R u27 Z1554 27),Z6474,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2676 116),Z7647,(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34345 ok34345)
