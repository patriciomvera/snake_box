import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s28201 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195245) (lf 57349) (lf 57349)) (node (lf 97318121824421) (lf 756691608480841758) (lf 97318121824421) (lf 97318121824421)) (node (lf 1925315) (lf 138553498501216) (lf 1925315) (lf 1925315)) (node (lf 1144045712428351662) (lf 130852219371546) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 110511187370117) (lf 1134990678310223896) (lf 110511187370117) (lf 110511187370117)) (node (lf 1369129474381430828) (lf 1144030863249358932) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 15101255881) (lf 891811143516471332) (lf 15101255881) (lf 15101255881)) (node (lf 17114816731) (lf 13288210502) (lf 17114816731) (lf 17114816731))) (node (node (lf 204823) (lf 11678081070) (lf 204823) (lf 204823)) (node (lf 16711622809) (lf 8486403079600620503068) (lf 16711622809) (lf 16711622809)) (node (lf 1826911) (lf 6936714436824497684488) (lf 1826911) (lf 1826911)) (lf 70926889394241)) (node (node (lf 122058542669974) (lf 1135023667417153620) (lf 122058542669974) (lf 122058542669974)) (node (lf 17114325151) (lf 900818886352863276) (lf 17114325151) (lf 17114325151)) (node (lf 6912794663) (lf 130851279847436) (lf 6912794663) (lf 6912794663)) (lf 3162411))) (node (node (node (lf 1204359) (lf 3408249) (lf 1204359) (lf 1204359)) (node (lf 7181131823) (lf 954855489643642920) (lf 7181131823) (lf 7181131823)) (node (lf 5302181903) (lf 9127223304) (lf 5302181903) (lf 5302181903)) (node (lf 1859795) (lf 792723699739787300) (lf 1859795) (lf 1859795))) (node (node (lf 147337511141389) (lf 1026906486276390940) (lf 147337511141389) (lf 147337511141389)) (node (lf 1482931) (lf 1144050654458658936) (lf 1482931) (lf 1482931)) (node (lf 1117015867253227720) (lf 2023504) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 114852675792889672658288700) (lf 130856782774366) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8043492070650799079562) (lf 1116999922052169780) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35738222026781) (lf 138548935098396) (lf 35738222026781) (lf 35738222026781)) (node (lf 122609976598687) (lf 8191246156226359771144) (lf 122609976598687) (lf 122609976598687)) (lf 1157564759124213952)) (node (node (lf 303139) (lf 1135030260728823904) (lf 303139) (lf 303139)) (node (lf 141300197728433) (lf 15033172012) (lf 141300197728433) (lf 141300197728433)) (node (lf 6778593321) (lf 10334978062) (lf 6778593321) (lf 6778593321)) (lf 3359031))) (node (node (node (lf 303109) (lf 83572548526104) (lf 303109) (lf 303109)) (node (lf 33538393350181) (lf 1179692) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698586323) (lf 891811141905858572) (lf 14698586323) (lf 14698586323)) (node (lf 16980549861) (lf 1062939679261327396) (lf 16980549861) (lf 16980549861))) (node (node (lf 11812348044) (lf 954849991749959710) (lf 11812348044) (lf 11812348044)) (node (lf 1515699) (lf 8412471988117571960860) (lf 1515699) (lf 1515699)) (node (lf 16846135515) (lf 1112511167039520838) (lf 16846135515) (lf 16846135515)) (node (lf 139104127525053) (lf 1071986461069115472) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 761885) (lf 963877535526600768) (lf 761885) (lf 761885)) (node (lf 95507501207548606221221916) (lf 8264979101420431556638) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 6510321745) (lf 891789696731037708) (lf 6510321745) (lf 6510321745)) (lf 3195149)) (node (node (lf 125905424130211) (lf 1135033563021803622) (lf 125905424130211) (lf 125905424130211)) (node (lf 98531217821735768159698950) (lf 9298023803242437673012) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846282987) (lf 13288128526) (lf 16846282987) (lf 16846282987)) (lf 3162443))) (node (node (node (lf 13356032135) (lf 83572212203544) (lf 13356032135) (lf 13356032135)) (node (lf 3154436111) (lf 954865385248292922) (lf 3154436111) (lf 3154436111)) (node (lf 12618104422856248672278) (lf 417806) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710259515448) (lf 990888681219424304) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10182981059645553180676) (lf 1134999474403246120) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 3825639465) (lf 95667980976156) (lf 3825639465) (lf 3825639465)) (node (lf 12839492374438441861204) (lf 891787497707782152) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 140204578824415)) (node (node (lf 120958896808076) (lf 13422911560) (lf 120958896808076) (lf 120958896808076)) (node (lf 1135012671898681500) (lf 109962437656616) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 1876069) (lf 8191093036038052151308) (lf 1876069) (lf 1876069)) (lf 3244315)) (node (node (lf 11745435815) (lf 711654512695427100) (lf 11745435815) (lf 11745435815)) (node (lf 13490503816) (lf 139650862661696) (lf 13490503816) (lf 13490503816)) (node (lf 1957999) (lf 96767358402586) (lf 1957999) (lf 1957999)) (lf 3391835)))) (node (node (node (node (lf 286727) (lf 3162479) (lf 286727) (lf 286727)) (node (lf 97318121808009) (lf 900806796556959774) (lf 97318121808009) (lf 97318121808009)) (node (lf 8634058124478226382986) (lf 136354743648356) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1007699) (lf 990876586591518746) (lf 1007699) (lf 1007699))) (node (node (lf 110512261243017) (lf 878294296783290396) (lf 110512261243017) (lf 110512261243017)) (node (lf 106114751783057) (lf 1026943870007279712) (lf 106114751783057) (lf 106114751783057)) (node (lf 14430052505) (lf 12013928496) (lf 14430052505) (lf 14430052505)) (node (lf 9372081034554964132026) (lf 130855172161606) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 12416393353) (lf 864790093830291508) (lf 12416393353) (lf 12416393353)) (node (lf 94905178124558541550665754) (lf 9298113862040845713436) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364451359) (lf 96766150443016) (lf 69825364451359) (lf 69825364451359)) (lf 141304359002361)) (node (node (lf 6509813789) (lf 1008923977362178134) (lf 6509813789) (lf 6509813789)) (node (lf 4362575921) (lf 900822184887795756) (lf 4362575921) (lf 4362575921)) (node (lf 1108016365720846502) (lf 990868890010124300) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3309867))) (node (node (node (lf 1335435) (lf 3187075) (lf 1335435) (lf 1335435)) (node (lf 1342130966965354530) (lf 11275468840) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14966972615) (lf 891811141637423112) (lf 14966972615) (lf 14966972615)) (node (lf 2007157) (lf 108862657576996) (lf 2007157) (lf 2007157))) (node (node (lf 7526974222789667537028) (lf 1116978478823964700) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1482805) (lf 711654505984540700) (lf 1482805) (lf 1482805)) (node (lf 1117015867118911640) (lf 16577708126) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 139105067180253) (lf 140753461313646) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1286173) (lf 1144021519816441908) (lf 1286173) (lf 1286173)) (node (lf 68723570860085) (lf 92369580261406) (lf 68723570860085) (lf 68723570860085)) (node (lf 9371954918371161194654) (lf 1071931485487497224) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3195139)) (node (node (lf 1017911383462019235) (lf 1035953271707844708) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1153027620231151800) (lf 15435874348) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925227) (lf 1062934181702746126) (lf 1925227) (lf 1925227)) (lf 3359035))) (node (node (node (lf 1105927) (lf 86871082819614) (lf 1105927) (lf 1105927)) (node (lf 59927477755949) (lf 837765197866680366) (lf 59927477755949) (lf 59927477755949)) (node (lf 14698569875) (lf 990890333708189708) (lf 14698569875) (lf 14698569875)) (node (lf 16443547829) (lf 8781650068370359042084) (lf 16443547829) (lf 16443547829))) (node (node (lf 221203) (lf 1144001176099864606) (lf 221203) (lf 221203)) (node (lf 2023609) (lf 783712100156801052) (lf 2023609) (lf 2023609)) (node (lf 14967070875) (lf 1062971569863491678) (lf 14967070875) (lf 14967070875)) (lf 9445872513899808129212)) (node (node (lf 4093878285) (lf 1035935129564659776) (lf 4093878285) (lf 4093878285)) (node (lf 139101174472891) (lf 138549069316126) (lf 139101174472891) (lf 139101174472891)) (node (lf 141302345490653) (lf 6493947545257412608012) (lf 141302345490653) (lf 141302345490653)) (lf 3326221)) (node (node (lf 125906229436549) (lf 16912572540) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023109831) (lf 9298023806540972556346) (lf 127008023109831) (lf 127008023109831)) (node (lf 1639370194860933164) (lf 15838576654) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3342667))) (node (node (node (lf 9740205143286557491204) (lf 878304192119652376) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 131404458762415) (lf 1135009370343440442) (lf 131404458762415) (lf 131404458762415)) (node (lf 14430134471) (lf 122057803939854) (lf 14430134471) (lf 14430134471)) (node (lf 1153058410315284664) (lf 8191345257408394657840) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5838725143) (lf 107214463729708) (lf 5838725143) (lf 5838725143)) (node (lf 8120705081) (lf 6862999529118679597084) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218715) (lf 1071931485486956552) (lf 139103322218715) (lf 139103322218715)) (lf 9445881521099734106302)) (node (node (lf 4228112411) (lf 1135017070347386952) (lf 4228112411) (lf 4228112411)) (node (lf 4228341791) (lf 8486529186987256873000) (lf 4228341791) (lf 4228341791)) (node (lf 130307497681061) (lf 8117360102938608271372) (lf 130307497681061) (lf 130307497681061)) (lf 3440927)) (node (node (lf 11745419399) (lf 810733704497758236) (lf 11745419399) (lf 11745419399)) (node (lf 876635) (lf 125357748158536) (lf 876635) (lf 876635)) (node (lf 13503516619794991923246) (lf 8707655920994969059354) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3277149)))) (node (node (node (node (lf 548899) (lf 3342703) (lf 548899) (lf 548899)) (node (lf 828759099802173604) (lf 10604380190) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 129757137707148) (lf 138555109113976) (lf 129757137707148) (lf 129757137707148)) (node (lf 2007267) (lf 1153006175592775706) (lf 2007267) (lf 2007267))) (node (node (lf 7379454317793297612932) (lf 878304192388087836) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318457376912) (lf 1144037460319125600) (lf 97318457376912) (lf 97318457376912)) (node (lf 15101239449) (lf 999902483382517820) (lf 15101239449) (lf 15101239449)) (node (lf 68727731888189) (lf 15838576720) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 10404224882845128286226) (lf 963869285632622644) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 855787295844221082) (lf 123155772080156) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105785658228184424395685918) (lf 108860778528776) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304358969537)) (node (node (lf 4362313753) (lf 1026943869671735392) (lf 4362313753) (lf 4362313753)) (node (lf 8657575993) (lf 900825483422728236) (lf 8657575993) (lf 8657575993)) (node (lf 8121016421) (lf 1152998479011381260) (lf 8121016421) (lf 8121016421)) (lf 3211569))) (node (node (node (lf 1597603) (lf 3416479) (lf 1597603) (lf 1597603)) (node (lf 3288702989) (lf 98965710602284) (lf 3288702989) (lf 3288702989)) (node (lf 1513262256791076936) (lf 1153019920025387016) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 7852564565) (lf 129753378816036) (lf 7852564565) (lf 7852564565))) (node (node (lf 1215997190170861574) (lf 1144000076588236828) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 103916265447589) (lf 86871887822876) (lf 103916265447589) (lf 103916265447589)) (node (lf 8255152219) (lf 16577839214) (lf 8255152219) (lf 8255152219)) (node (lf 141304224719069) (lf 9445723866517553774662) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6241361947) (lf 12483387450) (lf 6241361947) (lf 6241361947)) (node (lf 35738221977645) (lf 864777994169057310) (lf 35738221977645) (lf 35738221977645)) (node (lf 1843297) (lf 8781713103371979554824) (lf 1843297) (lf 1843297)) (lf 3547567)) (node (node (lf 55528894308389) (lf 1135032459752079460) (lf 55528894308389) (lf 55528894308389)) (node (lf 581699) (lf 1144050653250650156) (lf 581699) (lf 581699)) (node (lf 893035) (lf 990882084149297166) (lf 893035) (lf 893035)) (lf 3350935))) (node (node (node (lf 4764803079) (lf 109960827592776) (lf 4764803079) (lf 4764803079)) (node (lf 59926403915789) (lf 1144009972528431150) (lf 59926403915789) (lf 59926403915789)) (node (lf 7852499029) (lf 999897532962947084) (lf 7852499029) (lf 7852499029)) (node (lf 974951) (lf 120958090969136) (lf 974951) (lf 974951))) (node (node (lf 945853788618670227) (lf 878304193193394216) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1564839) (lf 900805692213264412) (lf 1564839) (lf 1564839)) (node (lf 1810525) (lf 7305541231908302716936) (lf 1810525) (lf 1810525)) (lf 70927023726687)) (node (node (lf 121506572230797) (lf 1135012668542779456) (lf 121506572230797) (lf 121506572230797)) (node (lf 139101174472885) (lf 98967321215016) (lf 139101174472885) (lf 139101174472885)) (node (lf 1859683) (lf 693631313797922828) (lf 1859683) (lf 1859683)) (lf 3260687)) (node (node (lf 8412526037914533249156) (lf 1135043458626453624) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466154191170060422) (lf 136351925076026) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104127639781) (lf 999907975236206606) (lf 139104127639781) (lf 139104127639781)) (lf 3260753))) (node (node (node (lf 84122371432583) (lf 954846693215076376) (lf 84122371432583) (lf 84122371432583)) (node (lf 130854635831471) (lf 1008916277358231624) (lf 130854635831471) (lf 130854635831471)) (node (lf 14430036119) (lf 12013748250) (lf 14430036119) (lf 14430036119)) (node (lf 8389615707) (lf 108864268189756) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429659287) (lf 109964249595948) (lf 14429659287) (lf 14429659287)) (node (lf 12416622761) (lf 8264979100320919928860) (lf 12416622761) (lf 12416622761)) (node (lf 139103322218653) (lf 7305604282303086018568) (lf 139103322218653) (lf 139103322218653)) (lf 70927023841401)) (node (node (lf 6375596047) (lf 1008922874092453972) (lf 6375596047) (lf 6375596047)) (node (lf 12953575599) (lf 9150620980841263448104) (lf 12953575599) (lf 12953575599)) (node (lf 134155788370084) (lf 7305757406889440149516) (lf 134155788370084) (lf 134155788370084)) (lf 3293473)) (node (node (lf 1384489) (lf 954848892573876252) (lf 1384489) (lf 1384489)) (node (lf 1794253) (lf 136352864600136) (lf 1794253) (lf 1794253)) (node (lf 140203773485231) (lf 8117414153830718210074) (lf 140203773485231) (lf 140203773485231)) (lf 3211615)))) (node (node (node (node (lf 1204357) (lf 3539315) (lf 1204357) (lf 1204357)) (node (lf 3959808045) (lf 92368640770088) (lf 3959808045) (lf 3959808045)) (node (lf 7449747535) (lf 74770213355528) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 9445732849527552720922) (lf 2023603) (lf 2023603))) (node (node (lf 1269899) (lf 954848892238331932) (lf 1269899) (lf 1269899)) (node (lf 434227) (lf 16644178040) (lf 434227) (lf 434227)) (node (lf 16711950537) (lf 16577511494) (lf 16711950537) (lf 16711950537)) (node (lf 68727329366109) (lf 129757136912476) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10404369013426501148690) (lf 1026927929504596020) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1126004372998078618) (lf 9150611967044938924060) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025097375) (lf 129751499767816) (lf 123710025097375) (lf 123710025097375)) (lf 141304224555201)) (node (node (lf 1297089471254331416) (lf 15033524320) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 141300197744829) (lf 13422362668) (lf 141300197744829) (lf 141300197744829)) (node (lf 8121016361) (lf 8707863078881247084556) (lf 8121016361) (lf 8121016361)) (lf 3326257))) (node (node (node (lf 73733) (lf 3383707) (lf 73733) (lf 73733)) (node (lf 7315234853) (lf 116557896908844) (lf 7315234853) (lf 7315234853)) (node (lf 184724396580936) (lf 806234502648332300) (lf 184724396580936) (lf 184724396580936)) (node (lf 16980582645) (lf 8191246171619522560036) (lf 16980582645) (lf 16980582645))) (node (node (lf 9961593105864873598982) (lf 837756396606275614) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1098981675520925874) (lf 6862945485923151052828) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8255135771) (lf 135802974240838) (lf 8255135771) (lf 8255135771)) (node (lf 141304224522429) (lf 1071977664975962192) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 33537051025421) (lf 900825487919087680) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311917) (lf 10603560990) (lf 68723839311917) (lf 68723839311917)) (node (lf 70925010329681) (lf 738667307118739468) (lf 70925010329681) (lf 70925010329681)) (lf 3227913)) (node (node (lf 88255274378863047984037892) (lf 15436177510) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 138550143057966) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 1062946276330831886) (lf 16040960235) (lf 16040960235)) (lf 3211591))) (node (node (node (lf 10134560903) (lf 1597584) (lf 10134560903) (lf 10134560903)) (node (lf 4228259887) (lf 12080775220) (lf 4228259887) (lf 4228259887)) (node (lf 134155184283858) (lf 1153057303689166860) (lf 134155184283858) (lf 134155184283858)) (node (lf 2023655) (lf 140749300564016) (lf 2023655) (lf 2023655))) (node (node (lf 5704687645) (lf 1026927928699289640) (lf 5704687645) (lf 5704687645)) (node (lf 2023591) (lf 10469343260) (lf 2023591) (lf 2023591)) (node (lf 68725987057749) (lf 693629111150690312) (lf 68725987057749) (lf 68725987057749)) (lf 141304358985951)) (node (node (lf 120956816408716) (lf 954873081494143048) (lf 120956816408716) (lf 120956816408716)) (node (lf 1135012671898730676) (lf 9150449844055423057960) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 15772475619) (lf 9445426597056309575692) (lf 15772475619) (lf 15772475619)) (lf 3195157)) (node (node (lf 3154452519) (lf 702645114417414168) (lf 3154452519) (lf 3154452519)) (node (lf 44535120453641) (lf 123158187999296) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307833233612) (lf 7305649328194964455450) (lf 130307833233612) (lf 130307833233612)) (lf 3359063))) (node (node (node (lf 110511187370119) (lf 1026904287253135384) (lf 110511187370119) (lf 110511187370119)) (node (lf 26941189365801) (lf 1135017066924834888) (lf 26941189365801) (lf 26941189365801)) (node (lf 9076798001593970114710) (lf 1062947928685772826) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114833147) (lf 129754989428796) (lf 17114833147) (lf 17114833147))) (node (node (lf 14429708439) (lf 548908) (lf 14429708439) (lf 14429708439)) (node (lf 12953526425) (lf 9371783744745506291740) (lf 12953526425) (lf 12953526425)) (node (lf 9298167940976811344028) (lf 8707556831907562078216) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 70927023808577)) (node (node (lf 104464276209814) (lf 14228217940) (lf 104464276209814) (lf 104464276209814)) (node (lf 12819325087) (lf 864786790262095916) (lf 12819325087) (lf 12819325087)) (node (lf 7449927779) (lf 9395896332) (lf 7449927779) (lf 7449927779)) (lf 3227941)) (node (node (lf 2751766537) (lf 10470162460) (lf 2751766537) (lf 2751766537)) (node (lf 1794255) (lf 136353669906516) (lf 1794255) (lf 1794255)) (node (lf 1144045712696983758) (lf 10335420442) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3342687))))) (node (node (node (node (node (lf 155653) (lf 3260781) (lf 155653) (lf 155653)) (node (lf 92919941079177) (lf 86871082631198) (lf 92919941079177) (lf 92919941079177)) (node (lf 1925339) (lf 139653010145376) (lf 1925339) (lf 1925339)) (node (lf 9372022478413690945710) (lf 140747824168986) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 92919001391241) (lf 1134990677303123992) (lf 92919001391241) (lf 92919001391241)) (node (lf 1369129474381414440) (lf 1008923973939626070) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16711950551) (lf 98417297195044) (lf 16711950551) (lf 16711950551)) (node (lf 17114816699) (lf 120959567364166) (lf 17114816699) (lf 17114816699))) (node (node (lf 204809) (lf 13087653934) (lf 204809) (lf 204809)) (node (lf 9150449853405299277976) (lf 109961632350236) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 69825498701911) (lf 90169080578056) (lf 69825498701911) (lf 69825498701911)) (lf 70926620958785)) (node (node (lf 999903581552459926) (lf 1144030862913814612) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581121) (lf 12080021548) (lf 1581121) (lf 1581121)) (node (lf 131407143526599) (lf 140746884644876) (lf 131407143526599) (lf 131407143526599)) (lf 3195179))) (node (node (node (lf 1335431) (lf 3424633) (lf 1335431) (lf 1335431)) (node (lf 1342104577880981538) (lf 963862688898400296) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 7449862223) (lf 12013600776) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 103365099356196) (lf 1859763) (lf 1859763))) (node (node (lf 1206988891270258692) (lf 1026927927893983260) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1532083) (lf 85772107743256) (lf 1532083) (lf 1532083)) (node (lf 1008923978503880856) (lf 14764703795) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 141304224768237) (lf 140752387571806) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 8043618172539944263818) (lf 1135006071473012788) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723839311931) (lf 9298275991627431346204) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202699579551) (lf 990866690986868744) (lf 140202699579551) (lf 140202699579551)) (lf 1157564758855778496)) (node (node (lf 811043) (lf 1135030264486920288) (lf 811043) (lf 811043)) (node (lf 141300197695665) (lf 1135030259721961516) (lf 141300197695665) (lf 141300197695665)) (node (lf 8120770601) (lf 891797393312530446) (lf 8120770601) (lf 8120770601)) (lf 3408183))) (node (node (node (lf 9463472261) (lf 85771571781660) (lf 9463472261) (lf 9463472261)) (node (lf 26941055082509) (lf 136349106503724) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 98415686582284) (lf 14295916691) (lf 14295916691)) (node (lf 16980549845) (lf 1071946878650286116) (lf 16980549845) (lf 16980549845))) (node (node (lf 11812348040) (lf 954870333990141982) (lf 11812348040) (lf 11812348040)) (node (lf 1564857) (lf 8486258964412544385052) (lf 1564857) (lf 1564857)) (node (lf 14832853147) (lf 1071965574978715718) (lf 14832853147) (lf 14832853147)) (node (lf 9445872513900345131228) (lf 8781650099156684619868) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 4093878285) (lf 1008911878976176192) (lf 4093878285) (lf 4093878285)) (node (lf 95509714830349899516968988) (lf 109961766567966) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8657838173) (lf 76971182768140) (lf 8657838173) (lf 8657838173)) (lf 3244301)) (node (node (lf 125906229436579) (lf 1144040762276560998) (lf 125906229436579) (lf 125906229436579)) (node (lf 118211393167559) (lf 8265042163909842763828) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941613) (lf 655374) (lf 1941613) (lf 1941613)) (lf 3195211))) (node (node (node (lf 891803995751907463) (lf 107212584615960) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 7449468943) (lf 1008908580776837178) (lf 7449468943) (lf 7449468943)) (node (lf 12618104419007622332438) (lf 1466382) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17249018101) (lf 999895880608383024) (lf 17249018101) (lf 17249018101))) (node (node (lf 1237015) (lf 1135014319756378152) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 9150368772665060474908) (lf 3825639449) (lf 3825639449)) (node (lf 12839366271999406669852) (lf 74772159512584) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 140204578824383)) (node (node (lf 1302559) (lf 13423370312) (lf 1302559) (lf 1302559)) (node (lf 4362592315) (lf 9150485872852442087464) (lf 4362592315) (lf 4362592315)) (node (lf 7315693667) (lf 96766418878476) (lf 7315693667) (lf 7315693667)) (lf 3277083)) (node (node (lf 15503532199) (lf 756690508969213980) (lf 15503532199) (lf 15503532199)) (node (lf 745551) (lf 116561655005256) (lf 745551) (lf 745551)) (node (lf 69826438324271) (lf 7305703371390492999706) (lf 69826438324271) (lf 69826438324271)) (lf 3178845)))) (node (node (node (node (lf 548871) (lf 3211631) (lf 548871) (lf 548871)) (node (lf 101716168319113) (lf 963857191340261406) (lf 101716168319113) (lf 101716168319113)) (node (lf 15906611405) (lf 136354877866086) (lf 15906611405) (lf 15906611405)) (node (lf 111830139851395718072385586) (lf 999883785980477466) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6198790635083801870468) (lf 85771235459100) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 106114751733905) (lf 15033565280) (lf 106114751733905) (lf 106114751733905)) (node (lf 16711868569) (lf 12617932860) (lf 16711868569) (lf 16711868569)) (node (lf 2072701) (lf 140750776959046) (lf 2072701) (lf 2072701))) (node (node (lf 101165338640520) (lf 878307492533633076) (lf 101165338640520) (lf 101165338640520)) (node (lf 105016045559963) (lf 8265105201110486532124) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364418591) (lf 792708306576998408) (lf 69825364418591) (lf 69825364418591)) (lf 141304359002337)) (node (node (lf 4362330137) (lf 1035945575126450262) (lf 4362330137) (lf 4362330137)) (node (lf 70922862567473) (lf 12482723884) (lf 70922862567473) (lf 70922862567473)) (node (lf 1108012517094375590) (lf 999876089399083020) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3326251))) (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (node (lf 1342130966965370914) (lf 1134999474738790440) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 16040714439) (lf 990890333439754248) (lf 16040714439) (lf 16040714439)) (node (lf 8389599349) (lf 11006509092) (lf 8389599349) (lf 8389599349))) (node (node (lf 918813498284261508) (lf 1116999920441557020) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4094107701) (lf 6862900449926877265948) (lf 4094107701) (lf 4094107701)) (node (lf 1794139) (lf 15839158380) (lf 1794139) (lf 1794139)) (node (lf 139105067180221) (lf 1062958370958999622) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 237595) (lf 878307492936286266) (lf 237595) (lf 237595)) (node (lf 33539064438813) (lf 783713199668428830) (lf 33539064438813) (lf 33539064438813)) (node (lf 9371954918371161129118) (lf 9445723832432693313544) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3227907)) (node (node (lf 1351717) (lf 15301959780) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151792) (lf 16643981356) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7449976939) (lf 11006148622) (lf 7449976939) (lf 7449976939)) (lf 3522875))) (node (node (node (lf 1006706695) (lf 92368641548328) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416781) (lf 1008901983707070510) (lf 59926672416781) (lf 59926672416781)) (node (lf 8043744303020015894674) (lf 990868891822161932) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443416757) (lf 103365904662576) (lf 16443416757) (lf 16443416757))) (node (node (lf 10403111059) (lf 107213658357800) (lf 10403111059) (lf 10403111059)) (node (lf 1564851) (lf 810733698323677212) (lf 1564851) (lf 1564851)) (node (lf 14698569883) (lf 1153057309192093790) (lf 14698569883) (lf 14698569883)) (lf 9335178535360133824700)) (node (node (lf 6241361933) (lf 12886040640) (lf 6241361933) (lf 6241361933)) (node (lf 139100906021045) (lf 810740295393443880) (lf 139100906021045) (lf 139100906021045)) (node (lf 17248821471) (lf 6936669403027247153164) (lf 17248821471) (lf 17248821471)) (lf 3162383)) (node (node (lf 810740302977712260) (lf 16913031292) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8486466157489772093634) (lf 116560715481146) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1639378441399517228) (lf 15972810766) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3178833))) (node (node (node (lf 9740205152082650513412) (lf 864774700667502616) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 104465417232550) (lf 900825488254632000) (lf 104465417232550) (lf 104465417232550)) (node (lf 14430134423) (lf 130853897093134) (lf 14430134423) (lf 14430134423)) (node (lf 2056315) (lf 8707854091473201627184) (lf 2056315) (lf 2056315))) (node (node (lf 10268893331) (lf 107214866432044) (lf 10268893331) (lf 10268893331)) (node (lf 8120639529) (lf 7084360458003596869660) (lf 8120639529) (lf 8120639529)) (node (lf 139103053766813) (lf 6051225685288554807304) (lf 139103053766813) (lf 139103053766813)) (lf 9445881521099733975230)) (node (node (lf 6375596059) (lf 1144024265844047944) (lf 6375596059) (lf 6375596059)) (node (lf 8523341883) (lf 125355600674856) (lf 8523341883) (lf 8523341883)) (node (lf 134706081079461) (lf 8191147079233580695564) (lf 134706081079461) (lf 134706081079461)) (lf 3178785)) (node (node (lf 15503581351) (lf 837755302262030364) (lf 15503581351) (lf 15503581351)) (node (lf 1486246157188972610) (lf 9150611991234194735176) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 13503584176538449985582) (lf 8781442897289941483546) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3293533)))) (node (node (node (node (lf 9518817198302440767492) (lf 3482023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 792726454291169416) (lf 1116979578671136798) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1695823) (lf 139654620758136) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 8191345245313766752282) (lf 2007251) (lf 2007251))) (node (node (lf 7379454317793767399558) (lf 864776899690758172) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 105564995960976) (lf 15302000740) (lf 105564995960976) (lf 105564995960976)) (node (lf 16711852233) (lf 13288128563) (lf 16711852233) (lf 16711852233)) (node (lf 70926889492573) (lf 15972810832) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10404368998033204142098) (lf 1008905281906409524) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1126004373065261234) (lf 9150593952646429409308) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123710025195735) (lf 9127460872) (lf 123710025195735) (lf 123710025195735)) (lf 141304358772929)) (node (node (lf 6509797401) (lf 1026943873429831776) (lf 6509797401) (lf 6509797401)) (node (lf 8657575985) (lf 12885426220) (lf 8657575985) (lf 8657575985)) (node (lf 6913040457) (lf 8191345237617185357836) (lf 6913040457) (lf 6913040457)) (lf 3244337))) (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7315267629) (lf 102264245534764) (lf 7315267629) (lf 7315267629)) (node (lf 1513262256791076936) (lf 98415686041612) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 7852564533) (lf 130852890460196) (lf 7852564533) (lf 7852564533))) (node (node (lf 1216014782356905990) (lf 86870747086878) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 134702859460773) (lf 9371657643955939688476) (lf 134702859460773) (lf 134702859460773)) (node (lf 6241869851) (lf 17181335680) (lf 6241869851) (lf 6241869851)) (node (lf 141304224719037) (lf 9445732873716808532038) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1946378253) (lf 13087752250) (lf 1946378253) (lf 1946378253)) (node (lf 35738221977629) (lf 963857187447603230) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332690051153) (lf 9445795890026731372552) (lf 53332690051153) (lf 53332690051153)) (lf 3383707)) (node (node (lf 55528894341157) (lf 1135032463510175844) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630403) (lf 102266258800686) (lf 1630403) (lf 1630403)) (node (lf 909419) (lf 11811553294) (lf 909419) (lf 909419)) (lf 3408193))) (node (node (node (lf 1543626759) (lf 123154967126112) (lf 1543626759) (lf 1543626759)) (node (lf 59927477723149) (lf 837768496401563700) (lf 59927477723149) (lf 59927477723149)) (node (lf 1531287651155091538) (lf 1112511163147206668) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 974935) (lf 122057602613296) (lf 974935) (lf 974935))) (node (node (lf 3557007385) (lf 954855489308098600) (lf 3557007385) (lf 3557007385)) (node (lf 1564823) (lf 954848888547016732) (lf 1564823) (lf 1564823)) (node (lf 53332555817045) (lf 630578719991365640) (lf 53332555817045) (lf 53332555817045)) (lf 115457138711704186634747966)) (node (node (lf 121508719730843) (lf 1135014321366990912) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472861) (lf 102265856147496) (lf 139101174472861) (lf 139101174472861)) (node (lf 6778806307) (lf 8117261023746805940236) (lf 6778806307) (lf 6778806307)) (lf 3293455)) (node (node (lf 1026919682161262724) (lf 1144050657881211000) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8486466157489704943750) (lf 138550948364346) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104127590605) (lf 122052099571726) (lf 139104127590605) (lf 139104127590605)) (lf 3293521))) (node (node (node (lf 92918464454791) (lf 963853892469833752) (lf 92918464454791) (lf 92918464454791)) (node (lf 1071961176731410598) (lf 1026930675867746376) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 122609976631495) (lf 891811142845382682) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389615675) (lf 12617121852) (lf 8389615675) (lf 8389615675))) (node (node (lf 10671546515) (lf 123158389325868) (lf 10671546515) (lf 10671546515)) (node (lf 12416622745) (lf 102265050841116) (lf 12416622745) (lf 12416622745)) (node (lf 139103053717661) (lf 693629114774667272) (lf 139103053717661) (lf 139103053717661)) (lf 70927023841377)) (node (node (lf 52228882915343) (lf 1008922877850550356) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953575583) (lf 136350717116456) (lf 12953575583) (lf 12953575583)) (node (lf 1099008066820260004) (lf 8117414146134136815628) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3326241)) (node (node (lf 26940786647049) (lf 963856091828633628) (lf 26940786647049) (lf 26940786647049)) (node (lf 1925325) (lf 138551887888456) (lf 1925325) (lf 1925325)) (node (lf 140203773452495) (lf 8707709964190497603610) (lf 140203773452495) (lf 140203773452495)) (lf 3277151)))) (node (node (node (node (lf 1335429) (lf 3195253) (lf 1335429) (lf 1335429)) (node (lf 7181033517) (lf 783718703803252776) (lf 7181033517) (lf 7181033517)) (node (lf 5436465167) (lf 74774776758280) (lf 5436465167) (lf 5436465167)) (node (lf 2056419) (lf 8781713113267584204826) (lf 2056419) (lf 2056419))) (node (node (lf 1155085) (lf 954870333855924252) (lf 1155085) (lf 1155085)) (node (lf 483379) (lf 16912613500) (lf 483379) (lf 483379)) (node (lf 15101141145) (lf 655411) (lf 15101141145) (lf 15101141145)) (node (lf 68727329366077) (lf 130856648556636) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 102815008792731) (lf 1035935128759353396) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548349) (lf 126454307012636) (lf 1548349) (lf 1548349)) (node (lf 140202833862815) (lf 130851011411976) (lf 140202833862815) (lf 140202833862815)) (lf 141303956119745)) (node (node (lf 1297089473536049180) (lf 15033172035) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 141300197744817) (lf 14227767340) (lf 141300197744817) (lf 141300197744817)) (node (lf 6912811049) (lf 9445732841830971326476) (lf 6912811049) (lf 6912811049)) (lf 3375413))) (node (node (node (lf 2483101701) (lf 3441023) (lf 2483101701) (lf 2483101701)) (node (lf 4094009357) (lf 117657408553004) (lf 4094009357) (lf 4094009357)) (node (lf 5839167571) (lf 846775145632071692) (lf 5839167571) (lf 5839167571)) (node (lf 16712114405) (lf 8707755005684329529380) (lf 16712114405) (lf 16712114405))) (node (node (lf 97316510998665) (lf 878304192522305566) (lf 97316510998665) (lf 97316510998665)) (node (lf 1098979476296319140) (lf 7084306414808068325404) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 104576584825608357357961242) (lf 990900781685899334) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104664527069) (lf 1153042459476590672) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 51131384569883) (lf 954868683447631936) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311901) (lf 1144001175226777630) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510338129) (lf 792710503452491788) (lf 6510338129) (lf 6510338129)) (lf 3260681)) (node (node (lf 88255274414894044026257412) (lf 15436636262) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217821735768226848834) (lf 7084387492795500675124) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15906726115) (lf 1071953475719790606) (lf 15906726115) (lf 15906726115)) (lf 3227975))) (node (node (node (lf 11208302727) (lf 138551552508028) (lf 11208302727) (lf 11208302727)) (node (lf 3288719375) (lf 1135006071808557108) (lf 3288719375) (lf 3288719375)) (node (lf 1761367) (lf 98416625664014) (lf 1761367) (lf 1761367)) (node (lf 2023639) (lf 891809488611885104) (lf 2023639) (lf 2023639))) (node (node (lf 10182836931263069306884) (lf 11275427880) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 2023575) (lf 1116978477548273692) (lf 2023575) (lf 2023575)) (node (lf 53332555767837) (lf 738665108095483912) (lf 53332555767837) (lf 53332555767837)) (lf 141304358985919)) (node (node (lf 120958896808090) (lf 1008916277022687304) (lf 120958896808090) (lf 120958896808090)) (node (lf 9298023808194401697948) (lf 9371810772940340330536) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15504007331) (lf 90169349013516) (lf 15504007331) (lf 15504007331)) (lf 3277077)) (node (node (lf 6912548903) (lf 83572547747864) (lf 6912548903) (lf 6912548903)) (node (lf 4899528713) (lf 125357211287616) (lf 4899528713) (lf 4899528713)) (node (lf 138554371817676) (lf 738675006653104154) (lf 138554371817676) (lf 138554371817676)) (lf 3408215))) (node (node (node (lf 84122371432581) (lf 1026927927625547800) (lf 84122371432581) (lf 84122371432581)) (node (lf 35737416622125) (lf 1008922874427998292) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101255893) (lf 846775147242684452) (lf 15101255893) (lf 15101255893)) (node (lf 16980599019) (lf 130854501072956) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642887) (lf 1597484) (lf 14429642887) (lf 14429642887)) (node (lf 16711688377) (lf 105563585773596) (lf 16711688377) (lf 16711688377)) (node (lf 9298167940976811278492) (lf 8781343808202534502408) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70927023611969)) (node (node (lf 122056462254230) (lf 14228676692) (lf 122056462254230) (lf 122056462254230)) (node (lf 17114325179) (lf 11677319212) (lf 17114325179) (lf 17114325179)) (node (lf 6913024071) (lf 120955675049996) (lf 6913024071) (lf 6913024071)) (lf 3309861)) (node (node (lf 3288670217) (lf 1116978479159509020) (lf 3288670217) (lf 3288670217)) (node (lf 1925327) (lf 138552693194836) (lf 1925327) (lf 1925327)) (node (lf 1144045712696983726) (lf 120956614574106) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3228009))))) (node (node (node (node (node (lf 286725) (lf 3309933) (lf 286725) (lf 286725)) (node (lf 97318121824393) (lf 783713206245113886) (lf 97318121824393) (lf 97318121824393)) (node (lf 1794187) (lf 126459138850916) (lf 1794187) (lf 1794187)) (node (lf 1007733) (lf 891797393983979546) (lf 1007733) (lf 1007733))) (node (node (lf 110511187435657) (lf 1143997877564981272) (lf 110511187435657) (lf 110511187435657)) (node (lf 106114751783081) (lf 1117010364996714582) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101255833) (lf 999897534573559844) (lf 15101255833) (lf 15101255833)) (node (lf 16846250171) (lf 122059079008326) (lf 16846250171) (lf 16846250171))) (node (node (lf 466969) (lf 1135014320159031342) (lf 466969) (lf 466969)) (node (lf 1531963) (lf 9150485866255372320796) (lf 1531963) (lf 1531963)) (node (lf 53332690001951) (lf 7305649318299359805448) (lf 53332690001951) (lf 53332690001951)) (lf 14167680482238421467232)) (node (node (lf 2080612377) (lf 1144030866671910996) (lf 2080612377) (lf 2080612377)) (node (lf 4362592317) (lf 1135006070465789996) (lf 4362592317) (lf 4362592317)) (node (lf 131407143297191) (lf 891789697402585100) (lf 131407143297191) (lf 131407143297191)) (lf 3244331))) (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 1342130966160048162) (lf 1008898685172187176) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 6375989263) (lf 9127780360) (lf 6375989263) (lf 6375989263)) (node (lf 1728691) (lf 7305757420083579682852) (lf 1728691) (lf 1728691))) (node (node (lf 112710479126669) (lf 10470121500) (lf 112710479126669) (lf 112710479126669)) (node (lf 1466531) (lf 92369177608216) (lf 1466531) (lf 1466531)) (node (lf 1117015867253227672) (lf 14765416540) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 141304224768221) (lf 130857722298476) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 8043618171440365453450) (lf 1135014320561684532) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064504365) (lf 9372062967922403770396) (lf 33539064504365) (lf 33539064504365)) (node (lf 9371954918371161194702) (lf 999873890375827464) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 1157563659344150720)) (node (node (lf 11208532131) (lf 1144037459983581280) (lf 11208532131) (lf 11208532131)) (node (lf 869299194305118384) (lf 1144037459110920236) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1621351947657871400) (lf 84667764260878) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 3424567))) (node (node (node (lf 11074084997) (lf 107212853870620) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416805) (lf 138548129792044) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698602707) (lf 135799081926668) (lf 14698602707) (lf 14698602707)) (node (lf 16980549813) (lf 1153011673150914596) (lf 16980549813) (lf 16980549813))) (node (node (lf 96766755176584) (lf 1008893184392585246) (lf 96766755176584) (lf 96766755176584)) (node (lf 1515687) (lf 92369446043676) (lf 1515687) (lf 1515687)) (node (lf 14967070931) (lf 120958292295760) (lf 14967070931) (lf 14967070931)) (node (lf 9445872513900345131196) (lf 9445732885811436437596) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6241361933) (lf 1008913531800387648) (lf 6241361933) (lf 6241361933)) (node (lf 106115557187765) (lf 123155906297886) (lf 106115557187765) (lf 106115557187765)) (node (lf 8657838161) (lf 999876089398542348) (lf 8657838161) (lf 8657838161)) (lf 3260685)) (node (node (lf 125906229469349) (lf 16644137080) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023060679) (lf 109963242962996) (lf 127008023060679) (lf 127008023060679)) (node (lf 68726792429613) (lf 14764703758) (lf 68726792429613) (lf 68726792429613)) (lf 3260747))) (node (node (node (lf 1122313) (lf 810731505138958360) (lf 1122313) (lf 1122313)) (node (lf 91277957943850287122137102) (lf 1035930178541109306) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12618104422856248573974) (lf 974862) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712114361) (lf 1062946276331094064) (lf 16712114361) (lf 16712114361))) (node (node (lf 2080579607) (lf 1144006673658003496) (lf 2080579607) (lf 2080579607)) (node (lf 4362543145) (lf 9297942725255005323292) (lf 4362543145) (lf 4362543145)) (node (lf 12839492374438441861148) (lf 990866690986328072) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 140203773386943)) (node (node (lf 2080595991) (lf 1117002671837872200) (lf 2080595991) (lf 2080595991)) (node (lf 4362592287) (lf 116559507521576) (lf 4362592287) (lf 4362592287)) (node (lf 7852630117) (lf 7305703363693911605260) (lf 7852630117) (lf 7852630117)) (lf 3293467)) (node (node (lf 11745419427) (lf 85771571003420) (lf 11745419427) (lf 11745419427)) (node (lf 876623) (lf 123158724870216) (lf 876623) (lf 876623)) (node (lf 69826438291503) (lf 792718202181648410) (lf 69826438291503) (lf 69826438291503)) (lf 3195229)))) (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (node (lf 101716705222793) (lf 1008893187614048286) (lf 101716705222793) (lf 101716705222793)) (node (lf 14832738445) (lf 138553901154406) (lf 14832738445) (lf 14832738445)) (node (lf 2023669) (lf 1062934181703188506) (lf 2023669) (lf 2023669))) (node (node (lf 7379382255801213173892) (lf 810733704162213916) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 864788446912512144) (lf 1117015862554853472) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 15101239497) (lf 16577429564) (lf 15101239497) (lf 15101239497)) (node (lf 70926889607261) (lf 14764703824) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 1269787) (lf 900818890849321012) (lf 1269787) (lf 1269787)) (node (lf 138001528627387) (lf 117658213859356) (lf 138001528627387) (lf 138001528627387)) (node (lf 105784551419033653416149022) (lf 103363220307976) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304359002305)) (node (node (lf 6509813785) (lf 14362435670) (lf 6509813785) (lf 6509813785)) (node (lf 8657575997) (lf 1135009369000722476) (lf 8657575997) (lf 8657575997)) (node (lf 1108016365720617126) (lf 1062926485121794060) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3440943))) (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (node (lf 3288703013) (lf 1144006673993547816) (lf 3288703013) (lf 3288703013)) (node (lf 16040845519) (lf 999897532694511624) (lf 16040845519) (lf 16040845519)) (node (lf 8121131093) (lf 120957285662756) (lf 8121131093) (lf 8121131093))) (node (node (lf 918820095555379338) (lf 1134992877333479452) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 4094074917) (lf 7895918118056491204636) (lf 4094074917) (lf 4094074917)) (node (lf 6376104027) (lf 15972810803) (lf 6376104027) (lf 6376104027)) (node (lf 139105067049149) (lf 1153030364848586822) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1946378253) (lf 954870335869190202) (lf 1946378253) (lf 1946378253)) (node (lf 68723570860077) (lf 810734797835304990) (lf 68723570860077) (lf 68723570860077)) (node (lf 9371954918370892693662) (lf 8707863076682223829000) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3293443)) (node (node (lf 29140078370853) (lf 15302418532) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620231119024) (lf 16912449580) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7315742819) (lf 891802890870751246) (lf 7315742819) (lf 7315742819)) (lf 3195197))) (node (node (node (lf 1543577607) (lf 95667175841838) (lf 1543577607) (lf 1543577607)) (node (lf 33538124849165) (lf 11678122030) (lf 33538124849165) (lf 33538124849165)) (node (lf 1744981) (lf 1112510063635562508) (lf 1744981) (lf 1744981)) (node (lf 991351) (lf 108863462883376) (lf 991351) (lf 991351))) (node (node (lf 14161207443) (lf 878297596123529256) (lf 14161207443) (lf 14161207443)) (node (lf 1466535) (lf 837755296490553372) (lf 1466535) (lf 1466535)) (node (lf 16846119067) (lf 6051162634893771505672) (lf 16846119067) (lf 16846119067)) (lf 9445872510601273245884)) (node (node (lf 6241624093) (lf 13087801408) (lf 6241624093) (lf 6241624093)) (node (lf 139100906021021) (lf 864783491727196200) (lf 139100906021021) (lf 139100906021021)) (node (lf 17248821469) (lf 84671790792716) (lf 17248821469) (lf 17248821469)) (lf 3211535)) (node (node (lf 1026919682362613922) (lf 17046790270) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 7896134315035445444742) (lf 123157785346106) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13429788191944845590572) (lf 17180917774) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3211601))) (node (node (node (lf 9740205152083657170950) (lf 878307490654584856) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1071961176731410598) (lf 1008911879311720512) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14967038151) (lf 140749501890574) (lf 14967038151) (lf 14967038151)) (node (lf 8523849851) (lf 8781641067768174051376) (lf 8523849851) (lf 8523849851))) (node (node (lf 10671562903) (lf 105562444922924) (lf 10671562903) (lf 10671562903)) (node (lf 8120639513) (lf 8264952078723155656732) (lf 8120639513) (lf 8120639513)) (node (lf 139103322218709) (lf 6936669400828223897608) (lf 139103322218709) (lf 139103322218709)) (lf 9408965512754617893054)) (node (node (lf 2080563215) (lf 963886877818667092) (lf 2080563215) (lf 2080563215)) (node (lf 8523341871) (lf 9150611973642008690728) (lf 8523341871) (lf 8523341871)) (node (lf 134156258156770) (lf 8781442889593360089100) (lf 134156258156770) (lf 134156258156770)) (lf 3211553)) (node (node (lf 15503515783) (lf 864776900026302492) (lf 15503515783) (lf 15503515783)) (node (lf 1695949) (lf 126457259802696) (lf 1695949) (lf 1695949)) (node (lf 110621361574202983892762670) (lf 103364428267546) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3342685)))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 1106053) (lf 1106053)) (node (lf 828759099802173576) (lf 1134993977180651550) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5436465223) (lf 139654889193596) (lf 5436465223) (lf 5436465223)) (node (lf 2007219) (lf 9445723842328297963546) (lf 2007219) (lf 2007219))) (node (node (lf 7379454317793767399556) (lf 900805696709787676) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 864788446912512144) (lf 1117018061578109028) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14295834777) (lf 13289021510) (lf 14295834777) (lf 14295834777)) (node (lf 70926889492541) (lf 17180917840) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10404369013426501156891) (lf 1008913530995081268) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 9224227824150620029082) (lf 9371954881531346681884) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202833862875) (lf 120955406614536) (lf 140202833862875) (lf 140202833862875)) (lf 141304224751841)) (node (node (lf 6510092313) (lf 1035951068926492768) (lf 6510092313) (lf 6510092313)) (node (lf 96718788228421268288241712) (lf 1135012667535654956) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 6913040425) (lf 8707854071681992327180) (lf 6913040425) (lf 6913040425)) (lf 3260721))) (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (node (lf 4094009381) (lf 105562780467244) (lf 4094009381) (lf 4094009381)) (node (lf 184723389923400) (lf 806229005090111500) (lf 184723389923400) (lf 184723389923400)) (node (lf 7852433461) (lf 140748495257636) (lf 7852433461) (lf 7852433461))) (node (node (lf 1216014783430647814) (lf 107212987269150) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 846777897163571364) (lf 756690502258327580) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6376087579) (lf 17181892736) (lf 6376087579) (lf 6376087579)) (node (lf 141304224653533) (lf 999920069864292432) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 4093878299) (lf 1135014320964337722) (lf 4093878299) (lf 4093878299)) (node (lf 68723839311925) (lf 1008893184392396830) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010329693) (lf 9445804897225986129928) (lf 70925010329693) (lf 70925010329693)) (lf 3178761)) (node (node (lf 88253503491431971867082756) (lf 1144039659006836836) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1728707) (lf 116559910174766) (lf 1728707) (lf 1728707)) (node (lf 876643) (lf 96762392346638) (lf 876643) (lf 876643)) (lf 3547567))) (node (node (node (lf 2617368583) (lf 123158389719136) (lf 2617368583) (lf 2617368583)) (node (lf 1433647) (lf 864790094165835828) (lf 1433647) (lf 1433647)) (node (lf 14832804051) (lf 1071955127001006092) (lf 14832804051) (lf 14832804051)) (node (lf 2040055) (lf 129754184122416) (lf 2040055) (lf 2040055))) (node (node (lf 5704491033) (lf 1008898684836642856) (lf 5704491033) (lf 5704491033)) (node (lf 2023615) (lf 1008892084880769052) (lf 2023615) (lf 2023615)) (node (lf 68725718605909) (lf 8117197971152999383048) (lf 68725718605909) (lf 68725718605909)) (lf 115457138711704186634616894)) (node (node (lf 121508719730829) (lf 1144019867797536832) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100905971869) (lf 8265006128515753967656) (lf 139100905971869) (lf 139100905971869)) (node (lf 15504023779) (lf 8707556834106585333772) (lf 15504023779) (lf 15504023779)) (lf 3326223)) (node (node (lf 1026919682362613892) (lf 1144052853146370172) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1646665) (lf 8265042170506912530496) (lf 1646665) (lf 1646665)) (node (lf 1135037413930598604) (lf 140746078945294) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3342673))) (node (node (node (lf 110510650499207) (lf 1008889888743620632) (lf 110510650499207) (lf 110510650499207)) (node (lf 130854635823270) (lf 13422952520) (lf 130854635823270) (lf 130854635823270)) (node (lf 118211661586583) (lf 990890334647713818) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523833435) (lf 120958896275516) (lf 8523833435) (lf 8523833435))) (node (node (lf 14429642899) (lf 125357412614188) (lf 14429642899) (lf 14429642899)) (node (lf 16711622837) (lf 9150422815860589019164) (lf 16711622837) (lf 16711622837)) (node (lf 9298167940976811344076) (lf 8117261021547782684680) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70927023841345)) (node (node (lf 86441664369572064459407374) (lf 1026937272601968724) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114341567) (lf 138549740404776) (lf 17114341567) (lf 17114341567)) (node (lf 134156258156708) (lf 8781496932788888633356) (lf 134156258156708) (lf 134156258156708)) (lf 3178789)) (node (node (lf 3288670245) (lf 1008892088102420508) (lf 3288670245) (lf 3288670245)) (node (lf 1679499) (lf 139651399532616) (lf 1679499) (lf 1679499)) (node (lf 140203773452463) (lf 8781496940485470027802) (lf 140203773452463) (lf 140203773452463)) (lf 3293535)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (node (lf 7181131821) (lf 837761899331797032) (lf 7181131821) (lf 7181131821)) (node (lf 6375989319) (lf 806229004821676040) (lf 6375989319) (lf 6375989319)) (node (lf 2056403) (lf 96768029491236) (lf 2056403) (lf 2056403))) (node (node (lf 147336437276676) (lf 1008892087766876188) (lf 147336437276676) (lf 147336437276676)) (node (lf 417827) (lf 17046831230) (lf 417827) (lf 417827)) (node (lf 16711950489) (lf 1466448) (lf 16711950489) (lf 16711950489)) (node (lf 68726792364093) (lf 140752253354076) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 120407194837147) (lf 12080734260) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738222026805) (lf 9150620974244193681436) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202699612375) (lf 140746616209416) (lf 140202699612375) (lf 140202699612375)) (lf 1157564759124410592)) (node (node (lf 1297089473536032792) (lf 15033983072) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 106115557171377) (lf 1008923970718318636) (lf 106115557171377) (lf 106115557171377)) (node (lf 8121000009) (lf 792718200033984526) (lf 8121000009) (lf 8121000009)) (lf 3391797))) (node (node (node (lf 106501) (lf 3277185) (lf 106501) (lf 106501)) (node (lf 7315365933) (lf 123154966773804) (lf 7315365933) (lf 7315365933)) (node (lf 6107619411) (lf 12013633548) (lf 6107619411) (lf 6107619411)) (node (lf 16712114389) (lf 990882084149657636) (lf 16712114389) (lf 16712114389))) (node (node (lf 9731932296) (lf 864777999202385950) (lf 9731932296) (lf 9731932296)) (node (lf 1098981675319574692) (lf 7379454319987958022172) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14967087323) (lf 1112510067527876678) (lf 14967087323) (lf 14967087323)) (node (lf 139104664527037) (lf 1062971565098647632) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 237581) (lf 954870336271843392) (lf 237581) (lf 237581)) (node (lf 33538661785629) (lf 8264925058224903012382) (lf 33538661785629) (lf 33538661785629)) (node (lf 8657838175) (lf 846753699786244108) (lf 8657838175) (lf 8657838175)) (lf 3326217)) (node (node (lf 88255274414894044227608580) (lf 1117019164512288870) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 98530627489893313900199942) (lf 102266661453876) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846266603) (lf 12616957966) (lf 16846266603) (lf 16846266603)) (lf 3293511))) (node (node (node (lf 13355786375) (lf 756688309610414104) (lf 13355786375) (lf 13355786375)) (node (lf 7449485359) (lf 864793392700719162) (lf 7449485359) (lf 7449485359)) (node (lf 52232641470535) (lf 96760446189582) (lf 52232641470535) (lf 52232641470535)) (node (lf 2039929) (lf 8117459201921619902512) (lf 2039929) (lf 2039929))) (node (node (lf 10182981046451145162756) (lf 13087604776) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 9076653869361316282518) (lf 8264925057125391384604) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725987057693) (lf 846751500762988552) (lf 68725987057693) (lf 68725987057693)) (lf 141304358887647)) (node (node (lf 990895282651873420) (lf 1026930679290298440) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1135012671898730652) (lf 8412616109902717845544) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15772442787) (lf 7305649320498383061004) (lf 15772442787) (lf 15772442787)) (lf 3162395)) (node (node (lf 3154436131) (lf 900803498022076440) (lf 3154436131) (lf 3154436131)) (node (lf 5436416009) (lf 136352327729216) (lf 5436416009) (lf 5436416009)) (node (lf 1135037413930598604) (lf 8117306067439661121562) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3424599))) (node (node (node (lf 92918464454789) (lf 10201686040) (lf 92918464454789) (lf 92918464454789)) (node (lf 35737416605737) (lf 1117009265485086804) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711868629) (lf 12013830180) (lf 16711868629) (lf 16711868629)) (node (lf 16980599003) (lf 140750105870396) (lf 16980599003) (lf 16980599003))) (node (node (lf 7895918115861830975622) (lf 136352529055788) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416524441) (lf 8265042150715703230492) (lf 12416524441) (lf 12416524441)) (node (lf 9298154428528259072156) (lf 9445426594857286320136) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 70926889590881)) (node (node (lf 999903581552459926) (lf 1117009268907638868) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819226783) (lf 837768490630152236) (lf 12819226783) (lf 12819226783)) (node (lf 7449927751) (lf 122055186694156) (lf 7449927751) (lf 7449927751)) (lf 3326245)) (node (node (lf 3825541129) (lf 1134992877669023772) (lf 3825541129) (lf 3825541129)) (node (lf 1695883) (lf 9298185957018279116896) (lf 1695883) (lf 1695883)) (node (lf 1076488969238724782) (lf 122056126218266) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3309929))))) (node (node (node (node (node (lf 155655) (lf 3342701) (lf 155655) (lf 155655)) (node (lf 101716705222821) (lf 837756401773658142) (lf 101716705222821) (lf 101716705222821)) (node (lf 1925259) (lf 9150621013826612281444) (lf 1925259) (lf 1925259)) (node (lf 958547) (lf 8117459189826991996954) (lf 958547) (lf 958547))) (node (node (lf 110512261177481) (lf 756690508633669660) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318524493969) (lf 1144031962760986710) (lf 97318524493969) (lf 97318524493969)) (node (lf 16711868617) (lf 1062947929356861476) (lf 16711868617) (lf 16711868617)) (node (lf 16846119099) (lf 129755660517446) (lf 16846119099) (lf 16846119099))) (node (node (lf 10268893321) (lf 878304193998700596) (lf 10268893321) (lf 10268893321)) (node (lf 4094124059) (lf 116558702215196) (lf 4094124059) (lf 4094124059)) (node (lf 69825498701855) (lf 738665111048454152) (lf 69825498701855) (lf 69825498701855)) (lf 14167680482238421270592)) (node (node (lf 4362330141) (lf 1008923973604081750) (lf 4362330141) (lf 4362330141)) (node (lf 4362575929) (lf 864793387331960876) (lf 4362575929) (lf 4362575929)) (node (lf 1108016365720846534) (lf 8191246158425383026700) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3260715))) (node (node (node (lf 1204363) (lf 3473785) (lf 1204363) (lf 1204363)) (node (lf 1342130966965370924) (lf 1026913083681701928) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 7449731087) (lf 16577003528) (lf 7449731087) (lf 7449731087)) (node (lf 9224480056518695862450) (lf 846766895268331556) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 702640716170477700) (lf 13087506460) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1466515) (lf 123155503644696) (lf 1466515) (lf 1466515)) (node (lf 1117015867253129368) (lf 14899634270) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 141304224768189) (lf 140753327095916) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 8043618172539877081226) (lf 1144013270727770164) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 33539064504349) (lf 756691601769955358) (lf 33539064504349) (lf 33539064504349)) (node (lf 8265145767599913156766) (lf 1062924286098538504) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3162371)) (node (node (lf 15235063971) (lf 1144037463741677664) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933595545776) (lf 15301640236) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1621361843262521384) (lf 999883785980035086) (lf 1621361843262521384) (lf 1621361843262521384)) (lf 3522871))) (node (node (node (lf 11074117765) (lf 86871083409438) (lf 11074117765) (lf 11074117765)) (node (lf 33538393350157) (lf 139647641436204) (lf 33538393350157) (lf 33538393350157)) (node (lf 14430134419) (lf 990868890009886732) (lf 14430134419) (lf 14430134419)) (node (lf 16443547861) (lf 8191345250811324891172) (lf 16443547861) (lf 16443547861))) (node (node (lf 1204243) (lf 10604339230) (lf 1204243) (lf 1204243)) (node (lf 1515671) (lf 9150341751067296202780) (lf 1515671) (lf 1515671)) (node (lf 16846151899) (lf 999920075568562268) (lf 16846151899) (lf 16846151899)) (lf 9445872513900345000124)) (node (node (lf 6241624093) (lf 1026926277485690944) (lf 6241624093) (lf 6241624093)) (node (lf 106115557187741) (lf 136350046027806) (lf 106115557187741) (lf 106115557187741)) (node (lf 15101321437) (lf 6051225687487578062860) (lf 15101321437) (lf 15101321437)) (lf 3293453)) (node (node (lf 125905424130181) (lf 16644595832) (lf 125905424130181) (lf 125905424130181)) (node (lf 127007083520135) (lf 123157382692916) (lf 127007083520135) (lf 127007083520135)) (node (lf 1639378441399517284) (lf 14898937870) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3293515))) (node (node (node (lf 9740061028098481635332) (lf 878300893584719896) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 131403519221927) (lf 1116994971833925690) (lf 131403519221927) (lf 131403519221927)) (node (lf 14967038163) (lf 120958292295694) (lf 14967038163) (lf 14967038163)) (node (lf 17249018041) (lf 1071953475720052784) (lf 17249018041) (lf 17249018041))) (node (node (lf 5838675991) (lf 1144021519011135528) (lf 5838675991) (lf 5838675991)) (node (lf 4362543129) (lf 9371729701549977747484) (lf 4362543129) (lf 4362543129)) (node (lf 12839492374438441811996) (lf 1062924286097997832) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 9445881521099734106334)) (node (node (lf 2080595983) (lf 1135017066589290568) (lf 2080595983) (lf 2080595983)) (node (lf 8523358271) (lf 123156577386536) (lf 8523358271) (lf 8523358271)) (node (lf 7315693605) (lf 792710505600253964) (lf 7315693605) (lf 7315693605)) (lf 3326235)) (node (node (lf 15503515811) (lf 783712106733486108) (lf 15503515811) (lf 15503515811)) (node (lf 745539) (lf 8486529204579442917448) (lf 745539) (lf 745539)) (node (lf 13503584176538450182222) (lf 8191147086930162090010) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3244381)))) (node (node (node (node (lf 548883) (lf 3309935) (lf 548883) (lf 548883)) (node (lf 6789194545579406164104) (lf 1026907586123563038) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15906480269) (lf 139653412798566) (lf 15906480269) (lf 15906480269)) (node (lf 2056437) (lf 1071941381092147226) (lf 2056437) (lf 2056437))) (node (node (lf 7379454313395251101828) (lf 837755301926486044) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 105564995961000) (lf 1135030261064368224) (lf 105564995961000) (lf 105564995961000)) (node (lf 16711950549) (lf 891816092325429308) (lf 16711950549) (lf 16711950549)) (node (lf 68727732019293) (lf 14898937936) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 32437673631771) (lf 954862086377865268) (lf 32437673631771) (lf 32437673631771)) (node (lf 138001394393243) (lf 9371909845535072895004) (lf 138001394393243) (lf 138001394393243)) (node (lf 105785658228184424664121374) (lf 7305757404690416893960) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304358969569)) (node (node (lf 6510092319) (lf 1135024766928781398) (lf 6510092319) (lf 6510092319)) (node (lf 4362543153) (lf 1144016568389681196) (lf 4362543153) (lf 4362543153)) (node (lf 9076870067985174806694) (lf 1071933684510752780) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178801))) (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (node (lf 4094042157) (lf 95667175669804) (lf 4094042157) (lf 4094042157)) (node (lf 130856783569094) (lf 1062947927477813256) (lf 130856783569094) (lf 130856783569094)) (node (lf 8389566549) (lf 122056797306916) (lf 8389566549) (lf 8389566549))) (node (node (lf 918820095354028164) (lf 1135014318951071772) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 93091568025198314593337380) (lf 8264852999531353325596) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6241869907) (lf 15973376110) (lf 6241869907) (lf 6241869907)) (node (lf 141304224719085) (lf 8191345269503022563398) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 4093878299) (lf 1008913531397734458) (lf 4093878299) (lf 4093878299)) (node (lf 68723570860061) (lf 837756396002181150) (lf 68723570860061) (lf 68723570860061)) (node (lf 9371950412022486253726) (lf 9445732839631948070920) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3318163)) (node (node (lf 55528357437477) (lf 1117018065000661092) (lf 55528357437477) (lf 55528357437477)) (node (lf 1153027620096901296) (lf 17046683692) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 8255283307) (lf 90165322481678) (lf 8255283307) (lf 8255283307)) (lf 3326269))) (node (node (node (lf 2617319431) (lf 105562781081664) (lf 2617319431) (lf 2617319431)) (node (lf 59927477723173) (lf 1116988374764159022) (lf 59927477723173) (lf 59927477723173)) (node (lf 6241820755) (lf 999876089398845452) (lf 6241820755) (lf 6241820755)) (node (lf 1040503) (lf 11811815472) (lf 1040503) (lf 1040503))) (node (node (lf 14161240211) (lf 810740301231980584) (lf 14161240211) (lf 14161240211)) (node (lf 1466519) (lf 864776894657429532) (lf 1466519) (lf 1466519)) (node (lf 9224371956933029675162) (lf 76974940848136) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2089087)) (node (node (lf 103914386186381) (lf 1116999922857476160) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557138589) (lf 11274649640) (lf 106115557138589) (lf 106115557138589)) (node (lf 140752589668572) (lf 7305604284502109274124) (lf 140752589668572) (lf 140752589668572)) (lf 3244303)) (node (node (lf 1026913085091496068) (lf 17047249022) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8486430125394151096454) (lf 126456320278586) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1639378441399468076) (lf 990900775847247886) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3244369))) (node (node (node (lf 9740205152083657170948) (lf 900803497686532120) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 130853696299174) (lf 12886081600) (lf 130853696299174) (lf 130853696299174)) (node (lf 14967038103) (lf 806234503587856410) (lf 14967038103) (lf 14967038103)) (node (lf 8389615723) (lf 8781650074967428808752) (lf 8389615723) (lf 8389615723))) (node (node (lf 10268893319) (lf 107215269134380) (lf 10268893319) (lf 10268893319)) (node (lf 12953526453) (lf 7084387479601361141788) (lf 12953526453) (lf 12953526453)) (node (lf 123709890928797) (lf 84671522357256) (lf 123709890928797) (lf 123709890928797)) (lf 2105473)) (node (node (lf 4228112399) (lf 963886881576763476) (lf 4228112399) (lf 4228112399)) (node (lf 12953575611) (lf 126455112319016) (lf 12953575611) (lf 12953575611)) (node (lf 129757741858980) (lf 103363488743436) (lf 129757741858980) (lf 129757741858980)) (lf 3277089)) (node (node (lf 8486285992611741450374) (lf 900805697045331996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679555) (lf 9150620998433449492552) (lf 1679555) (lf 1679555)) (node (lf 140203773485287) (lf 7305757414586021543962) (lf 140203773485287) (lf 140203773485287)) (lf 3162463)))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 1138821) (lf 1138821)) (node (lf 828759099802157192) (lf 1144001176435408926) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 6376005711) (lf 806221308240166920) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 8707863086577828479002) (lf 2023651) (lf 2023651))) (node (node (lf 1155211) (lf 900827138327379996) (lf 1155211) (lf 1155211)) (node (lf 105564995911824) (lf 15436218470) (lf 105564995911824) (lf 105564995911824)) (node (lf 16711852185) (lf 13288529990) (lf 16711852185) (lf 16711852185)) (node (lf 70926889361469) (lf 122060555403356) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10404369013426366930962) (lf 1026919680415924276) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1126003273486450842) (lf 125354795368476) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202833862863) (lf 122054918258696) (lf 140202833862863) (lf 140202833862863)) (lf 141304224751809)) (node (node (lf 1297071879068287000) (lf 1035951072684589152) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 106115691421873) (lf 1008916274136809516) (lf 106115691421873) (lf 106115691421873)) (node (lf 8121016393) (lf 9445723834631716569100) (lf 8121016393) (lf 8121016393)) (lf 3309873))) (node (node (node (lf 872488965) (lf 3359103) (lf 872488965) (lf 872488965)) (node (lf 3020201997) (lf 109960827043884) (lf 3020201997) (lf 3020201997)) (node (lf 184724396580942) (lf 1112473779751305228) (lf 184724396580942) (lf 184724396580942)) (node (lf 112434676557187076642734132) (lf 891802891542118436) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1216014783430770703) (lf 878300893987373086) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 9002857885867424759972) (lf 6420223628153316507676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6107586587) (lf 108863664291910) (lf 6107586587) (lf 6107586587)) (node (lf 141304224653501) (lf 1062970465587003472) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6241361947) (lf 1144021520219095098) (lf 6241361947) (lf 6241361947)) (node (lf 35738221912093) (lf 1026907583170314270) (lf 35738221912093) (lf 35738221912093)) (node (lf 6510338141) (lf 693631310173945868) (lf 6510338141) (lf 6510338141)) (lf 3211529)) (node (node (lf 88255274414894044227608610) (lf 1144039662764933220) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1859779) (lf 123156980039726) (lf 1859779) (lf 1859779)) (node (lf 1007723) (lf 999895880608120846) (lf 1007723) (lf 1007723)) (lf 3162439))) (node (node (node (lf 4764852231) (lf 1179787) (lf 4764852231) (lf 4764852231)) (node (lf 3288719399) (lf 900818891184865332) (lf 3288719399) (lf 3288719399)) (node (lf 16443482325) (lf 1153019920293822476) (lf 16443482325) (lf 16443482325)) (node (lf 2089207) (lf 130853695766576) (lf 2089207) (lf 2089207))) (node (node (lf 5704687641) (lf 1008913530189774888) (lf 5704687641) (lf 5704687641)) (node (lf 1368215) (lf 1026906483658686492) (lf 1368215) (lf 1368215)) (node (lf 68725718605853) (lf 9445363544462503018504) (lf 68725718605853) (lf 68725718605853)) (lf 141304358985967)) (node (node (lf 103364630364300) (lf 1144021520621748288) (lf 103364630364300) (lf 103364630364300)) (node (lf 864795044787683484) (lf 105564391079976) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 15772459235) (lf 8781343810401557757964) (lf 15772459235) (lf 15772459235)) (lf 3178773)) (node (node (lf 1368103) (lf 1144052856904466556) (lf 1368103) (lf 1368103)) (node (lf 5436416071) (lf 109964048269376) (lf 5436416071) (lf 5436416071)) (node (lf 138554371817700) (lf 90170288537626) (lf 138554371817700) (lf 138554371817700)) (lf 3375445))) (node (node (node (lf 92919001325703) (lf 1008913529116033048) (lf 92919001325703) (lf 92919001325703)) (node (lf 1450033) (lf 1117002668415320136) (lf 1450033) (lf 1450033)) (node (lf 122609976533143) (lf 1112511164086730778) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523833403) (lf 122058407919676) (lf 8523833403) (lf 8523833403))) (node (node (lf 10671546503) (lf 1138732) (lf 10671546503) (lf 10671546503)) (node (lf 12953526441) (lf 9297996768450533867548) (lf 12953526441) (lf 12953526441)) (node (lf 8265136760400524181660) (lf 8191047997842755108872) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 70927023808609)) (node (node (lf 122606218076311) (lf 1026937276360065108) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819325103) (lf 139649252048936) (lf 12819325103) (lf 12819325103)) (node (lf 1892455) (lf 108861046964236) (lf 1892455) (lf 1892455)) (lf 3195173)) (node (node (lf 31338833158153) (lf 1026906486611935260) (lf 31338833158153) (lf 31338833158153)) (node (lf 1695939) (lf 126458065109076) (lf 1695939) (lf 1695939)) (node (lf 140203773255855) (lf 108861986488346) (lf 140203773255855) (lf 140203773255855)) (lf 3318163)))) (node (node (node (node (lf 1138823) (lf 3375481) (lf 1138823) (lf 1138823)) (node (lf 3959808035) (lf 900812294115098664) (lf 3959808035) (lf 3959808035)) (node (lf 7449731143) (lf 846775145363636232) (lf 7449731143) (lf 7449731143)) (node (lf 2056371) (lf 7305703376888051138596) (lf 2056371) (lf 2056371))) (node (node (lf 147337511018500) (lf 1008913529384468508) (lf 147337511018500) (lf 147337511018500)) (node (lf 417811) (lf 1135043455203901560) (lf 417811) (lf 417811)) (node (lf 16711753881) (lf 974928) (lf 16711753881) (lf 16711753881)) (node (lf 114852675792889672658419772) (lf 129757271130206) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6862900449933387776138) (lf 13087703092) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738222026797) (lf 136349911810076) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202699612319) (lf 891787498379329544) (lf 140202699612319) (lf 140202699612319)) (lf 1157564759124410560)) (node (node (lf 1335331) (lf 1117015865977405536) (lf 1335331) (lf 1335331)) (node (lf 141300197728441) (lf 1144031961552699436) (lf 141300197728441) (lf 141300197728441)) (node (lf 8120999977) (lf 846761396367736846) (lf 8120999977) (lf 8120999977)) (lf 3522869))) (node (node (node (lf 2483134469) (lf 3309953) (lf 2483134469) (lf 2483134469)) (node (lf 7315234829) (lf 125353990062124) (lf 7315234829) (lf 7315234829)) (node (lf 14430150867) (lf 16577036300) (lf 14430150867) (lf 14430150867)) (node (lf 16712114357) (lf 999889283538616356) (lf 16712114357) (lf 16712114357))) (node (node (lf 96766755176584) (lf 878307491057238046) (lf 96766755176584) (lf 96766755176584)) (node (lf 93696104730989123072213014) (lf 8264898035527627112476) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832853203) (lf 999907980940656710) (lf 14832853203) (lf 14832853203)) (node (lf 139104664395965) (lf 1153043558988234832) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 499741) (lf 963875882702389312) (lf 499741) (lf 499741)) (node (lf 68723570810925) (lf 7379535385880762466334) (lf 68723570810925) (lf 68723570810925)) (node (lf 70925010313297) (lf 9395355660) (lf 70925010313297) (lf 70925010313297)) (lf 3178765)) (node (node (lf 99517145063587) (lf 1135033559263707238) (lf 99517145063587) (lf 99517145063587)) (node (lf 98531217785703672605851654) (lf 9297996781644673400884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943843) (lf 891816085010481166) (lf 16040943843) (lf 16040943843)) (lf 3342663))) (node (node (node (lf 13355901063) (lf 878294296514854936) (lf 13355901063) (lf 13355901063)) (node (lf 61026184060943) (lf 900822189719748666) (lf 61026184060943) (lf 61026184060943)) (node (lf 52232641372183) (lf 96765009592334) (lf 52232641372183) (lf 52232641372183)) (node (lf 8658034745) (lf 8191246178216592326704) (lf 8658034745) (lf 8658034745))) (node (node (lf 10182981059645553180690) (lf 1116999921246863400) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 4362543157) (lf 8486285986010308657180) (lf 4362543157) (lf 4362543157)) (node (lf 68725718556701) (lf 9126920200) (lf 68725718556701) (lf 68725718556701)) (lf 141304358887615)) (node (node (lf 990895282651873420) (lf 1035937878545055816) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1135011022429913244) (lf 8486403086197690269736) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 8634112179769926238370) (lf 738667310071709708) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3195163)) (node (node (lf 6912598055) (lf 10201727000) (lf 6912598055) (lf 6912598055)) (node (lf 13490512009) (lf 138551351017536) (lf 13490512009) (lf 13490512009)) (node (lf 138554371768524) (lf 8707601877799440515098) (lf 138554371768524) (lf 138554371768524)) (lf 3539287))) (node (node (node (lf 92919001325701) (lf 13087473688) (lf 92919001325701) (lf 92919001325701)) (node (lf 1369121227842879528) (lf 1135023663994601556) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14430150809) (lf 16577232932) (lf 14430150809) (lf 14430150809)) (node (lf 16980598971) (lf 8117459208518689669180) (lf 16980598971) (lf 16980598971))) (node (node (lf 1253401) (lf 138551552344108) (lf 1253401) (lf 1253401)) (node (lf 16711622825) (lf 8412616103305648078876) (lf 16711622825) (lf 16711622825)) (node (lf 9298167940976408625308) (lf 6493992579054663139336) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 70926889590849)) (node (node (lf 122058542669978) (lf 1135023663659057236) (lf 122058542669978) (lf 122058542669978)) (node (lf 17114325167) (lf 864790088797028396) (lf 17114325167) (lf 17114325167)) (node (lf 7449927719) (lf 129751768203276) (lf 7449927719) (lf 7449927719)) (lf 3457321)) (node (node (lf 89462576903014139050622984) (lf 1144000076923781148) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1794243) (lf 136354475212896) (lf 1794243) (lf 1794243)) (node (lf 1144045712696787118) (lf 129752707727386) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3178861))))))
set_option maxRecDepth 524288 in
private def p28201 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23b478b88c71202224c0c2886a90bb21741a9835110f1218640a818311aa23dc28d893110c1223648780d51119218634586cf10fa236c4a5886106a60d44467891c9263231c480c18b10f923de33c86570dd60dec1bf893111ee240248bc0bd02b2210a46ac94306ea23544988857122e23de10c88f6928720544e486ff1295245e4808289075a244e162826a9213168c4b048ed8132146c0bd48d581320a8c3418318919f034c06b85a31132123444a4879919e034c4434183830621e44cc4823904a208a43cc8a11029060e40a818310f1223e44789a50de22682447c6fd0dee275243cc9990dfa27220c1c815030621e41a98351123a2294069887c90f3266437e86f710c3101c1fa89cd13921b2433c85d9104f19043634183902a197443084a507ea101427a84f70132025c0ab890906a6209c48b870310d625540c1818d11790af615082bc90c3205422b8860904f1bdc37c8942902719e4362477f8efe204c413487585420bbc15c48618132025c43c8157111e21d44308099012e055c46a48758132025c0ab82a105720bbc43a870311d9223e04c809702ae223c15082b905de228443ac87512da2272447c09907ea101404b815709f6223c46ac91310ea034c44e488f8052005c0e588d501322d6404b8157123a06b42a28e27067a0c9444748d58132025c0ab897110b921e649f84f30d8221e442e88d512e3064c443496d8322250a430c88b0326218243cc87906a22664450c703129521e60148017039621e42cf83af132121e62cf83af1142064c43c493f880a0fd427d895b12da0d3c49f496d91aa1bf4470495b92b6268437f894292b71bf43818950927f16642cf895b0dfa264449f899492b726c449f89be82ff0e040bc417b82f60b4c0bf493f8aaa24fa4a3c6571e6524fe01480171e7124e60cc874110561db20c1c3810305244632286c6921310141fa8099012e05640ab835509e921ce2aa856c8307026407c818290e30bbc32582a110e1205640a89c490e30d4415c486f85420ae240ac81510822472432c6550c76256416286689083195431f82f50cd1205632a88db108219a431d863d102a127424c886e902b195442086690c7a25e446d88650caa2104334863b0c7218f401482a9002e074443988150c1e116c48489b10de626d41ba86eb1e1e21c2484c45b0caa1684484849f12ce1bcc4b583751e61242606b887c90e725c44c885a112b6127c488481590e625c44c885a1102a256a439c8730e0226c40ca8f1f093e16844b3487387ea101427a893b1286251c4a881b109b238b240ac49f01ae3c7a399c733102a182a420c86508b61014420849309320c0417d82c7058619541fe8099121221cc78f88750df6221433c8f270dd521ce06b887290830c0417d886508b6195446d8841091e21f449c859b07fa007c01583cd058a24fa4acc5550b1524fe4dc858b0aaa16844d54939927206544ad4841803e005c180809105f624fc42047b38f661e76418879c9083025c420493f81ae21cc49d48c18d061baa439c2c7058602640c581791181219632a887310ca19a248bc91312e2244606b8874921324ec06b886a90e7236c31d863f10e6244448b84870b422432439c63b0c7a236c4c68487091621be43789750b422562438c0d710f121be06b88790b4221ba432c2fb0602219423e848f127e21cc0ca898690cb219418082fb1e6e21c44b6893b090606544b8486585ea0c0417d886512122444241819512253ce60e585709e6f035c180887c9e6b18e43344f3386ea19e4798cf0f0dd53cbe1a9815c9e5b19e43134f0f880a0ff404c802b0052007c00b85271e1e05e2795c6490575210605e88409e53026404b81589e4f05e42934f25817a213a791c0fd05b9060e29181829d9f0a8c7674f218546195c3418626856f0a8415b42bb85420aea78fc87511021c044354ecf8d063b3a78ec09701811f6641c87d884e319e4374426f84de0b441384b5b834a07ba3adc80d0eb51b362618120856b0a8415a46c98d9a183c3644b59854619fc18b457585460c422b7c65903ce156c2c443af8ade18442ba43ab875e0b0c1d54b5596b62d5437b8b589e372f7460886f518253c66323856c9e2f1c4c1ba86ea9e2b0bf410a4f1387460e6c16e47fd88da0f32397c72f0ff91e3604b840f008e02aa232c65308c9099613282bf0f1a3c4641287a4879f0ecc1e7421783c61632109c213058a085a787c0ed01d6149c20280329e1b00fc121809f04fe3c2e3a0882b0f213bee1ed8efa9e1320a43c04f0785de0ea23f4c80d0fd13c1601d81f900d51e2639787888ef71fdc3bd4f03898a189a3c1c82b0f053c0612f80b49dff02d4770cee10f053bf626484089dbb00fc76e809e9df701440354ef98b6609741124ef788c2182c3ed8ef59062205a3dbc8290f6d1e862d885c88f370abc15f879b10721e82779c209011d3bc608181989ddf1e04414873e9ddb015c05a4ed5870219e476a4eeb816a0f941124ee98e7e3b9e414874a9dcb20a43ae4ee38ebe3b86415874c9dbf20143fb87469dbb06e476dc7430ef320743bc4ed98ace172276bc43b08c13b5632b851b0e161baa769c42d0c013b4632c81e305b93b3e1bd8318862b0dec34183149d9b07040e380329d97302c2ca8b729d93164c5f84ec788f203c425442df85be0a640d98331055d) (q (ReplayFast.packedGroup 6 0x1c9e39380129ddb02640bd497988423bb240ac659102909c632b82708d9b026436642178cb2085a091c0990245047e04c811e824b026409241278132049a1e9c3b307a50f2e1d983ca86330a8c18c431785460c5a376c6570dd91ba632b86e882430264090444b876a112a056c097015902be04b80ae814f025c05340d1854e03422c5c6590b15163e32c858e8b0f19642c342df8c660b7a2c4c6590b11163632c858c87a30ecc1e843cd87660f322afc3b70abd06a615281a88157025c05540a9812e02a223cc65b08f1186630c89788fe720343f948c98266032446480a29eb710ac2044f4b89823d2a44cc4291131203e3fb880e9eb316c411f88049eaf1b442f54f5380b23d4a7aac23f013d3d4e02d82dc9ea300dc7a8473d8f621cf27a8c0951e9f1f343a0809c9e9b0f5c21a409587b210d2049c093002a025277ac69d09c9075615f860b1dea1e8a0e6c1d5003607327a5c4bf0c4d26660a189989be31e243b247a7857e1ed43d3475f90561d7a6a5cdf11a9604c46b94df1825a05146f84f498e6e1d0641587409e8f0ed42044f459cea1a4c73e431585460c527a1c94512ae1bdc4a74f418d021baa79fc69d0b953c2e01b81fb013e3c2c1414f3385f23ccc0854d53828604bc0a38d5292270dc448983a49e7b150c2724f3b87120a023ccc7b10f31205e40b860a9e73045c00682289c1304bc0a38e089e6f008c0e74999825e35424a3c695128e2662787cf0f084210546e14f358fca1f32400c80110561f323acc73700df20ac3ac406d80de00040364f3385a60e92798c0c9022d1f7641287dc9e5f0784136431385460c4a794c1970ebb1d74414876a936b1b744da4f278a9a13ea792c7d50ee71ec43b94f1f8b8216fc31349b987ba26e278bc38903353c4620d84171ba13c3e6e0841b1d013c3611985ca9dbf1b942954e278dba17fa4eac67f062527361db86269393096c14047ad90561eb24e2c53509c91d263d88748937f0f8c467476f901a1dba3c0c78110521e3a3f2c82b0fc926e60fd806a936b152c29549b1897a1b742a4852a934b0f7421c49a187260a024ccc1430141265601b809e932310e4141898d8f2e1f4a4c3c65b0cae14ba4c1c3f107da25fe32d86570a4925e616686230b1125d62a28ec492e30aa40e8496d806e01aa4b5c5670375259e20a841b1b811d8e40687628d6711b429246a78d4e1acc313495b84d6180a4acc1f51e1925561f783f512a30a9c1528032929702744a3cedf0b95250e20b841b1b8d24fe09e80a09277199c39247978fee1e5a498c7d50fda10cc1f184e2924f009c00c840f015d248e01e813d013924762a08438900b00f40518edf0b9114b63fb88048a5314b41fc85289183195c1bd88c08dd7195c375490f85fe085215cc2a105e60ae2188c2a306212436034874b8e9620a439a47c98f920faa480c09f11ef10cc476c7490f621f52188c37906211ce640e873891cb3c7442148e18e9a236e415880083071bbc0c148d5812e030442b43098536043c184483985360c2241bc2c7058605e23d9c839106d0e563d9839491a712d40b98112919f032408948c982263b9439f48c78f7620743a748b18fde20a43e548799dd202ca3d4c8390f5120560f1858a8307060c40a887912960264463854709e205ec45888a4918f026404b8159119122c60c388c690f3233c43c88b1075521e64bc8879114a0d4406c891c919f13b443c88c98322229245ec371117922860c8884290fb0b4c0854815830620544468880902b21f40c182f706a62284320879f138a229440a8641080e0ff432b837504e222f42fe85550ada1b040c848bd83c20a1413548a190fa060c00b83510052074c17b88a1042222c61458856915b195479a48a1880e0ff416882d903c2078c2fe8271102a3cd44e2489988da149a447c4550c4d21f60c1887d111b195417f8f34910b0dfc2fe4881933222844e2487d830626644e28703102a252c17b83750751218616882c3042920564cc86f7139919a632a82ff0cd11e7e32a86688307205443e87030dee21843cf81831296236c4e689090912251a43ec79f13311da615f8f110ed121ae0148017039e0aea430c861102a1e7c4358191113a1bf4456486b9e52218640a879f12b6223c1ba818305f210141fa84f508ae24fc1d4479f8306205424d890911b51cc6398879e8dcf195c33c86e68323026404b885c830720540c18861032221f443586f90de225444708881110a22b406a897e910b026404b8159110a13bc49180d712fd21ae43e88e513aa1bfc4aa886b1306035c06a89271162221604c8097069e055a440c48d0b46259a43ec8810de222120c8c19110f9217609e812b0282354a0c8c1910306217443c8871089a035c446485d8322060c42e889910f313c443c4899913221c4069890e90e30a841a882ef0c8a0ae242ec85d102a06440c184ed10e221e604c80971e5d21c624688710b462252438c48d10e2034c2d1890c90bb06440c18099012e234c276885d10e2057443c48938cb22562435c48d10d50646430818303222052435c5a312d5064645e8099012e007c00b81590322224c43580d5127612340488f248323025c04c81590df222140c888b0917b02642a384f102f622f437c88850316232245ec09902f6224c4358185117921860c1865711aa19e4430854709e2) (ReplayFast.packedGroup 6 0x15247cc4fef80723fba85dc45508ae3f6a85cc74b1dbd42de85a88ed214142d601b90b3828a0272858c73d086542be18290ad898604927ccc42d1f313e467c887349fb3177c2ec867b1fb13ec611b81a11f6142ae2a081670836429421950a98eaa1f52853c7a30f9542963e58ee71dbd427e11c909e9f1b03247c650a382ce02ca850c5410865427e2d885670b9241b43bec77d100d427601d8ff910361cf639e87d4a1371b742945099827a20727dec0371f79425e35a84f4a12b248c3a087cd1035424e3dd87cea1233cd4273508f9002206a846c7d30869422e476809ea11312cc3e04ff18072014440d8ff10f9d421e01c8ff0a10b10d4841c7cd21031d0449f507f84fe02dc83ecee70f1d41ee2128171016d41e6004905ea0ef3b9c833507580420242839c4c9030141c605d8f9aa0df16e42ff506d834206e2821cee7208541ae2aa8626a0d314bc240852aa0cf015c21080b2a0cb11c41e645b58b6a1fea831c50d08b60f32830c25f016d417e2d882330449417612d905b8b6208927fdc1251ff6048282cc05d07660f7c3fe5057801a0892780c4271e01415620681510151414e12f89790e9e1eec7af50518d26150c273504f84c625e2136c2d704d941362ac83d2a09711b42c483d2a09306840095045a08a0372823c4fb09ee190c33d8626a08b001c03445ef897a11b42a383d30bde1492812c0c92049410e0b18edea02702ec055476982e214dc80941758ed205d2820c05100720f6c7f7903f8e6a1edc7af503d9f4240143aa87ec937f012c4df503b8072012c7f787370e6a1d7c77389bea073059c76f4f8d8762015c0b380131f1940de03382a903e2072a81ac1e70ab606a2819c54709e9041e084810705b940c621187a2a05f112c313502d80123be27d0c5371f4140ae39b87411e9940a60e18032a04f07e4036502582d612d408950238a9a13d280fc13d203d3ef609e8fbd1fdd408623882dca03f00dc7de80511fdd40763d387df08c2203425784e2a0371d740cc4f8f8966059c7c78112a033008c0e850179dc202da7f4c3b31fd140560b88198a0274014808c199201f1dbc3a8500d9dce4012805c045011a024410480c0a013018416e5005884a40124dfc167137e02ca803c0c901b940160b880b2a007119c225500180ae10840b3812d1dd302cc774809c9fff16ac2e44ffd8b723bf604c8efc9ff70de43da4ff983f23bea7fbc04b00d13fd63a68ff38e82248a7f8c7391fdf040c0344eeb84b606847754fed881e3fae02380ae9fd316e47ad4fe78eb61d127f2c243013d20960b988249fc710940b980b69fc306fc0194fdf8afa2ea27eec41f0afa0eea7edc5bd1fb316ec3134fd7819204cc4694fd58396073c2b5886e9fa70efc12a85770bf93f4611b8f738b6606847b94fcf8046022a7e6c59d158d3f2e234844a9f933dd43a580669f7710947dd4fc7805a073a463c3bf118e25e24b6c9951e9225b27e2c74d0e823f0e118809e9dbb002476e4fbf881615ac2b48fbe9f83132c3134f478d761aa47a58f470c4d3efe7a584fb09ee1aa44474fbd9e9202727ddc17301653ee677489789f6f1abc313483d8e8e1cfc3c48ee710793ed600480b49f6720c43a6874101413ec63938faf8e7e028a7d6cee901450dee1bd86830dd93eae38486c69d8f109c7634f5f883e3d7a7d4c3ed07f617627d3c5b90bb13dd62138f749f4b1d8c1f54fa38966045a7d0c4ad09c53e7e3a4809c9f3b11c407e4f9b808e029a7ccc6dd0a493e5e0648f95826e044a7c9c2dd01ef03cc07b80329f233b9c0594f8f8ec61d440594f8d8e9a02ca7c5c0b91dc208927c4c64708b13e1e34985ce9f0b06841124efd885a3bf27c1c05d00653e0634985ca9efb08cc7be4f7f88da0f2a7bec25b1efa1d3405a4f7d8f0616c412d87c1002208927bdc5b10f813dde7bb82249ef33d4c0454f778f161f227bac04b1e013dce13182249ee3052c7b7c03d01453db62e58f6b87d213927b4c6dd0e413d8e77284b31ec6044a7b3c2bf10753d9677284b3022e3d8e00787a29ec312cc7984f5f8afa0efa7aec3bf0bd21ef640787bc9ea30114104808a9e9b00dc04e4edf809602ca76bc24b13293b2621583cc9d8f012c13180b496f7012c05a49d584ba2dea4d8c00101692326341837b062521ae12f8978907f05cc46985eb800e02ca106c5ab04be17aa102c205041a0b7241ec0b500120892418c25b12f120be025882b84b602d2414c65b1d8d209601e88c8903b10547a8481b882a3d3204ac41501292066177886a902f10b476f47fd88521ff2230c65308c120363298ed68cc3193433044638ca6118a36ac64f0da91b4e32786d287830ec41e043bb87620eea1dfc3b1077d20262c88ec8855f0a6415743bd87620ef23dac2a313a91ec621689b08f571ed43d542bf904a0afa3d7c7b10f5d1e2e3d8878a8efb1ec43be47678f621d9a3aac7b10ea918de41586368f8320ac3e040139056004a3bbc82b0eed1fee4188816897720c425d47f7906220ba3f7c7f7107d1f86406883c8e57207439547c7903a1fea3ddc81d0f751e8e41487a28e4f20a439347c5905220223e1c8290fdd18de40d86368c17206430544bb8fc212ea1f5c7c507d51f063e183ea8f4b1f1c1f547a38f820faa15fc7a5057d1ca63d182be80271ca4009472d8e5a004a395c72b0025))) (q (q (ReplayFast.packedGroup 6 0x42e685c8fee9dd71cd477387370f063baa8f8c3d71ebd47be0fa906c8c0310a421685868bf718041fd85faa3db103c057446f88de149a2fbc56d081611622f8c5f10bee10226a9c6730d41352e6a98d4aa3d7192c15c48198c9620628f4c1b3055d479e4118660a3cb0bbc8f1c645056d478610481cea3bf13c43644879883621e47a641179e123b94113822307d2003408b51dd8fee208280bc427202e3dca76dcedb03751ae635c84fa8dab19dc36a502b806e012c815806a857f0bc432481c50575014e0298055057d476e1b983a8a3b30bd44374fd388423f4a8ebc6c10bb53ece1188fb290ab21544298032a3ab18ec3345189a31214328e9c81b077a1f2a8e8c25b03ea41fa8e7c25b239b02dc8e5d07d0501472629d8ff39fe610da8e3c25b2195471689a91a8a3870114158820b0395432e865881aa38309fc1728280a37f090479d51bd82aa3faa8ddc1a11df13f9601f8fe4a3731afc31351b788e2161416e51b5848245728d7cf7504be46ba89bc82b1dce44da5c3c425170d46ce12d91b1905646be83e827ea35b3b9c3e591ab87ba10d28d4c541086d469e1ec8fee9de3050477850df8b66437a8c1c73d0871025602883d92306025215ac2f3056946963e78739020601b27bfc4291efd468e2369146a343015c7af4f65860e16cc7b2519f881a02aa8cec0c900de1d7c3d680db0222062c1a04f359e6a13928cdc40d003202ba8ccc4010065429e8538430a32f014c0b680b29f233fcc21a40699f2201a28cac7cf0e72464e0258feea32335fc11d8e789fe73fcc3e6518f860222b279bc0151e6d3fe601d8ff8a31b01741e7518b8aaa161a8c4c7f90eaa02ca8c3c3dd230b106c025843523071cf40355087a10e1f3a8c0c3ed015545fe2598167022940fe7738ec69df701441ed903f1df545f61188d7ea2f71d0487847658eca45e63c48228a2ef10340a880a88163059c0cd876d0ed61d7c77380b701620f8c0038112a2eb051c78b5173840606940e551718ad615a4313516fa1f243c28b6c53322d7105c21b50bf87e242fa8b4c29b06d21e9a8b3c17116f9459620c8436877b10841de516390761b527e9c0571dce1edc7e980b4a2c3073c0e681a70566189a3d2c5b1047a0c1c1f587a50ec61e2408b800d21e5457e20780aca2bb0e241414f9589663e5277ac1470a6e12b477a515b846616c421b910590021722831c4ad0f863b9c29b900502e2012483143bd8f6e3b9c02b83bd0166116c882515980a20efa8abc3e504a217228aac1451f3f13947cf87eca2a7132423980cf08951ff61d987fca2a31adc2eb50978816425a074c0e91019402602f9008a29f00f404e88ed224142f60a890bca29b0b5c10a514b81060bf408551498a8a10e286ec04b083601a439c90dca28f12f42148524a28b04e441f51438096106c858d0b100d120a641484a091ef23dc04e4f5b87663d6a8a0c13f1cf144fe09f819c85f30be41d4513d8f2e2722054c0430151406600a901890fb0be443e83a8a2773c24111512f82ce044252ac31f14a92e5621083bc971b106c2194b8782e63b7a5c2c14916ff09340514acf8c5a1982565c4ed0c861b0a19ecdab0ace372219bc40d02aa02ba195c337067a0cac5dd433386660c9c565831d159d0c9e1998321064e2dfa5bec04b1f2201aa59fc173060e2cfa566c0c9007a44bc08b4333959a2df41998b86866b0cd45ca8b85063a2e3219ac335170e0ca45bf433586460cd45be40ef9ce2092472640eb81de03ac0195139883602d2486c41b0096243405a5127a24a449c68951378f9610d241fcee51dce109441f51358ec61f42899c0f5006544c62c183d2a25f1d8c3a280a2a25b192c15d512b883602da5aec56716b944a602b84210171449e1ed8e80a24b0f5c1ee8d10a21f106c21a510ba21e442a88acde10192445258dc59916352f3e2cc8bcea2471ea44165121882a10d288fc40307f2447632c86570bf1446e025806aa2330f7402590daa22f0a04787908d8f2e423288ace53222236ca889c56718f944467f188d39dc6234a887d10f16e61684604510f8b4616745b5510d9ea60242885cb6117d2167c5f8510988f20f1425451078b5610643d14879809621e2882c1630a4d440e2f58112a1fb152c87e5101895a105c3e050ff88fa0f3227fc057077d13e627c83f109fd43f62368f98a07704ac81d50f58e823b9c87a809ca1d7010c87550fb82aa02b21dec05707793e5e2598f96a1f323b421b50f78e8e1d4c04f90f5800202ca879c5b1045143c601e90b2937f01441de4757820604ac06480dd0eae3b9c77289bea1df0054876c151015d43ae2079012a1d30f7c048848b0799177e42081ca8baf175c1f985dea1cf07ac2c450e58992048a0f2c03312a2079416e467b8cf619f420450e386da1b4a870c0150046074a86fc25d044d2fbe33b883897d718bc26f86a097cf01741e6848501192d8e1aa82b896bf2f9c5b18b5f0b222d725f3cbeb0b3e16645f34beb97de16545f550dd8f9e10d286dc41b086a42a405a50d98b72176a86bc6790dd5271625689c4a1ab12f4869c42d0811434601f8251013d433e000809ca19b106421a50cba15225e2864c53308613b4e36e8ed2a18f01447af9093012943161c086eca12f153484b50c38b521a2c2ed50c1808e02aa85fc4030bb142f626184f68a93) (ReplayFast.packedGroup 6 0x7960f281e905b92e0e1568b829a0308ec680533b847639ca99cc2d904e94cde0bb82dca66b4c642fe5333880613f2998c42500d14cbe2b88fa6a65b059c7ca4e3b846e38ea0c9c189032601a2680c2371a014cae360840b0bb94ca612a8290a64f0c14345835ca64b05c48335323a6360a4414b83711e260be2963c577258d4c861ba85fea63f050c739531984ce4c6298ed23706320d6298dc2a1054a072a98cc26905b90d0e3458342a5a70a8496953178a963e627a4c09f0e821f3439f8ee708363d2476f818d17194c560a98fc70d994c4e18390f3001a0442988c3a1051d4c3e20d87cd0f961f3c3a08ee70e723d3476f81851fed4c3634a838d06854c2e2678408a6131a2c1ac530784c63d5a982c69325694c0e32482b8a60301741e852ffa01211dc1e952fd8d26171a034c04b00d14bee32b85faa5f31e0c1124f49932a3d247fb52f78caa195c39152f58836422a979c23f13294bc621587250e42199c36f91b7a0120f348db83cea5df40243fe45ed8d9e17b2976c263107b20f404f52eb9f82049a7dac09f0e8e1cfc3c48ee71f6a416a974c2690dbe17ea973c3070272045c7d745ed8aee17b2447c457111d3cf63498f3c8c9f193c32885e6a5cb130c0a984faa5c704b47a752078a6e481a970c4b9119d4b7e0f0890e83ab0d8c0ea494b82961a4c4a552dd876e069c019509b8a96426a58bc59f162d4b6e0f5858ca5b3130c09352d78c8215ca96ac2b106054b4620c92d09f2310647c852d385de0b72211c42324bd437e18390dea5a316ac2f452cf84ba16cc0d08f7682771a7409d84e4a417482c21a52cd9002173a965c371074d4b260fc906c92e3067c4b85259825e4a5c3b6875f24b13ca60b58f2920491e563b78794923b1f3448e52c784aa17ea962c685062d4b0e2c283d2a58304bc92cc30724b14afe2bb92b6a57b09248ae52af87664aba786c5b11e194aee1178ef8a573097494252b788da0f4a95ac5ab0b953db6124869d028e3db2959c6e10d114ac61c4825d045e0a02957c5ef21a94ab601681d2a55710ec0ea52a98e66207a136c2d304d9417e784905ea54f0344310856ca54b1e0c82d52a3819600ca0e8c2a1054a0742950c5411cd14a7e2cf8a98952f166454b529d8afa49f212cc20b04060b7212bc25704b21ca294dc30504554a6607682dc9e77092479d529782d64a4294ac5b104723e12942c22f250949f62d9927ca52700b40e55291825e3c5a947c2491e7d1e8611987a0919f04ac46744e38966138a940c77d0b991ebe3d7880689c704c427146b1a502153435286b1111e42f2876c40d21d94a361c9853d03354a2e2a3840d097a055427b528982d612d4286528791b61e423d2c12f0f494a161c4812f060e0a0408b878ea507130c0915281881a054493fc54d24e549f612e85e8a4f70dcc1d2527987260a0a93bd10522d51afe93984f70d7e3d2a93ad2730d623d2a939c4fb09f2115c7a552718286066a937c38d033540a60e490289f8f00647e3526d85420a940e9526b87e2100c2ed52698d82175a845d08b0869499e32c83d2a4cb05147d052638816175420184f4a45f0fb4917526199e64094692525f896a1e8a818c4ad0b6640c292ec2072481496e25984ad1c15496625a816b0229495e15082a306bd495615382a3024925d629d8974a4a714e421952518a8a39f27e0c4cd1f8145ae29d916aa49f0fc420185dca49b0f543fe524b8f9a45b2924c53b082e43e2923c64510dd491687c809ca487007401881caa4830ac40e6523f87da0fec2ee42b78c920ada91ec60f0c3615c291dc45509f948e632d80f905b948de1ac811b06c148d635b90d6a4670bbc8ed4f5788463d5a607c57d0da2303a918c6410ae1488e3688a9ca2cf0f949114f6582763d927d8c03f1f613e362108f8c9f1f04c47c74eeb845a3baa80bc263202d43be212916686571034877432786560c9a874c05d21d1209625a8824959b04cc56650c787ba431a5f3c3df17cd412e214904a8bdf10a42f7517f826245fa3abc0390ead45ce20780aa8dab01148b944ff884213fa1b5c36b0da944c62159130a1f7103487d4bef86d62fba801c4c520053d8609b8f60a37b10348de51e586a24792896c2f322592d8e3228b62a45f0fec2ed522d8b6608a28ebc40b23ad48ae43781cca4530bbc1d652278d824852912c4ad0a19488e25685330bc645b4458850ea4431cac3a7521f8c9215b27d1c29f05363e8a442c8850bf1478602291e08eb71d6c3a28922a43b14fc21b521b8f9a443a90cc54109c5485e08180daa2b310541ec9158a06712f481952158986054c27e505380ae414a779c0451de5484e08380909ee346a44768f70a42347fc89a9024a05b40b4780520f8852102283cc7cb1dce1f343c1825b20f220aa906c41b0f9a46a23c2c5b1214d1de63bc8784a4173dec3e650c9882e4322904c04b2009481e25684e48d431ccc41686a0939b0ed44e6502582564092902c00b1fdd401e0959006a13f00ec84f52038fca236c27183e90b91480604f900da01a1cfa84fc1f9213d47fe29d8438a3fb40343e551fb87ba10ca8fcc42520c5421611b9084a30b07e41ee803b2309429620d90a5214142f620690bca3ef07cc116804b00763bac03551f584b6106c21a90db0f9a00243c1905ea31305c42128537095a46228f9c41b2141)) (q (ReplayFast.packedGroup 6 0x31c415182a7024e12ac26487a30b623322365ca5b1dce2aa410d841b0d9630ac02593a91dbd1b2e10d8c3d15522cbc52d841b0c3e185416082cf183e053c08586cb1106012c61148839dce0a8c15380b3200a058c09384ab099230b46488cc90b621a7408188830f45307e10d8c1d07ba3074025908723e52cbe6368c7094b72aa439a87cb14b62cba60bc3dd23e52cbe4248c2b1557012c1ee8fee94b72aa461e821b0c3e185405d8c7118da04a40a786cb194a32ac2a087e30ed60a849d28c8b03321a7494480d714b506ee0d0804103752aa661e821b155125ae0d08041055a25aa554d39b18e128161ec8ff08437086c5024a079882106c65d4a0582ce106c0648ca5238a3e5245cc0431f05212620d91a887d7106c0b38cc31dbd086e16582cf021a05e461e8cab02ce086c0aa812b1561086e206809702ce0a8c10d80bb0086281c8608f83060e31ec64781a104eb01047c6421b8836086c1838c8a8437059c151821b183e3b7c3a6875f04ea04ac555427582520324088421b847a2cba058cc8905960b3c15182a1217230d4086817918a230cc20d816704ea02c4205821b0d820d7c1ac812907060e8462b854503361dac7738c54843704341518c3b060e04bc0ab8aaa81634d5c61c8167083604346248541026202c40ac8aa8816312cc0b382a326a602c48bf88b90ec61d441f5821b016d02c6259813102ce0a8c150821d04323d8c05887e307064c24272427598a230cc0b3841b05960b3c166810d02f20a8c05e8c171092281c76f83070eaa30ec501821d0432281413a85b923ae312425987c898a3318c16582cf021a05e40b3841b025a248c39f8ee71dca02dc05980070222086459c4c419dce3b942f54c35a17232246578c41186a314463a8c5b0a82106c8b74c5192461d043e6816305460a9c09384c918a2319c8b68c6898a3106c0b8936b198d30d60b182a3054e30cc61a8171024e13246284c4198d630cc61a8c49083641cc83b8edf20ce4eac62050778a821d44773876f0f963bc48f993ab07ae3102839cc3308360b2c16782a3054e060409383f118aa330e7738cbb8f9646a262ac6230c2a02dc76f8263182e31549ab932e98d70b2c16782a3027a248c39f8ee718d631b40bc8c5b1556106c05b8219155131b616582cf05460a9c08f907324a931ae49187410f9a1d143b7873f1dce04f416682cb054a0a8c153815902c20264636812707fe0fc42648cbb04ea31ac20d80b3009200cc9358353051e0a4c03e80bc9977436435b89750a9e2d12636c13d12461d143b787410f9a1cfc77382cb059e060463685b905960b3c0c08c630c4a185422c842d12461cfc77382c1059e106c05b906704aa17fc29186dd0a3632ec82c879f0216129265dd36b197531b6635841b016e419c9d68263198531ae15182a118ce31ac2a084192492066c63683830d6e0d62657d0b918e24e340a9907718c630f46578c8b083600f413185b3047620f29d6c623059a106c059804920954eae82c8c16a0ef0a9c15184c3024e058c04c939f18c630f464a892320ee1cfa85cd0b919114ea6802816327454e9e1838b2ea17343ac61183dd21d6318c611841b009642e49d2c2a3054e058c0b3817118e24e446535393a00a02cc9c98c2ca7470a8c1538c752722331a9abc20926ad4e8631182cd0a621514659846d1f32412a9cfc40b1fd14e761d0883b8dba152c39047dd90761f7423148f7807a23da7c1c2a5054e0ecc7c1539b82a24e329ccc41507b2014484390a0a72f00e4081939587ba450a9c9c16327231324093538f81923e3a9c6c4c324a9495e0aa86c124ad441e0059106a71704b46f653898ed60662944c14725114e1e03385a11eb14e162ac8588a707066491287c30ed53e461ee8f90a70305046bd537f890a13e29bec46926854dee2a58adca6f31a5c1c687068adf085c8c5856f039d4dde1fc84fca6eb16f418c4b83846a2e0a9b9c68b1e4d4d0e06793428fc31f844015371819e400a931c54d0d6a102c93190bb0ba946e620591b8a6df1ad42eb536d81923ec23f8c16b204a12d43f847af827e0ab412786950f5d2bb61568aeca6d715048b75369896604c479e4efb807607e477d530d801a08aa3d7d30d0f5e173a7d2cfa51f2d4a2634e84e69ecf191415e4387870e3d9a218c239086144169449024886316c42b3910508612dfe09c8b7ea6cf1f348b54b7f807e2dfa971d2e322d54a2694487670ff149262a28436a24349244914f5fa242424c7af5365847208fc6ad536391d206c447a48058ace04f44025361834248b23b2c4b5026a0c1c0d085b3046a1d94798535f847608dc71141bb855a06ea76dc7770ed905260a482ad1db6028a9aec8011ffd41b611c906c8f8f16943e387cea6b708f49894df19be204429acc5b10472172261bcc37186a0b72918c3b707de10042ed92310bb14d5e022931aa6ab08d46b847f18ebe1fc42875353846a30ea9a8c3e90a1d4d3e11b8c86a42b1b042059215091a46e29a6c13d229d46e636092e4900b09442d588048d5b1ab48dc4e3b847e38ea4bac54112e94d2e2a18eb4a4a349447395349a1f2027a5f8cbf117da16645b0411582220454006934787d208a26f9c12d028637ca9a2d0730249486e3a0921aa68711542255341897a226299fc20704020b722f5c1670bd63e5299ec347024d) (ReplayFast.packedGroup 6 0x10340a884c3124e3fec2ed520f82e2331a8fec4192351471632581d2a28f3c243ff8ed8a123150484890a082ff151c25e846d0ffa22648a3805f80be05fa8ddc4f106a61b220dec03b00cd06de0de8005036d46ae3af8783262546768948ee104451ef613187bca313188430d84ce8b9b1f9446d85cca2ff00ec964455d806206a4310861b0aba4c2a5b5d17f16d616445b7517f8b3e1664602516f82e62df23c5c78b0fd9458620d85eb23e5450e2a08f3523e544de2a089a4a1ff10940a2901aa1eb015c84350cfa126443a7ebcfd71dc62e1a85cc14b11ed42c69ae91649e4f0144793508b87b6407a78dc2391ee5324622b90329777024c047805b020d20e6339869f224620e2178c2a105e20b725d2c37303012e7e38486e6973b0cfc1968bba87f70fe41fd868896771be45b94b3396662e7459a850b17492cce5cf8b330a062cea5cfc5050a0e2e7a5dfc31f06720cc45df4bdf97be3c6c6488be0a10f47f48ff507d81861e3283bd005215245aa7c0c16b1f012f7e3678bde841b109c1065073845a46ea0d3c569034d41ae2078c66a0c712fc9a1506189964df2825c13f2339411601c904483a307448b050478806411a81fc1030ed140f6064813704b6444280dd06323121cfc8674ff1a2ce02da7dac6d70bf13e5602582632271231e02b86dd085a17fc2fc82550aee231a3d1c4251dce1e8c00590049f03409429d812b0206406a77bc4af1ded3db60c782808bd71f342f587ca834f069c2afc5830abd24763a0891c9ed7150401c81031e4d3d8e3a087cd07ba443a7a4d0cd207e1f2a79cc54122853c9e20a83d921613c9612281b89df322141354e278bf222147a04cc9872639f2663c42720c1330e11f92ec997f17e413747bda3421ef42be85ab083e17a265dc0190042023a657c0230036023a5efcf1b19222f7a139c37d04e5324637c8c9097bf1bc45ef4c918dfe3052647c28505ee4b2a3b4c1410ed132269328145207a1fb400087492165321e09e89391245321635a8f26990310b42fe4c7b8496096c7da4c79a0b202f263ac4c901320ecc9074c739dc208aa2f5c75f1dce17aa637c5ab251d31b605b8ee3022131ae26284c7080610b436e90d90bb217e4357906a98d315048d487cd0fca236c7b64c678d6e4362631c04322e52bbe119825b1f024a1c4d04aeb829e3faa2adc1e70ab6162a574c16720cd17367b585cc8b7708b49674333a45e17fa193c333064e16ec574831f15d516ee198832515dd157e2dd855e98b7124c87f4517a54a1d3228ac5170a2a102262bc045039e0bc412c8f532545315620586b521b131461ec8415216d26d621689b49893111c07a80d08d73153435c478b8ece1e2c79c4c4180fa327261dc25b12b130e60fc911a986b001477c4c3388362dea618c42d1c4d30be0259136985b16e420590d4985707d413f4c29809602d43a78739164d30760258b2787ba3c12554c27f0f2e1f4c8d549519df20974107c78104fd02c620d9079086d01f603e80b1041e09dc45cc0c11481188e0968fb2854b3c940cd420f816230f4118807c8163083c36580b1054a2aa492b8c9518c631c4652841500ae4e3a152c07d04ee0b2c16083a504ee0b34165826b1916318c117838912a102c610788b918fa010c3118615054a0a8405848b980fa08b413b82cd05960b3c631826b04b64e9445c8aa902f22caa45cc27705960b041d28c8b07122de2107cc2311720b04166807d04ee2c9c1078c7d03e608b450c4b37825631c2593c04700fa09dc16682c1054a0a8410a81ca9553053c6364a5b9dc24a5204ac03903f60252501c25b2231254612d8b78917301f4459c2770185220e83e8f3a816315b40e9407d991202c403e46cb812e22e203ec07d18c5086e01b83dd211501f610d807d11061b2c4914883a6ae220c11f8c86910709449a741938f9a43d43e5407d85960b3c0c9810d02f2086c09681670836028439f87411dce3b9441f87cd0166419c0038113095601f42198531192a2264653407d8436064c09680a10d96106c0b3873f1dce02cc0249067107e0b2c167810d02f2220c459807d140522ce3118615110601142b983d505422cdc5968b27036232043fe8c84910722d445989508d97064c0b3821b025a1cfc772841b1dce02cc00381130956012483387410f9a20fc43c8c29185a493420d93a10865064e10d86cb00ae064c52d8883006e0f647a448839106307252dc1930d96015c10d841b15521cfc7738a5a95532aa4050812918d9220e20d8c6d0252028439f87411dce1f34059900502c62cbc8d493a283271b2c10d8193047e30bc9ab934e8327106c01b83d9261e486c21981931e991b2e10d86cb110631e460e8c1f847e307a441c6cb0436106c31182cd05960b3c636812912461cfc3a08ee70f9a220c11f8c1f185230cc0248c35030204744248c2b08da1ff482585471f320f548a48c30986b2cbc8d48c2a98670a8c1539392983f00dc1ee8f48910730bc0258879200a058c4414aa998f243449ab8c6e8d971b2c64a8aa918e22cbe15182a725b12aa616582cf20b2060252dd3a50165220e15182a718f24e4466446cb8436106c9b58ca48437086c61e809714b61b2c0218f831106015c64a4883812e010c7c18ee708360a8c15380b3200a058c4418c73272232fa441c41b1dce02cc0b190050762)))) (q (q (q (ReplayFast.packedGroup 6 0x27fa0e8ca6303a20dd45b882f30e260eb454082a1040a1dfc108807b141b37cc15d421185e6126c50641d180362dc453182f303a218fc1598210952f010c19b4a8180360acc1798a6316e218fc108c49b0a9a0a841088397040a442a108c3ad05a2084488541d180360d441a78a6309222dc478f834505e60a8454081d1057528b61fa8a9683a3186c1db8621008a07445168a15152f101427e4a819e962a5a53fd2d30cb22d7a531c2f30216006c1a7835109f244b40228a6314d3080c6f94a6380360d3c1a884f9225a011423f8455092e125453483f9080a0ffc26180d1142a298a534c01b069e0d4427c8495092e115423f877f225a0d1427d83ed0a4a29a45d2812294d30fd41f6804501a228b4531cf3725ba29861e689fe945b0fbc1fa8a15808a01dc7f04a13808647b2506c8a3057522a662480d108861282451c0451e6e023a44bc6550cb6141463b8ccb1146225a26dc4db14fd04ce09b81331b2d228e45188a9021e27d437e89fc915329a437e8a629147283437e8a14912f27ec533810f14252256419882d10461ea444a8bef154228b45678a80912b299c50e8acf14c11c6e6c9812d1c25163e0a590f11fce03821b4c01b06a2175a197c44308b101fe0918c4880370bcc00d807f05a20e92184c36906110ade8f38832814b0cbc6a9407f85e62c1438d80a516da163c0ab801b056e0bcc1088f1500fe01dc04481c5037e225444b859d115622a40194897914626ac0194895912a225c01942b7814a163c0ab8b6d0e364c3c16a930b23d60bcc592864915f20ada592d10b10e21dfc00d849b0e3a0eaa57cc77f0542071458088930aaa2be2316c9f10c5a27ea56ecae715c61bdc56e4b2384f2278a58cc62d0c5e2c8a57fc7b306d5163e3bf801b15fe163c5b182b9075618fc6aa458f95fe10342c74acf85d62b3a57ccaf90b112b0e37e86f31649275658c89d4952b2b0c54a4b19963216847e64b199632168c5604aff85e602940ad82b510de042c023863f0c922bfc053914b22152bfe0238085014d163e7f582b4814b4c3c1b9801b261247ac05283f30806048c0938b63057200641d58649056a408c0b08aff1f8d029698783730efe006c984858f07e2048c0938b6305722dc41d586110c7e192415a80a502c235562a6871c814b00640528fc701120eac1f68d550e39355e51b8a430b3a28fa6aacbe716d32054404458f8efe006c2c78b6305720eac31f8b690e392dae0588dc496d3006c2c78b71056a0ae432480450c7e0eac24d854d02c2442c57fd14b015527fe2c58b5e8a0f27d44f0850713fd285e29d8e8c93ab2da457f458fa6164c24987837302460fe408f802105e621bc324863f0c2221c43bf801b0bfe0eac38e849b090a163a38dd30f06e64c2c3bf801b26120bcc0948a1707561c6c4ea811f024621bc242802107f2100c3088649093617fc2c7c3cd0b1e20264048b6a950f103c2ea49d5a3d6006c3bf930b142e0eac38c89d516da1c6c1798129012e0ad402380af014e0fbc061808300e24b3c54349d58252352c78f8d490bfe275420585da9a930fb49bb49d59aaa35d411e812f1aae27540a18d489aaf050c6ab4d759c9608cc4ea8df5025a35d26aacd551cf14c4e9898147025e37ea989ce75026237b2543d10b010a030a50bc01b07561dfc4388a1694f714ec0584a1785e621bc31f871c941700f42128c7a89b704a453d84da8a170fb41f8852a8a0b142c2828a170a06282a282c5050a0e2a1a987c2f300360e92985c01b05e60dc41d252ed84764b9a96cc37302f907a61b881e925a52db61798b6ca587018421592c296431bf45904df3834a073a6aacdf31aa9330e21385ab19853c7e1f9933298172664739450b95222a0c2858a0c97e319545b7c6570e391a5e34b8f451cf11a5e34b86951d31006e179801b160b18fc437401b85e63c7c00d886f02161924042910a92132c145f885970b462dba443c8a91212221a580cb1f16362b12563c373158d2b0e58085970b462b0a580cabd0b322c0254bc44b0d12189a3bfc65706ea4b4a00dc01b1e3e0a420ffc2eb03fe1dfc330401b80363c7c58e8a9714512c761b8865903d64b4a582cbf11816166c5b94ac7962a05e254acb05158e166c58e401b80360ae43248a948037006c78fd2d905692be621585ff08063f2c78f480990122be45f652d984122dc6179810a80372dc400d8c0785e602140854b0f961e271a17cc03d25e9006e15a82f900364bb217cc2b50ac2073c0d28c0705f20b549914ecb82c24b640ab4d55825e3552604c23d1add301e1508f130c1a0ae25b8c56122152da655e859f16092d7e5b48b5e96db21bc30980d096d32da42c985a10b3a2dc25b4cb690b2e166c5b64b6996d2168c6034b6b97d230142cb8c0895f316746054af195e22bd437b8af8962b4d1408f4b0f8b3e2372585cb6b1d96302253dc4df09ba29ea559c54b0e392abe2ed856c955b2ab45578b0b0a162c52557c5070a0a2c3a556caaf155a140c559530985e60dbc437860f062529fe26d89f509b227c226dc9fd14fe136c54752ed85e621bc085864923c14b3e81482b684e7078413952cb87ae206c8498b94a593059c41f9388a54b00dc9874ff188361db43b591011dce3fc2951d17b0f994a3e28e85f8a037109480d528982e24cc2867c05707ae433c8f852658b72) (ReplayFast.packedGroup 6 0x7240e18649054240a4203860d056d07661b58065069e0eb4969827703ae07645898abf0b462bf20ecc34f068a08441a78351068a19b40ed8b2103fe076455a43098036192c044834f0612006c19981ab0c9601940538089069e0d4434041db869e0d445728ab703b6163a0ecc21915ee076455c468193ce278c4fe862d13f627d44f2827903b307642c7c6fd03fd0cce03b82f31e5508461088ada857f0a849698f5303dd0ade34489cc814f01dc15f849100360d3c1a887930cee0bcc03b8f2b0f26006c1a8926b09360d3c05384850392042c340858f01120d1442e812312120adc5d28b1d20b20ccc8c5479380ee19242b68077093602242aa89088eb704ac61b468195ea02ec19b80af075a28342a746779e3e475a0edc351069e2b940eb81db0efe2b7c57386590de22bfc969458f8112006c1a7858e8cdb2c643158b088b1f126c26ecb1f158a168c581436b86e20a241d642b78a362e92053c2b7014e1244044801b06a20dac60884df17f10dae15b80a7003612441a2835106d62c7426e84df17ee126c2cb8be289bb303424d859717e50dae1b584df175a2ee410c8bd286d72e6c5da821917950ade00d834f068a2bcc56c82b704322b8215bc01b069e022458f8077163a2c6c15f8ac4814f006c1a78345056e2bcc15b864b014e022400d834f04322b84184cb1d16010ade00d86ef0636137415b836b0c5e19dc3398d53106620b441187a90f660c2438986ef0112006c18d866d168e163c609466d8dde19b233bc2b706d618bc26e80a700360e64377808900ee0d1417986770cb22c7496981d71e56042c0d580650d0207fc5e8468184f22eca33bcbcf17a10dae00d834506a22f4c37786810f521ecc1b5801b06a21c4c60a436b80360d4418d867706122fbc1b5810d0a024b645a44681856e137400d86ef01120d4440f8acf182119b61758660856f006c248835117f6124400d834517961374248808917f2006c377831b05d618ac15b8d5289bb192c24884dd16c9192e15f807689bb006c1a28351063613722c7cbef06d6043428092d889bb1c4c377854b16a61374086810f25b22ca226ecb7717de19dc3d5883517d62dd2053c71300361bbc248834f068a0d4418d854d014e2b645cd885d021a2e2c5d68baf09ba448c5f744dd8c5e19b2053c2f30a96006c1d0807711aa3cac0e4810b0c920d3c1a28fed014e02bc03883ef07e22e948148123254d0da61ba86ea811301dc24f801b069e0bcc79582bf0392042c0448071154213741b48fed015e0fb41f988410c9219541cc92d310e632fc5ad44dd86ea1c441d64369803601dc1798f2b093e042c0448aa101810cce2dc833283a304f49c0408983920afc32a82a114762eea040c6811e0501ee74b814b1af901de0408497010244b400d82f300ee0e5c08582a90412125453f407785e6042c044801b069e0204896807b0c9607441a88491092a228c450832f00ee06fc0228a1510aa211426e885a85530114534408983a20da404482a90462298a154c07b010212546ab408980360d3c040912d00f63e6c0e8838301fe35a41548a3f1486163c0f882830f261ce42ce8d5700da022466a458f948628fc2cf8a18855307441b482331b2901ee040912d089a07441b482f301fe452c23f810b092201ec6f988190b1e0aa43bf8d691b2a313411992d306e614a45998d9285530aa401e813d0eb603822c7c819003602048a5912d05e6042c03d8df31f8e124423f844d06d20d3c1a280ff158e1dfc1a782a914c2163c3bf8529069e0d440a08aad1b32314c11992d315de0e646cd4a618a520504556858f1ad5206600d8081229644b4179810b00f637cc79b88191f8e4b74042847f069e02bc1f68a6095df1a4c2a18ba2947316c45774a0d87e20fb41b983750a5d27565068e98810327540e8801b069e0bcc040810b15ea35ec040801b069e0d4451c808100360d3c57c8351160a05044fe4b058b8a05044fb4aff872e396257cc08113aa0da400d834f05e6042c6bf8af58086029a506c5671c590206179810b00f6452c040801b15ea0e6457c86550c7e28349694af9a29602048854af59082442a516d1dd1aa519b60528beb0cda2e3a4eac081145a2bd409e801b069e27522c7c03d0b1d27568a589d495eb006c1a78af5145a02040a289ef13ee16744fd4a39948a279426f8a3895eb006c1a78af5027a27da57ac01b06a202045168d5703a20da457a8a9f0b8a3a6257ac0810b3a006c1a7813d13dd2b8e10488a2945b0bcc516810a95430e844204a2d8c7e1954040801b05e60aec0228a2d010637cc9698a3b87322102516c2f30c7e0aec32a801b0542228c420839904b1020600d834f06a2126c60384db003602041a78c07014e07445b883df1af63a3484a8e828a0728ec5228a33147a28b44ff8a47105a140c57f4a8188520f82040c2f30102042a531c23f1cd528b637e86f3176127fe5228a33148618ac6a94407880e4662306c40507fe00ca108caf504322b8a0e8c01b14c612441a8834f1a920d1417981d100320084016849d090a126c2a383cd04222e9409180d10c26188415d8b69039d084626184bf01a10746531848500362dc41a8834f14c6124451681d10c1a0fbc108460d80360d445318491069e2dc40e88a2d09fa0ffc108c6550c2e183416c865905e6126c15d9301142a)) (q (ReplayFast.packedGroup 6 0x15b2049c20b008a024c65782f3039528ae09e81411ae5288e1a7887494431c5c33a4a1d897a13ea50cd00907a5285609e812b1a9903960729168941b20dc93d49ff8bf207ac2ff49e7807e2e124f1c55b0b160edc01945eb883617ac21b44558d6a102c93185db24d615ac7ed8455212d0896125825b18f616c40028001044a3b84415491184b605c483f48e58ae248fa470c03f046e235620d9348915f2ffc60086ff17b122ae1ef85832319228e5478a8d0dfe29b2450d0f91fc91afe93986bf08aa1ab244fc65b0cb20f2a0bec2c70586060208dc2c3058e046c0be46778d8219da44ec40107de225c2ed489b8d461abc4e648978d561af44e647dd87ba409a3d9c41507b24282369c40d015d182611b90168c0f2e5c5e1833117a91816304881f0cc2181430387dd0da518263d987d90da618242314895883602cc85491f291231f943e090c309c922262a09396910f14cc25690a690e71324090485b820600e486e48458fd21f448644835940a3372419c20915c632bc04993030395208e2d5841b047e098c41e80050002076482d48218a1e095436785fe90330f5c7af47f7848a392a3f8c24503e646ba3e4d0672152206a3e2c1fb230d1eae22291708b0b07ec8d7406180c216141e7420fa0f210d2106c20f20e5014e12f87ff100e14b402987c50f321f4c10682810df645923d4c05d07be3bca3c9c5b1047a3cfa3adc5b923ad1b2e29f84388d6708c461a8fc28d431aac313468186fe19e486b82710d8e30b4362467585f61e7a336c3751e81192e1be8f928c930d54488462b869e48ca188c63f23b10bd608d8310857718fc17a82ba81f703ec899455181d6006a294c3dd2199148e20c921c8a1305548af450583f243ba281c5ab084e1f2227cc85d13f1136e131803f046e20f2244cc430d9632da203c4ad0a663e7a202c6dd07f7152c35943998926123439243978da21fc2199c12702b10cbe02580888613015c8f842eb9496293c37b8a50857f097c21391b080a710642d587ff0f8a193c40387991dce097c1068f01016e0a048e08367220e1424029867522c50a6e1c58280843f1e84470882a83ff01f465b41d99dc244e20c8c07d1885043612d87a1250e09fa068c7831f09029e84787a0814b165c4d740899dce44e203bc25b14b620c2038ca8d151e1bc4548401b96e2029c044807700360d3c1a2835100fe0e84068833300e2043405283f5080a1ae40c888e4821b07143778649063600bc1f783ff0d72101c092885d07f6226c45588af1122222458c8acf09b228b2052c01b00fe029c044835116de0bcc00d831b06a20d141a780770112029c03f839901a20ccc03881c3039200cc0e281ab0dde019432482a125a6075c15f8495010a122426d8309043e04340ff864d014a28ac5108a23143a18ac21d829b0ce6354c0ec86a083ff0434377830909b62a7c5338a7d150a0a6c339862f0ca610ec3508beb03b315440ec8894814b136c377859915360bac31581ff0cc220843fb89ff014a09e45328b1d14910c2626d89f113c627f431689fb13d6354c8ee8ace857f006c03f807701a20ccc03881c9038a023c1d080c083b3033c31384cd0db206040914079846608fc6b1407185e6006c199807703920714068807f0732029c044834f068a0d44150802100f201c47a98b150cb2087c54a40d180ee0bcc795801b069e010c05783ef15ea01c419b809700ee1924814832f00360d3c02180af068a2bd40388077012e0fbc81483f1010a01fc1cc80a701120d442508c4902460604291871c80ff029c04480770c92006c1a7834505e60ccc0e48309010a01c403f8097015e41c41f783f1075a40a41b980d102463124250407f8a0a140c18481d900360e5c179836b00fe0ccc03b81c30c96029c324834f068a0d44150852918b20afc09581410aaa35646cb9273162a033c27c45299af215145d045058a060c240ec801b072e0d1419982f306d601fc03b81c30c96029c324834f06a2141462282bf025605042aa8d511b122c5406792e509f317dc27c45059b0615145e68219176d140e09e807e83b3030418440d188860764068430980fe006c199864b014e022403b834f068a0d4418d82a11f3619b416a837306ea0e5c1848021023e217427c8fbf08fe04f442e84d10a5214142818d99046635aa184cf9b03920c24047466d85e6006c1a783331f3601fc03b81c90c96029c1a28351043e2c5465d8309892a13e40e8421f90ba13e424a808f00b604f43ad407f85e6006c19980770392192c0538089069e0d141a882a100fe11fc24a8309011e32ec563805b00ba047c3bf8529155a087c1cb88971775087e7cd83ad06e219b472c8de71cbe35ac6db8af115ba00f410f8f8c8cdb279c59189e486130bcc00d833300fe125423f80770392070c32580a7011219241a7835100e20c24306840720520d3c4434407876a0fbc27d845887f7227c44e902886130d141b581c9038619241a783510542110c06881d90612048c0c09059080e0afc2aa862707f61b842b7458f96222c8458f43fb87f61492203c65915290c2622184c308b107661b9928308b101fe179801b066601dc0e480a701120d3c1a281d9012e2bd40579071010a01c41f783f1075a1284814837300fd0766179801b066606ac32580a701120c2404284a10cb607641cb80c083b7) (ReplayFast.packedGroup 6 0x1ec13842cb8cb20b2a175c0170ba2174c7ad911f0729020604085d107860baa203c2e101aa011c01a80150d1612843038d8118a2052c74484070ffa3a82303c3dd218e43345f287cd0a661d048788d7d0ffa35da250c0d505c201140238035002a1a2c25091270ffa13ae6678d170953052c20344a185c2035402280471a3643349518cce81ab0b840788045002a035425087fd1a2a0f745f28a171d2d1286892918b1d062fb4157c57d1d350356170807d01e202040e48045038e011c01a81ab0ba219042b080d50cb20e5415743c9827a3d32157cd7b1a2a426474140d58d1624242fc85fb0cba2884209842b04aa44945f282af1af634547418dc5121a20745bd80d301aa18dc3a64395802e17442e98a651eb619f48b842e185c203c474642eb885a17e2170c045008e13a42e9864101e20bac22c8625087e01140e38047002a15a417083c3224e29948738e8f0a6e296c510828f017e2a2a170c3d1224d0abe5e28b9916c22fd45eb82e104fa1bec1988367072a0aba175c0f1008a071c0238035002a190464e8ca11af2052c1e482eb224e1ff474784a922e21a8c25044a9802a0064234844b07f20f32250c4ad1af21a2c74a85351f3d0f261e48a2102c213721e4c6b706a619d426e42eb808a344c0238d791942327400e80170ba2174c1758e730d6e1aac8b883c90946463c25042eb808a344c6508c9d01e20724023801d002e00642e885d30c0e0bac8b886a30a863a52175c31b1af20f2422584cb02be0baa1e4c45b088a11a42048e81082626fc8bd87b88787196400e80170ad217442e98601081219ec123c4c522e1042e263917081e3174c12383c3038e13ac48486590d52011400e80170ad217443208c411e96102444784a9094203c41e4858b058a042a2f9d1710a43223c80144eb8786091c35486b5008a011c2b48655115a0b041809171111e128c23484ea89e7395c12d8dca89d7449c274c0bd14e90f0e35486b5003213a427683c30caa22b424182c1089645c21e1c1c7048e13c4023801909ba285427884e90d823fea1bdc65509410b2e32a890884e33a3c68b881d1d09091e0238045017a174c2e88017003a011416583f90c3215a412390e70826006402381c904e20f5435486b501020dec8b8888f2006112c22d846907863a2c74292231d110f0e12a83c30f7e1d542758b7b1a2e34746078d1a89d7371c6e68c0f1b950f0e7ee89bf172a33a21bdc2d526710b2e32085d30ba2005c00e8047008a072413880150ad210243d58f4b24ce0f82123c6c1048e071c1488e4b0d6a072400c83f9059613c47fd83ab05d72d6419342cb8ba6174400b801d008a0fe430c82470d6a071c1488e59008e1b047258019039209c41e18081059608ec5d58baf0dee2e82165cd3b1ada098c17542478032174c2e88017003a011c02281c904e20f0c35a86c10102071c13b82cb098602fc7fd84f107560dec73e824714c2335a165c2770032174c2e88017003a011c02281c904e20f0c35a86c116b20b2a1e1c6a90ad2190432a849322e23d2c1bfc48708950b2e1d582ca848f091c52042cb8d82174413b85d3002e00740238045039209c435486b50102071c01a8019059639f41bd84e909e213b4240844b018a45c44fc813d187d0dee1bd837f04fa2f745ec86f717c10dfe5d58b930e062e821bdca6316a90b2e19384eb0c3208bc165837b171607ec5a5831d16990dee69a8cd719fa097497342cb87162e4a138c6b50d820b04456827105960b0415183a902ae0dfa138c2c10c4a0b3c59784c3271a102427984f10216129429083c308f102060e48045002e17442e985f307aa0204165837b0dce1ad4261861904e11b9e0228047006a1a2c6118c3d194a052c859901f0e8a32543f48c75240e329a1bdc2a3008e0dec35b86b50e1a057c1bfc32719150dee1658679008a011c00e8035002e1a2c3758271185a18642558cb3187a329409e85431f3d02062f986790cae072402281c7008e007401a80170ad217442e9864122e202041bd86190956132c3738f410cda3d2c1bf86c7038e0a3c1ea80450dd21bb45348cdf1a2e33bc684903d1a2929a65308db31bc23f5c7294a6183f628a2376c045008e360c6678a611ac51ba60228047017d1b9e34586b70d6a1c340af8d4b062a0c9c73b8e751ade14dc7cf46199eb60f821bdc6790cae011c00c8a690dce4314376837b0d6e1ad4975858902be352c58040818cae020454084088be731042e986190cf2195c0e385690ba219042f991708c3319e42b485d10ba6190430c86e50dba310437446198ba2174c0e385690c8218644848a698e1222b416182708c33195c00e80170c32180404084088be719e42f98b9f0dce1bb42c489088be7011c00e801714ca29a435b86b50e1224242f984090996057c6a584dc94d319e437482d10586162c456890894cf0b442c5888494cb005c00a842b079a11147f446e9a1ae007400b86570dd202048694a6396ee2cec37d849916cd29860fd81c716c207245a88a6116ca0364562835307262d5a530c493092a12345b98aa516ce034c3818ac506a62d5a3d5c65b0cfa1eaa2acc58b0b1a1564372842d0bfd162616886df0b11296e5b385a317fd294602e81ed0b15293e21284ad1ef9292e8068922949320dc8ed4a3f883e3d7251dc6790c721c243624a2d8c76))) (q (q (ReplayFast.packedGroup 6 0x186647d89ad0b8a272a17dc34907fe0fbc00e80af114e0bec1ce828b0566180433a88ad0c7a13f40e84601961e26b2159c3b7006200741d7856d0566072a17dc2fb0c320dae1d6836b0c021ee627989028c330edc1d982c505ee162c30c42fb90820bec456835f06de0eb23d5c0d310fd06be1d98e291c560f64681410f821e37b20d6d363035a06bc48c47198e32275c37d89a28e331c0437a89a68cbb19744e8870313451bf64e986f513a113ce27986f784c609746d946e78dfa251232ec6ff0e02267a30fc5a10b4626ba303c3b7076626a440a88d88c0310041db83f70766299a1a4c3490c0e1804373861f0c0e180430a89ad129a1bb4620865c8ddb10041f785da8c3f10041fb911d0c3d197647d8641112e2734647867f1206086449946158c2a271a300c60105f62532303c65d0caa181a374c59511b9197632e86e78b22271a32ec9c7070606341da865d0df212844d689cf0cae19e49188c4122e1189632b86791399029631280a512b918962c986248cfb25dc06b887a8ccb0ecc04383e08c6f0ecc64c857d196118ae1d98e710afa39ea312c59112c90d261a483b70766161c4dd461f87660edc2c38c99196215f44dd42a7806200741534619938e26ec30ac59911b90d261a483f708024474303c8410a26180417f866507de0edc1da92430ae23f62300c40107de22b43cf863b0ba9144e16086150f3d0d261fb86010aee0d2420085f9119217f488e83ef138e24cc2c88599135a237445e90d911f62534289831f191518061a48c4107ee100488e818d076e0ecc4dd88150b162c3c16282d113fe26b428983a90941144e20083ef076e00ac1fb8f470cf2209a1a4c18d08020fdc2898349223a32c21a4c3b31932195c32a82db0cb20ffc1fb802f0afa26f44e186f10df21b444e0894919520d241a98ac7130d14660838f508a27310444e44eb8a86151474644a9860e33ba250c9cb138e1bfc4a643eb8cf2273c37c89c6865b245437d8928831b0ecc0c68e8a8653108411242f58e9a1d7c3c1935a831b06346c18e9507ae3a548a7818d027a360a0c6ce95003a0ecc2508e59031a43ac7458d1d1b9a0f6481d81031c0643b474e80391e7106362508e5907de0ecc0c690c11fd602ec7458d1d1b9a0f6417a81512076380a17acd1d07b2373474e91950f650ad60b387c8831b128472c83ef003a12a405d818d066e02bc0a78d1d1b9a3a741f58e02831b128472c84a901760fbc00e83b31cfa06340578e8b1d4e347471a8dcd07b20144127908711e23a8c1ff83f711920bd4834418d9cfa12a42508e5906520634475892b06720cc449a8f67120d06361f7801d015e174415a8513031a1464275832d063e0c8c47f432d91de0cb44a9418d831a062c477832d23be254a2e8c5d111de0c9448545d1863e0c744744519916a0c7c45f451390da0c7c431418d831a062c4a243299cfa02ec1f7801d051202bc2898519065246ec43e85d1064a22d4479818d10c5174645d892f031a21a228cc3ef003a02bc30089331cfa14642e84601a376479448a88b710fa063443345d191fe08644824519865a23ea289c3ef003a02bc3158a4921da1b2419488e9124a0cb44834329865223ac19f893486530c9419488fe89d71b248f18151106d138632c82d505b2195c4ad44a987de007405544a180fa12a42508cb5113912a62508ea71b9a12a40aa814f1d3a380c26ec5410bd512a61d98e8b07de3fac03b8e34894309dc73e83ab0712253220ec7cb1dce101e131912a8793354409b8d8887870264261939e872b107402b817101660bae8078f16854f47542ef415f80ba03c61ef900a81ab1b8c8374081854e033c8b8407b858a21bc36a403585c200d200bc0170d6e03c402382e1006a011402380bc806b05844fc4017810203c402380350d16057c00b8e951d3a0e546c1401782be011c07880350d16005c7478d791d1a14d406a401782be005c1ea80f100f61f340f586cb1d2d01ee34585d3008e0724078801707aa0bac02287410fca01ec1e183c91a2901ee03d8f4d1a2d0f0e345813d13890bae6be8d7b082e12b429c90c9178e266c3e687e51122036427041eb882e494a0afc045002e31041f08015085211b41e183d2810303c42a7801707aa03c402280150ba2174c04083c307c210a495b40818a6200d434586e705d604f46528c7109663e7a00bc0f1038e011c00e8017002a15a42e885d3010207ac203815f05820b3445689090c02224c20485130799057e0af86ab038e02040f582cb003245c41e18909091e400a0afc047038e03c404081eb080e0b2c022801d002e00642b485d30c821b1c30f867b0cfe10a428c92eb224e352c0af8b02880f1adc38a816109ba0b8609f8a2a83d707ac02382e11af10bae0238c3c85c307ac040853101e200d434580d59d1a0354747427193fe224c2fc41eb810203c42a781c7010200d4023804504e20b841ee8a7500fa1c6438a890903d60a3c06241eb8ad2439c0f582eb11250e562548ea285c31a2c275427181e2011c6bd80f1008a3454040853101e2011c1ee8e97082e074447b40d5895a4552040c2e1008a01f4203808101aa011c01a868b09d60b8403e840705d6020406a80f10392011402380350ba60f741388d7d1aee12b4299841721920ec47938bc30f9a034c448427187ba09c42998be484e3) (ReplayFast.packedGroup 6 0x1a5e32a8639139917462e8892b0d2e241a373c07d19051b661ff83f70db21492362ce091ce5187e0a791ec854f0a9c018801d0d89181e4b184fd8b2e271a052c3b70766187c05284fd0c0e20542ce88de8d8722f42ff46b1876e0ed43584597876e0ecc2d185970d862372362c1cb075d1b0e40a89ba83df07bc08346b1854219143134697866223aa33ec6790c723eaa32ec3b7076617dc2c345e5939e17944dd42d985b20b3444d4599935e16644d4462591be164446c45f788020074015802507ee00bc1d989ff13c617e22e2c363107115ce4e389bb0b2226b2163c2c722990bb617686608a273a241eb8e9289fb0294303895f0b3a26f2190c40107de0edc31d8aae829301040a4425384a6251a167c2cf064106361ba818c89df08bc86f433986722e72276c42b1155137e2a3934084e70a1c13944bf8c722882030c42b00c112861508c5687d74bdc978436b8842231a1adc53727050d5e1f89274869712fc91d434987e231aa0a4c24d02910cee01e894a86430b1c97f431587e6411a17dc039242d0aee20c9248856f04ac79442b3a7361ac20d9c6470bed06c61db83b3102906b6177836f068a0ea20c6c40107fe0b541b782b6821f0a8432a840107fe18fc4e68689068a0c4206cc18d05f606b408781b303620aec18a80d9091e0d2a06cc18d05760acc0d686f501b10c5638c895712a61bcc4a242bb821e19540d6812907fe0fbc1db801d076a00bc31c82bb07d62734356867f024a02bc09e8d6f026a353215dc10f0c7206c40d6812905f60d2436486c30cfe0d5a0d9c10f10820bec18a81b31216254c08781ad02520d240c683b7076a0aec34b835b1e4218f41904315821e18e428986248367043c0d6812906920ffc1f78315092e13f419d81b31d32137c4bd433b835a03660d8810f062a125c49280d913010c560d681b10f56247a15dc3ff07de13ec24784fc836706b419d81b102520bec1b08f4483632104087c02f035a04a41ff810f024a285425081ac821f06b417d8349031a0c540d8836b09da19fc15d8acb021e06ca1b5c18d05f60c540d881ad0692253c4ab86f112a619fc15d8acb0642242a0d8c1b11e850c5617d818d076e0ed4790836b062a19744a786e712a50c560d6812907fe0fbc00e864309ee0c521b5c1ad02523b3c1ff802f024a0dac09044ed8dfa1bfc37c89d6894304a41f7801d015d0fae09483ff24aa2cda190c0d91279043e0c683b7076a1be4087864308b213b40d886570cf23104447410f835a04a41f7801d021e0c5605781d0821f06b409483ff07de13dc1f5812907fe00bc1a58ed502420c54250810f120e0364496410f8642043a250c8b701b2230a1f5c3b7076a0d2c32b8c410d590d2e4c280d912510aee322867f06961b120d9c97d01b224820d6c2bb05f60d240c683b7035a15b432084a0835b06cc1f581ac854f0edc90f41b38692063415d82fb114e0a9c0d982b2865b0edc51642bb8b8a06b60d682bb035a0acc15388a705f60d240c681b38942063427883550c8a204c0d841ad85f606340d684a1031a0acc0d688a7054e13c40d886570ae60edc1da8c410d5a0cb4381892109de06cc47e44ef871a388a196c99f065a167c46b432d876e0ecc40a8591132d06c60d889a70df2267a0d8c7030df6274a0d6c2b3054e229c1a4818d09de13c431c81ad036228ec33488d70df6239a0d8c655054e0edc1da85130d5906b627788a7054e13c42b9856105660d240c681b1035a31f20d8c6390caa0edc1da86ad139a28ec33f832d0362388c18e892f0df624da277c5730ac213bc33e88630cfa25a41db83b3102a21a233ec2a707fe0fbc249849909e913be159818d0e020a9c453891f133a13bc4bd80d7093a21fa2b9c2b3054e229c1a4818d10ce21bc2b989b312321c044c984ef093a19f2437c3af13661bfc4d74867876e13c443392d713261c0c4d74867876e0ed432a857313261bec43389b6854f0a9c15945c586920edc516884107d700c400e81d285670bec4a642a7854e0d2415983eb0ae623ec4d682bb0b8a21bc48f42b3831a0d2434b8031003a21ec15981ce90f700c400e83eb23aa21ea1f5c18d0d1621f2153c8a706920634018801d054e22443648355112e074c32083eb0d85225e1a48897069e23ea44bc3490d920fbc00e80ab029e23ec1d981af04723a1c6ff81a100823e346e441af9c6238b46eb82331c3a02ec6818e2b035e42ac6d54891854e063443ec2fb094121a62c989c08ae70edc2b942a78062007443482a710f721040e9486986920edc15d88690ae718ec2b9486990d226cc47f88a7069206344928331036638c443e8e2290d3229c1a4818d076a1b2431c835510d221b444889191326127443d845901ae25da448c355123e0d54018801d0c7221b40e9886f11f621f61d9834f0366053c7148dd71c5a12cc79e87e31dce2ba46d5486f9c6206cc47d486d876e15b2434c4eb0319219e62086ad147501e603c917d1ca920761a88f06869f4d941a747bf86e24c821b5c51b11810d3e6bf82371c610bee42c82fb06920d3c1d988fb06d602ec1f0912712c50dae8c8823f18110d3e1d582fb86920bec1a98347069e1efc40e82f706d520761a482b32486186440e486391c625a42d089b2903b395471881f511b91efe14582890566490c30c8e31035a232c46882191199)) (q (ReplayFast.packedGroup 6 0x12762d891472529125e98288010a4511f616b801b0da9117e264933d10e51176066917088031d043c186b287ff020409343f784c616cc51f43efa17e3fea1dfc2351ee50b962d8823505c90ede4698fba8233096c08c427387ae09ca1abc81b0ace4b32111d27f06ae1a9444784f682330c1c25a81731fc61d343af878304460462053c567014d0ed63e687cb0f063b9c81643b38f9a1f2c3c18ee71e02002495d436b8b720daa111c00d04450d8e3438316865b12b429984e486431e0c83942e7889245c2172d28103750b6632c92fa859b08d40ec42af846a06ea035c01d00a20f643e587cf1fa60abc39c83f9085a17c433c806b03e20a3c3868368858314cc85c42af80a23b9c3db9139258e4562153c6dd04e10a8e25e8548853f1cf486441d984c607647b9429d84c64462139c435041b1f3446d879283db02f44f241e784ba07cc116820c83c70a7414f872683ab078c44940e18f9a44da06fc0e10006037a0d8c05708423e3c0019000821f42a490740d9827a14ec92240d79e9e0aea057c01d03ce07b401940a58ace1f1c40d4031882a0efc40d402fa53e2a4a015d10b11262422012c5950b4213fa00ec01d0c5206c432a80a501b231044e68025135a21b43518493139618bc4bd4025803a06c40528631092625ea00ec1b101b2009400e8717129900760d880d908020fbc018801d076600bc38885f7021e176c196802b0c32074c7438ea51df638c2017c02512a606c432a80a501b20ffc1f783b7076a0ecc24984990cc6121c27a893d128a1c844a0843b09b23c8432984531d063294651892b0fae273433987330f5615ec2c38948804b029401282e505ce1bd40d880a5093e217a012c025070600bc0d880d90caa10041f783b7076a176406b86a701b206c4200802f07de176438480a510b219742fb80af1d4a1ba42cb80870df902be0d880d90e12197401780a510b200c400e80af039e021c37e82c111f502be200802f07de176405788fa81af0074655926d222602bc47a402f836218e433f865501b221b435182a70d621742012c025054206c432a863f139a19ac1c180a501b20edc1da8499090e1c8436c87ab1e4202940d884930932121c0178653076e0ecc2c383ff07de13d406b8e9b1d1232b4750845d08be14dc4cb892f0b0215ec0ea40d7814a06c42498499090e00bc32983b70766161c1ff83ef09ea127c4dd857d0af215fc6498e851d0614dc497887712e60d8c07392aa805f0edc1d9858707fe0fbc27a898f12de26244c584d9055e3a0a012c1b1014a216420083ef006200741fb83b3004a176c196802f0c32074c04386fd1d0e346471885fd1df63a92017c0250dd100ae012802b005e02940d8860f10da21641d98493093e1ba40438d1b1a2221fc4bd857d01ad00be06c840107ee3ed2015c1b10caa029406c88590cc621b44e68c23010e1ba2012c1b10caa03641db801d0056009401783b30cba278c2c382cd0dae09ca0d8c32101b20ecc23e82d9054606c4449860085470a8c4dd447d8dda0c82160c40107ee17e42cb82c0864315cc37a80a485470a8c190437b8492388a0d7c24f0fed02be11e80af0472388a057c3ef003a0d3c0578859066e053c11c81ae864315dc05285990dea1892160c23d1cf50a9e06c86b71916323444d42a3854e036420083ef076e0ed41fb86150bb648c432086b7038a0a8c88e85f711361c3479085d119150a8e06c86b705b2029442c86370c56226c15182c10df61742153c0a510b2199415342738cc62732136c3591ce1035e06b891a83df055435c418d89e625e2029c5ab00a61722052c96309fa0dec052896301b2216420083ff003a009401783b30caa198c333849d09061c3c38a89cd224e19742fb86890122144c2cb81e104e60ddc79140a588fa0364136837b014a181c33189cd03de1b6c0c6872083df0edc1d9847d04da0dec05280d90c0e198c4e687ab0b0e258c2899127003a009424b81ef01220c8443187b910b20ecc10480bb0c320d3c7ef8e8683df21640188025010607ba24bc47d04da0dec06c86070cc627343d583b312c6449c42c801d004a125c0838091050e3cba24bc37b08fa09b406c86070cc627341db83b3014a1eac2c38963224e007401281e101221bb42b6849686f7258c1d98c9507ae3272136c65b06f502964b1826d139a1a5c32080a484db0ed406c83b711360fdc4b1847d10b20ffc00e80250766183c33c91270ada17dc32e849709460244289859704e60a1c13645978bca240a289c3b30a25125e1d9912710b2020c374447d92c620e41d984970b2e325438c80d91d02271c31e847d139a1b64742853b1339125e42c83b70766191c24b91270106204c3d585871211204e38c86471882125c40989cc8c8f0ecc89383d70c8d218e06c840107de1a8c2ed47ab8f560362323c839003a00940488719193a218c06c885908020edc1da88670642191c3928459031a0bdc14583a523ae3c62433cc9d10c610041f785d50c323a42431c0d9076a190c22c86a5139920e606c83b5091e153422c88138c8e02923d5c6d70bed1c661d98c9912c60f5c65046fd850e4b7a1dfd093077d1ba64d686e9137515ce15385728a5707842fe426d8a5609b423c4573876e0ecc2b988150c011bee043828b042919fe151867f0d2d16662cc859f0b2a26f237ac66510b1) (ReplayFast.packedGroup 6 0x386c04b90870df613dc2d480d082cb0874074840d19f205941fb8cfa82cb33ac7d385b921b219048eb82bd170633b208bc21d014e03a404b8de91b3a015c87a8de70a4620646f540e9940a087420682b5022e03a40aa80a919bd03a610e840d022e029c07482b502ca430405d8cdd1832306c11e830710361f3413287830c69059620681e310361f3c39c87cd0eee1ba466d823912d5045e07480a7043a045c40d87cd11b62a5c8de8452822f029c72580e9056a10541d884e30b621e9425c84b7060e08f40958c5f18ba36ec86687cd0f96236c3c191ab022e4ad47ff822902d205940ee869b0aa60014305904b05561e9a31ad22d00122062271c0a71c9603a415a84150bc2317c62e843504cb0c1c11e85b102561f343e587832356045c114816902ca077400282650556412a229ccff061316c411c8ed8851b16fc44740e9843a103427180e903c7010c80940e9843a18dc184812b0192134420a83b119ce01448d3828d1f0200e439b873500de1d7c3db81e305f626fc8ac86350ca610ec2bd84530fae1f6439980e925c10c2609580c915d240ec1db874f1dce34b43dd87cb06122e548a48d3108b60a8c699463789c643ac10e80970c6e197404b90eb0c6e1cb48208dca8e5b025c875863719bd1976875821d012e148c3188cde8c6f04ac0648ae920760edc3a78ee70f761f2c18491491a36148c62a8d2e89c7029c72a80a709c6010c10e83371c9604bc04b80c91b662ba41db874f1ca61eec29183091cad138e0538e55014e087404b8d09208218dc2918e56868307ec95e40a7843a029c20a865d086a1f2c77384e3082a46f421a87d30f2e1f343d6878311b604ac15a8dbd008e0e2495e824903e21e84183856121e625c41a040a78cba170c0538415086a1f343bb82b51b560914020856723dd197604a865c8e5722cc3c6465d8cba37fc10e80971b42015c82990871bfa148c700465d843a0ad432e8dc9043a46f404b921104ee36f46e392850a4613ca32eccdf00860cdc6d58dbd03ea197238bc22f02291976116804122ba0ab4183904b0f210fde2be83f68b2f015c09a857f8e5a0fa48bc421d826e37ec40d87cb1dce2ba46e241378afe04dc0a0821d1bfe105432e8da100ae421c2cb90a10f961edc1848e01085a02ec0218541077210c46eb8717218108768b084b3082a42843e683b104391c9e02081348aff04dc2bf90eb273233ba2bfc13721d64584110d39919bd04de09b8de10afe04de09b82211bfe47d46d04221826e206c3e683b1082a12cc8e3821d9ef6372209bc81b0f963b9c27181371fda103c40d87d30f2e1f343af8415076242247b0815b22c2191c10e82211b9626848358dcc8b4b159c3e688db26b104de09b8de1026e15fe8b08db2826f04dc2bf80a79bfe029c6eb457f87621054259857f241638c22bfc81b0f9a1d7c7b083b1082a42243e9879703ea08b4393413790361f2c773813709c720c46d04137826e45846d5413790361f343af83b1082a42242d481371f4612cc20785c30fa61cbc3cb87e503ea15048b084e3236a139422784510d16177463285610b4a15ec2bf4727844209fa38cc04120911c5e1f98058826b04d406481a1060e1cac3b08f308dfb0f8450f43b780ae0eda37dccf721d6385a37ac83103424882376cdcd0546371a21cc7970a761f4c21c411582ce0c1c09781148dd3388c7fc8cdc8db7337c84e8daa8db308d48bf46b384e636f226bc8db04663dec78684d715a11a9e35986a71a0607ec5b046b39c3a1ac67fc8d088d4f3fe40fa91b51a191a968fa8e508d3f059c0fc8b7c8d2f07d48da4681a38e395233fc3af16b919ee8e38e6a854f10b4153436b86d61b1c332c42d0cc9198e2638408851b014401c81030cc6469a02dc38120dd016610487cb0faa3b9c3b9897904aa0a341c1819d01fe3d44011805900b63cdc0e588930efe180a339d1a71a1919be2a08415086d07a6011805903d2072a335c4c9262d199626385c10811198e3ac90068cbb2814677464b80ae3dac68d46478a8210541d88db322ca16cc3e687d321121e5c6d092b115d636f231fc40f1d3118f616d82d502f2261a13ac5470a4d034668c81a101a2395405d917704ea37fa068c0d1106118e63af8783022902a605d80a88c6f37847c08e528c63371c7c08da08c570cdc0d741ef881a07ba314c53b24b116662cc8e59071a392a312d0bb09e9186635d8c908c2b103436081551439181e1f48f3c8b9b093c34e81470b99180610691a887b3150405841df8176077a068c22d04b603443a641f784d617ea0efc14f15e906163d987cb1dce25e43db915903be19441ec8415137e1f3c39c87cd0fca42940b6816f00ae421c2a083b10076446c7fb81e303ee061480e43bb8ca2194c1dd45f790d6097c44145b78b6e1f022f8c01920e91796439845f02c1174621684fd0b2916661c48cc88b2f4e3c6fe4595885a44747818408831b06346e54587a562388a2bfc7e5026212cc84484e50cde1ccc416869f045a49e21fbc05707ed15e635590d881ef031c393401d803a03da2b9c01d0c95079600e81e48aa300742a840fb803a03ea2b6c01d0d0103ae00e80ea8a9300747fe4515803a1452250c01d0941148e00e8c2c8a27007481444fd803a19ea27bc01d21a9136600e8efc893f00747664409803a1022019c01d0065))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc46e1437b8726150c5ec435786ae342c0fa8d0686af07ec0fc8e20869b08bc72742cd85a2224c44242b59b6a08bc73942ab8b7a223a10ec1451f65078e7dc892283bb0c3434441b784120a3c1c1845f033a03fc2f8403187ae4d3401840598a42189a018c031219e078a018c059006236020c3c40b244d00c60f1805707ae016401890871af900c60f183d7085a00c425e854723a500c60f18057103208740f1805707ae016420a83b10556421c0c38c47189636546c9881b0f92436c01892cb0f9a1f4c0b1816d02de059c12a85770b02116c3f781dd0d9e1b746cb85451ef610f423087db0fbe12ec3d38671036d061e1eb81e3082a42843e587b709fe15ec1dd8b950f9a236c02b889502da016415590870762061c6cc8c4f044216c415a8f7a830f0f5c0f1841521421f2c3db84ff0aee2e5422d8ee712f2095402b889502c60aac76981dd0d9e0f5c0f18057112a105485087cb0f6e061c27f42b584e63bda0c3c3d7082a42843e987ef0f9a236c3f2854100b235fc0c38d8285570aac02c8d7a85570f5c20a90a10f96078c02b90870b7201647e9842d1af90a662dc85f884e71a642b285c6827712cc09d42658b7a198a0c3c6930e0a1c1c2c881870c0e171a057c0af13c5034673b81a101a1095e15681b4844312c42db421d80b236020f1c0591a7d0776216852f0806180a0dbc65f0e0906be1a6828f03aa175a0c6c13d248905a606483b6826f440492541178d461c7a052c541028a491204ac5b9186101ae121803f0a7e235202cc059012a011c876806a812b025402c815100d70f5c0354095814a025402c840d01521b6a052c05907ae01ac26187c902c6466c090409587ae029404a8db2814b025402c806b02a202947f68dc9012a029402c806b02a210348de84c310361f346de88db071204fc7869373022d029602c806b02a2029404a86da822f0eac57d4101a27a1d4a04ac05900d6054404a80a580861b4a04ac05900d6054426187c902c6048400c80c320a90166052809507ae01640808117017618fc8604117812a371404a8057022e471c40c8e6c822f0f5c10e8117081e015c04a8549238e421c734411787ae016404a867a820b0e24055c83104b608bc8e54059812a37141dc80a50156206c3e587b723423b9c9928095008e040483880bb0252430474b8e9b07da0fc41f983bd0a620162080c095140a3452055c0951b8a1a9404ac0a5082a025408080bb21d608241eb80ab21421f2c7738dc900ae4ca405a40ab812a0404052813703be1054359841521421f2c3db85410176011c05583f307da41c409483b9234201641398e7a82030f5c09b8169014a105485087cb1dce045c6d9841521421f2c7738117082a42843ea87730fa61e5c3e687e50a82011c1d88dc918ca3184207861f0282191c6de8dcb071208bc2a4819d0502371c0808105240e3e8444382570c5e1a4422785b4822f105499280570d0202d4207811709e505a605283d7026e206c3e683d702d236cc20a88db0a820ec46348dbd029e05041198f7b1e1a135c56a84d5091a2b4a0b4c81b0f961edc77383d7082a4c9486584ff04aa15dc27991f51ca609cc6408e4b07e62baa04ac095031a0f5c09b822107ae10542a084330f961edc77387d30fde4c9402b80b509fe468412a85770c964e640b4418d814a0f5c09b822110361f2c3db83d72342192c20a80570f9e1ce4139867315d60fb41f98fd2812b02940c68095031a0294061878d0d01063620a83b1077219bc1eb87cd07c204dc0c693991a1231a441a814f09ad06361eb939923ea342204ac0c30f1a02520c2c0bb218102961eb80a482cb06bc1bd40a7895a14cc79a916c814b029c0528dc481d347fc74b40a5814e01ac20a80a501d2150485087cd0f9e1ce47fc8cdf21d6077c19e8dc90b9a36f2074c0a71b5502960538dab01d2010c20a90a10fa61e5c0358db303ea02948da8dc90c3e36f2074cdab00d610541dc83e1042642843e987cf0f2e1ce47fc86a71a12053c0a081f5157902566dc809519cd02962b3854110361f4c39787970f9a1ddc46d824503ea3e1c0a083571db2029414181b70b4e480c34c868f0b5a19441c78299089e4aa433040a7814e03a474c8165030a43ac74d90411a29061672890531d35059605380e900ae01ac31f8e990a92421c74b40e980ae20640b280e90c9643ac75240e982ca105485087cb0f6e13fc2bb8ee712f209543e987ef00ae421c03580e9030a05a60b4840f0a9243ac68b41698a82346474f85fb03be1b3c36e8e7926f23a9a0b2c41521421f2c77380571032063420a90a10f963b9c02b908700d61a0420781178a9220c472940e980ae421c0358e31081e152471740a790361f3446d80e9014e0c2471640a790361f3446d806b022e0c2405341178a82105421883d91c3903a68ca881a814f105468181df04e6388a035ca0500d603a410e80a7081a430405d8cee814f03a40538de080d701ac074881b0f9a236c1848dd680d703a40358da081a30ab411a81b480d70344074806b20823802035c0e91bfe045c06880e9043a103404b85230b72436462a8039020601ac94491491c310346074811701a233648758da881a3045c10e80e9081a025c02b80d1218202ec67c9087103233dc2918cfa81a3045c0b290eb01d208742068ddf00ae010c19b8e79059a) (ReplayFast.packedGroup 6 0x6c46bb406b822a000c2dc839500d6387c6d68e2504b60e2420d91cd250a0dec0b88dd9081e136471c406b800601ac6e0437b818228bc4898a3480d7106c0018115072a0dec6bb803f013e1d043e6924900d63154745437b812e103c0b4c37b0a4605a21bdce8302d215242a085eb1bed05a620d8e4d06f63a1208ac0031d02000c6e08003022a38a400183f30eb608dc1fb8e82822b000c7148169000643ac15b83f3007e027c3a3873f0f123b946fb81151ce10fde01f809f0e8248320b4c00321d60adc04c841b00060fcc01f809f0e821f347b8916b02d23a0a1f9d0eb000635da1dbc0430c3d0e561ca8e1f045e38921cac235045a392a1c7c25b02e247321bdc1f512210d263a3873f0f123b9408a42b7856e357411d8e24856f08dc9aa42b588c2133c22292c284eb4b0c16e41b198763932035c5b91b8238a47418e4d00d600fc12189591d16095446a8c310a663a120b4c5231d0904e644985fa826b082402281e90a3104662dc842d0692102200ec01d05b904167a980cd0065028e49f87470f12369c0d08050812b3bbc028c307268e2b32009c04103420c1c11a8135019215fa001c5b90062004c6208003012e43ac2078fa721b2190402880470ad2025419b85d118aa4994739810519c6374c6ea8da502060e3415b40518026000c20790eb012e00c41d885b9012a475c27b92651ce604146d78ce31ba6369401d80510145041601883b900ae04143a6874f0ebe1ce493091271fdd028e25a8134800700c46bc85b901460e3c2dc8119085a44740018c41012a102c2a38fa70a92055c7df411980ae00c47398e8f047606c2001c5b90006028e8eb80948007025401880031af1009629e926e8007000c04c85b9081613dc0188e7326764c7c1c780250e7e3dba012c05700623b9c3db803d01461d1c3bd90050049000e04a80311ce6000c6a88ddb049a00fc2dc899901461cfc6d287b71dce108402b810520ce25e421684bd02c609542fe85770782116c13a400380060252055c0a3007e38aa001c5b90816000c27b80311ce602ac09c933b02ae222a055c3b11abe350c02080c9060e068411a8596800700c47398119006239cc1d880570156015c0188e73076204e499d800326da38fa001c3b7107e000c7d741199a864cec6a18dd3096a0dea055cd5f1b1612d43934013806216e40098119012e3fb4207804702520254876833709ee315473980ab1bca382c708853d072a3692055c01302323fb404a8047066e31541d580310b3239cc2dc8097081e13dc87681290156374c0bd82b502d62cc2055c031015605a473141198aca0fca009c095071e159401880131ace04640d7c1af02a2102c06180ac835f054450941198062004c2dc840b0aca359c04b84f71cc6388402b8de51f761d343a7875f0e721ac40218337258239ca009c56500620ee408c801304260d5c06185528027130c205803107e6010c0a8861f190a39cc11784d50082015c1d881af20ce1d340d0825b0026467406390ae835f015c1d881630d9a031c37a4119881600c42dc811904260d5c0d784f7012e02fc42541af806204641ab821302f6030c5008171035d04662058565006216e408c84f7012e12dc6af41198aca00c408c8e0b1b16010c08283370e9a39cc3af87830e2d046601885b902e2419c3a8876f023231541fb91d71ce50fde1208ddb1c8a04bc94641198aca046454b8031082904660188e7300620fdc08c8dda8acb159404a80311b861604747805702e240143a8876f027a4a3462a8e948b03370c20585b909b2188c6fc457b8a861a342724553a24e1bf21bdc30715990dae332859483770e4c2a1819a836f14d46c841b1807a480204ac09500623a320d7c421006234947058e3f00760f6c34f4025804a38fa082c057006240145748e0a812b02541b580310aa502561b58105012a0e3a012c2ad034206ec01281b4812b026c02b84210062025498f8161007a43c452581b11dd21cfc7478df902c63b9c21690e512f20954464906e812b026c02b84210b7200c41d883b9028a00f48788a4b03623ba439f87451d1e37e40b18ee70ede10b426489791fa609541ea85fd012a3a542a181b71c5608dc7d88ad9018e049c2f281ae86d704141c783b90af6449c1bd8057006235e404b840f1f4e4364320836b1a2640fc747437b87e6103c02b842100620dec6898e2b00824e3c0fc8df921de1524747437b80ae10840188d79008e0dea2bdc03121d635e2082c1050acb00c4727455d8cfa2c2a2a9d08b1a2513fe0619172896f07d425b421d82e245d2082c0311d1a0e3c082821d07e512de02b842109750416082838f00ae10840188e2b03ea12ea1bdc61f271e37e2082c38f06f600c420790d90b7217642b580970ad233142e88eb51fda04a402b900502e21d443b7928d020a3aea1bdc78d04ee030c1c7803106f6041683581051ce50dee1c78277096e103c2dc85d921b23fb413b803107720d4c1aa86d511260eec216854f06f63a52271c057084200c474a83930201135e0628a748977096c25d44d5806239141c580aa896f00c425b44bb845a46c225cd23d08a512de739859901551186267855d089200ca229d189099e184c2b8444f98ce3f5221ec18321b110c638590d6882b357c1fbc1f500ae10848d94101820220aa1f9c0311af10eee77c85fc871f)) (q (ReplayFast.packedGroup 6 0x12e42dc911d00fa3f042aa85fd04aa016420d8c2880b337146e383dd108a0cb2028c05900a238aa04fcfc11fd102565188a33063a28d202cc0511af201440358d13046e01440fc8dc3009626543a18739020606f2028c00300a201640358d05053e0f746ae80370eb60adc97a8dac80b301ac0288095199a34e420d91ad00d6014404a8ccd00fa0a7c69c804b0786351c7dd91391ac2095402c409580a201ac6818051053e1d6c9af89950e7e3b9c03e83c31b56375c6198b8704aa0164717405180d60144001809519a20a7c3ad82b7224e00fc97a8ce0812b01440358ccf053e0f0c028806b0eb60254680803f013d02563ad803f078601f403580a319ee39dc6808b7f0342025204fc09f0e7e337c67791451a19028e1e1805904aa0fcc677405180a2028c00183dd1a8207e401d911b0e6e1ddc14f875b056e35c40d0825681470f74051829f00a2105c1e1803b03f234fc8b78d4c81470f74028829f007601f43ad81f90146106c025803b22361cdc39a87771dce02d412a805901a1028e1e18d451a7a34dc1268059034208d4183856104aa06ec0dc405187ba028c14f800300a2105c01d875b056e14ec4804051814600ec14f840b000616e43ad82b7132a1d1c3a187890e720c5c26c81f9164e446c0048dbf00a2368a18bc03b18723742051c29f07ee01f40518523003e09342b0924d03f208dc76e896c80b3148c013842b0b724474205906f0bfa1b842c1861900b109362918029004e10ac2dc911d0816175435d86a90abe0162051c75b1cee0f744f387430e7209341e1803b03f2446c051429f80d60a7c681829f1c5a0a7c18b8d5a882b012c1ee9086862f0a7c1ee8dab083642da14fc06b062e0a7c68a43f787ba105c842429f853e00fc1fb841b00960f740fc8b2720562df439c87cf03122e321fbc3171b890e5601f8394862f0a7c18b823707ed0fce9768d0c862f0c5c0358cde86931b2c6e64317853e0f7401f891d21650ad6062854f14490a7e14f91851a7d04b609687ce853f01ac667428388363b9c3e18821225508762ae829882af23b44d2412d8e72040c3ee40e980962c9c1ee829e815740946fc406b80d6055c1e180ab012e4e7c021842b00ba0f7c8c68ec9189240d430640ab815601ac0ab83c301d237e40968d78815702ac0748dc28157055c3ad806b02ae0f0c0748e731bf235e49af8349015506ee89d877482af03a403585b902ae025c20790eb1eb6393c7158dc31d1a12ac0fa82831bf2059c098821d1ce641ac74a88cf0eba06ea10ec2b50262059c2128537043a4a5a141d0eb1c9e103c1db85491ce63a3c0a38241071205c429b819b0ee21e5c141415781d238ac035842b01d235e47468dc3007e42cc0ab82b5a0b23a3a0abc1570e7d08763b6876b0ebe3b9c88141b187be3b220abc3df23f103a60358157012e010c87580e903620f0c19b85231b4236f46e38dab1b66090429d816b03ea45743ca92908363010c875840f012e01746d58dc51b6607d40d890eb1b66103c1db85491b7a371c8da898d22d903a60358157012e03a41e1852302f616e420780971eb6148c02183370786106c25590eb00ba0ad41ea8ec908b60c5c10e816707e639dc71783890482473a1f9c167082a1fe43aa84b6843b37f410e84150f861e3a18bc41b1ca60fcc6f042b5812e148c021833707860ad418b8167087112de12d912a88730f7c5a143179bfa10e410e42b58b72103c04b8f5b0982148c0218337078643ac7298e4b062e3782074c06b02ae103c04b804300ba03a41db81b1a0b216e47ad842b0972177427e82b481d301ac0ab85b9081e025c7ad84ab21d601740d8931320b203a210ecdd70d2e37b2074c0e907aa3b2422d821d1bfa137474b40e981d211846fe91611d2d11863ea87730f9605c429d883f033637b41c48de0836301ac0ab841b0b72103c04b8f5b095643ac02e854903620f54764845b043a39dc74b8e2f1ca607d48da898d2351087620d84150fea1fcc3cb87d1043a46a473a86971c5908768b68e508363055c207854921d603a43ea8773043a38b47178e230362387210ec15721d601ac207854901d21f2c3e187d30f2e16e404b8f5b095601741ef8ec908b6087420ac41b02e214ec28640e9a3e603a210ece770d2e394a0abc06b20b210540ab806b043a0f0c6d58da11b8e00fc97144159a7e055e0359059043a1d6c0ab4395848623520abc06b085608741ca83c308c20f548c6858302ae10546eb812d26be02820abc42b113e106c1e1840b00fa1cfc3a287410ede1f3492484b7025a20fc75186b502ae49fa25bc3c300fa37b46fe8e0302e214ec35a854d24e20e0c1f54461878612dc3ad8460896f106c7178dd702e247fc096819288c30f0c90d8415807e279c9c5809c872b01ac82c806b00ba0e541ea8ec908b6087420d83c31a9a35f41f9c53b22090e56035821d078635349088d7c862f0c5c1ef8b3e843b01ac82c821d1a7e36ac6e28dc7028a00fc2a0841724890dee09e8192843b01ac82c821d1d2e35ec71681d1007e14ec20d9244843b106c215805d0a820f7c764845b043a051480d8e2f007e491210ec42b1afa47e43e5916a8363150410e416982e2321a08ac5450a763aca035c0031d020454001806b1b8238a40d88097081e010c1db833706f608b40b4437b883639745038de28363) (ReplayFast.packedGroup 6 0x3b42b580590856028c2dc911d02ba310403d810702bd03c698180f082bb05ec0ae8d4b002a02f411b89e1036a39dc0b88dbc81db10ac051805902ba352c2dc911d1882005485f82ef01da0ae41048207267e02f423b82cf0a5e17d436e83a905250ae600a8fa707ea42fc2eb85b91e6e0734438864505720a3c14b80bd201607b436e856c83db10ac2fc83c50a5d03b628080150bae10ac0518003106e05e492380e308ee03b40e68209017a07b40da89f313b227dc4f4846505c618cc3ed879d23d10bbe00a85d702ba352c215817b05de082410380bd248e27840da8e7702e205ac6cf42ef9e6e0734438864505720a5c07880bc8147005405180e9041202f2176c46d0a5d016602c82c182c20b8463c89f882e705cc19a833917820c945e442b7891a1ff2152c32f0e7d09566c18ea31d3a105c16040d587ba3472065c2072012127a02dc5b9223a006401680cb019e072c0e99171040e4cfc98c80d480b300540b0805900b64c0c11b815f0179016e2eb805b248e081c7e342378ad6071443a829680b70fbc2eb405982c20b8402c842b0b7244746208015034e06d4022820900b506d605e81ed014627a419f832513fa1ed44f540e984d203a208fc11f082e0a94219411f823e066a0b9c383177e0cd208fc77312623a5a068ca3714ae0cfc1928a790f6a297a02cc099002a0344686805d0412058408f815f26060bcc7e38058823f00540228209085616e488e8c41034e016e36a81cd039615ac0168fc1024205f41ef805a81d341bc1ba828e81a339dc29d800300ca0f7405e82e102c227bc4fa854f0902123424c849b0dde27cc4f889fb0c5a276421d82ed01ce207c3ec8462814709a483783750525016e21585b9223a028c134805a814748e48048ec880b3144c92385d6802b016400180151d0101ae02882c306de3cac1b0405186be0d741778f2a802b014400a8c410145005602c806b1a260164715805901d206d402880e900d613fc00a80d1012e103c7f4842b07aa3b2422287fd0972133c27e924e81a30144068806b01d2053c08ec0c322bd034602c8e2b00b203a462081731ce601ac1ab821302b6047436280d1023d05ce02c8051012e103c7f480e902e639ca0f5c74b016906d672791f71b8505ce264805900d60d5c08ec03b1d1e393c746834d028e14dc1c481a1055a040c0ce8edb036903a602c8e2b00a231042078fa721b2190404b8fe9085601642dc817301d215241b5811d0b0617e428e83cb07aa40ec6fc417380a2310404b840f1f4e3fa408c84b900a2310408c8059081e3e9c86c8641085616e488e80971fd23f042c185fd0bf219f408e804b04aa3a3c21280b50e9e1ce40b983d5079e00548b98287121105ce0258f04823b370c02cc1eb0006014404b80590a4605cc71c806b1a0a0f7408e8dac82e701643ad800303d6014402c806b012e148c207926521b205ec15b8d2119e233840b98236856f00ec0fc8e85056e0f7487742b79f02368a126d1ff226a4b020f5c05100b201f4051c097081e3fa421585230b72436488e8c551e8e160c713405980060164714805900d6340c02c805101460f7404b840f1fd212ac03e90d901d209343458549002a47b409481eb1b6240ec6ee429f8d7a1772051c00300b2028c0358d0500a20f746d6804b00fa04648438e3884af1a1c18940a380d6028c02c8d028147014402c83dd012e103c7f484ab00fa028c86c81290d1638b40f5d1431b550166035800300b2344402c805103d6103c2dc8097085a152403580031f4e09c489383e10a2a095c703903b1b9d095e2a08be4849b103c2dc8097085a102486c86bd0ba2160c947913080b301ac028805903d6093403e840f0b72025c21684090956152483590d90d161af42e885830bfa17e412a85150a3a147c1e98015009247b409482571a5633d4672854502ce2d1212bc54109ca1f8c773913919bd09361268051081e16e404b81eb085a1024332805900fa436435e85950b0617f42fc82550a3a44c40248b270e6a3b9c89c8dc4849b01440f58059081e16e404b842d08121314332906b00fa436488e86bd0c4e160c2fe85f904aa147489883cb00920f5459387350e723b9c3e79139069107ae035800303d6093468841eb80a201648358003049a095c7578eb107ba04b40f542998206012c3b44257849a01ac00191271d0a37040b890a4849b014402c80e9812e103c7f4842b20d616e47d390d91c4e1af42c1857080b30164035800301d2344211bccf11a1e08d45ac93a683770e2c4c840e980a203a403e8119881e16e404b842d0812199488e81188373012c25d40e9800601640748eaf1b9e00ec1ee8504823b012c84340e980a2103c7d3800300b203a42b08f110a821b643bd87d323f503a673f8dbf01d239da08cc1190239047e1d58599157504762ec882724d503460288097081e10ac2dc86dd0532160c1b586af150e18ec559405980a201ac02c807d0146025c21585b9223a103c7f4926b09fa176432086c70232114c207926b0bb2190408e82bd1a1a345c66f8171055a08d4596405980a201f4051812900b1028e04b842b0b7244742078fe924d613f42ec86410d8e04648f68927002a114c320842b223a3f042aa9131110a1ed458a80f9023d01660288097081e3fa403e842b0b72447493584fd0bb2190436381190d16))) (q (q (ReplayFast.packedGroup 6 0x29c43808a6a8317030c3c6815910ba27f44fa870113d9038e02c802118ce153c00a81a7085616e488e8c4100423e9c2b5809f21b21a2c02c8c6701c6025c7f68fe9025212ac0c5833108763a540d98e151d8a3e0469541b389ca1fa43e88b8d2192371a0c5c015188210ac2dc911d00423e9c02c857922e2038c04b8fe921b21e340d3856b013e319c0c581b30856057486b82d301d2452c19c418b915a0c040c581b38a8a14f4747418b82f62f645a2818b154d038e010805918ce03540718015188210ac2dc911d00423e9c02c857922e222047f48449026710ac2dc911d1882005405180cb02bd038e0108fa700b2319c8ea815e8043005402c842b0b72008435585d30d6e038c1a88369039a27fc2ff82f7050a0852071c01500b2008435e85d30d6e04cc20780e321ae028c17140e3885616e4010911d00b2174c35586bd07e200540d389ff01c6310431381b308d2081c163886105e243841e6848d067e112a103c3f11f8e3cdc0dbc207089506ce071801500b2008435e85d30d6e04cc20780c507860f2a099c8410cd20732076c0ed0a7e14e41188d9281c716e4010842b0bfe27fc88e80590d6e174c35586bd081e0fc400a81a70006178492e8269188222b480482dd0c4e038c23a80cd079a112c24680bd078610ec5368a8d15222a0c17483670c09047e08f813d0791047e07a853f0a721c6a08dc2ef148503d6099813d1ab103c643082c7042a3b440f0860281a7047c29a853f1cc500861f883f5002a01640d3842b0b7244742eb856b01a60a8415881c3039200841a287bf0aa2402401980f101ea046c1d6411f9cd214e473040f5885644741d086750a9e0da430e81b3094a03d4884933481e316e488e89ff0d12117416e4021802a01642eb80d30392070c0e282b1054210ac2dc911d081e0fc41fa80f10042046c460884106ba056408f8293046e1b8c1ff411f8a9e095427588ae82371b5c36f9171201200cc066844704e903e6514827914810086150842b223a27fc2ff857301f21c8438f8499090611141e6837700420ccc1ae40f990822f7c72c8e9512ea0ad2078c0150bae034c0e2840f02bd034e00a80590bae10ac2dc911d081e0fd407c8c4101a60f3c43081b706c20d6416282ff05fa03c4341811b018a056404083bb04d6127c1e3811f141229ac0c589dc823f103c062811f04f72904537827b1499047e72783dd1a1103c638f83c481a7005420780f9188201642eb856b085616e488e83f1034e0fbc062830b07061efc160835f073e1b5c804829322e20fcc23492c31432112c16e85f5089a12547ce816301a603c408f8a4108a628a413cc2791499114e29d92a081a7031452c80d313bd0fce21591b686bf0eb4460835f02fa118a160c5b908560c2c3df840f01f2031400a805907de31042eb911d07e227fc160839f05ba114c2228471091a0fca229cc41073e0b7480480c507de175c38e8c5b08e20fce22591710d120c3c1a3c34709f10b06062854f05810f2e21d8a8a8617103c07c801500b20fbc62085d7085616e488e83f106c20d640ac830b061e45c416788c108a640241f984690796112a1f9c3f31f95114e49d870f060611a4248844a878b2f7c06a40ed846203b207cc01500b2175c21585b9223a103c1fa8c4101f2028c065933f00b603340ac917106be0d8434186c281f301642eb842b0b72103c07c8f890c3a057c1d0854f06d217fc14482c1951610ec54e86f3153503e600a805907de10ac0748c410bae15ac2dc911d081e069c22983d502be0e741d086750a9e03e423182c110ba163c12a40f98856447462080f925864a6425240f98856447407c83c52669118e0ac834725d5114e030842b00b203a462085b9223a103c222839d02bd1116804906505b9110620b91ad170d0ae615c8bd680b30054220856b00b23fb420781a7085616e4620911d013e056a220c059081e3e9a21fcb9117020c745c4443b92ea3a5221cc3df07990b9e215805d063e01147c1803305ce3fa208bc0cf01021b5c08b4433820e10ac02e831f008a024476481c101f609621fbc42b00ba0c7c04c8f83013d095612a8e9481ab3a5406a825487e70e641f543ef80324a4a1e7c86105ee06da1e5c48d1d91027e04c809e878729bc54c86f915390d3648792c3090e01821a4ca9b15321bfc53742ef946a1bfc522409585de025202cc05900690cfe00c92ac8673111422084a4866b3124019405980b20302198c0d51d290cbe26392b2865b27f456189f4863f196c93343178856138215ac54f018a0ad4536827d1479045e08b8fb70e3d0bce5ee859d17b50bbe177832514a90bbe529833114b90b8e05f8861005f00bc51442cf93fe09ac2ff42b986620c7c5de41b5885617d40da843f07a506de16381b7042908de1c0837d0bfd081e24683cc836f3b4429541b58c863cb202cc16100b103c66bc8e8d1b86322474740ed9b1206dc6c54059814603b402c40a38856028a076c2e1002a06d402e80f1002a06d4104831101d906d600a81b50bae02f411b41b5a48e21c4103815f817a0a5a02cc2e100b239cc21585b9223a310400a82b90ad606d403d810702bd0b067e0812082bf057c00a41b585c20164739842b03690ae600a842b039a08240da4293a0120f5403090211d9105766018bff0df22f62076cac5162e2c7a02cc2c1002a) (ReplayFast.packedGroup 6 0x1c2099ca43148a1bc45234109808a47543cf85df02123f3a085c8930215047e117823b1ac9042e2dc83ed077503c600d80c080b7111c02d40d58b720fb413840cd8036033400e83e1224e135c00dc01d002a000c2dc90d9245e175c205911d0ad60b3413886eb1182187406a80450412153c079801f01e203d400d85fc81eb005413382890269006e2b4855b0b16072c16b801b08f23e2425240f1915e3a2a00fc8410cea007c13640d5803a449c1f090d90816034e2a780f317c903460688e7080b703ec23c401f908219d40b9401d803a102c21585b91f4e447400f405988163e9a00fc0150ad6102c0d3842b0b72436462086a91e8e3d2c8b8888f004e3f2a00ec42b00b2007c00e805d08720054022842b24da069c23480d4803f007482c8015003a007c02c8c67085616e402d80d30412082c3df83ac81a7016c069837306e20dbc02c8015003e319c079856b0a9e069c00e804507ee03c2079c43b0a8a14f49a540f181d22cf45a08219166903a60748dc702ce37f2074c17102d63682069c015003a011498d80cb8856017418f83df00c2484a02dc01500b2007c633854f003a017402280cb041207140e0805b01a60b9c01380971dda030442a8847031e213a069c6ab061a0d6202dc0151882080c105842b00b5032e00a8059003e069c00e856b008a0fdc00a8045263610ac02e831f07be0184764808f012211a4624810722e203a435586e3061a3c740ed835880b7017418f83df0889007e00a801d00b2007c022805d12aa174c1f8842b063e16e41ef8061088a3b2423491710dc6077200fc01d003e0052010cbd9174209f45b3401f85860b14022805d12aa0fd4215831f07be10ca00ec05b1f4e005402c801f1882016c00e8021034e10ac06580d301ab16e488e85d70d7a1a82069c42b08e64b0c10a82068197016c00a80590562438400f82c9081e310400e8021034e10ac2eb86bd0d56189c23983cd091a454c42e8159018a27e202dc021003e032c066805a8197007400f8021085616e41f8840f01961efc06983ad0e260fea069c5b90856005402c801f18820f3c3df801d00420ac41f780c501a6117c28d82ce819710ac00a840f0ba60fc42b58021019611b4202801f188210ac2dc802101e24b0c06282150f3e0d2472c80d501f103c611b86e50a5d0356215911d143217d416740cb8856008406586dd07e20fea065c40f003e01642e9801505620d841ac842b0b724474620801d0042032c8b8830f02b1032e062815922a6123c2468349066229d200ec5b9003a176400f80cb019b41f400a40cb8042007400f805b988200540d380bf00b5028e262810a80b715ac2dc885706d5007600f802100b200541f8801d22a2016c05183ad06e6205a051c2f72481027e0ac835c80b7103c00f80c5002a016400e8c410042260c1f881a7085616e42eb86bd0d56189c23992c30a4e08dc02d82dd02ee034a02dc02107e210ac4c1801500b2007c2078c41003a175c35e81a70d56189c2398525258603148a8809f24820ac478a90e1094a06d402d827b1cb1027e420834d0399016e5458a990e0629ba00ec01f081e310401083f1085616e400e87bf079e016c9618f99018a09ac07c8e5909d62a2a02dc46d004100762e9801500b23104010898307e20fd421585b908da4b0c2938525046e1b8498e82b10386072400e401f8042016400a81a7085616e4620911d0196027c02d85791f4e45c42b58473098a0dac013801f036d016e00a80211882032c04f842b0b72447402c81a707e2016c2eb925d0d7a1aac31384732586028c80482dd056e0334225405b87ea00540108c410196027c21585b9223a01642e980a300b60e7480480bd25de11b415b849b25860b7406a86e10a3645c40668f9c81ab0e7421585b9223a4b0c16e85d307e2032c0f680f302ee112c8b88347065d016e2158c41002a057c09981c506c2016c0ac40cb885616e488e8097081e3fa433282471f4d027e02c8021019616e46208015034e027c2a48fa721b215ac1b5818301ea245a065c3a10d6e3da204fc01500b2008462080a307e210ac2dc911d034e027c2eb925d0d7a1aac31384732586149c16e817701a9027e00a80590042310405183f5085616e488e81a70ad6027c1ce80bd01aa03c43708627010211cc0658a190bea0a42078d11d13fe4cdc28540d5817a034e42e815913f1027e00a8c4101460fc41fa842b0b7244740af8133038e070499f80f301f6149a010c0590042319c2a7809f002a41f404f80d3002a01640108c67085616e462080d50bba1aac1a8836901e2073206ac059013e034c0108c67085616e406a86ab06d2038e3df82ce81ab005402c802118ce034c2b58675013e062c05f817b01c603547f4866d023e217412a40f185ee03c212ac32d0a0e25d475f411f90ba27d2071c09f0042062c0ac40d5817e214c08f8842813f034c00a80590042319c0d3842b0b7215e47d390d9188244741b4856b06a6027c2ff8fed051213e2069c0590042319c2a780e3002a41f402c802101c6062c0698c6701a9062e00a8059034e16e404c8fe9062e132c2668c411f8245c414f40d3804216e42ec80e300b20084633842b0b72062c21e8fe91c4e005400b85b909fe034c45682c3246a0b3a069c0bf0786435c2fa886101f2034c545418b81c6062c00a41b394f2)) (q (ReplayFast.packedGroup 6 0x7841dd8209224e0f844b04023802a000c00e81ff0036005c2dc85d30ad215ac010836b0052072c21682710dc244748b880270a92062c01185210d8d008e3ad835510ba2292010c003003a07fc00d8015002e008c0408021111a07040e2807101aa039c04b878d1fda01cc0438083093e034c02d84f1094d039e06081071182025473840d5838a0704446801707aa3a2c738818301aa1e347f680730106127c02d84a709e2153a06ac0c1012a23041e14071803a008400181ff0036020401186c10a9e03cc03880d3010e318c0724071800600740ff801b0d8203cc2a786ab0042223404085d3004600541ea8e8b1932060c07280a30f1a2bac1698070814716e486b806307fa09c2031c10522e1008600e800303fe006c01180150ad616e403180e701da028c16683fd01f23fb42788e4d00423ab408a80d480430084928838b045e2e4a07cc0e70ad60304083856d01f23932051c003003a07fc00d80150ad6008c07380a30101041e06083c31d1503b6363854f01e619e40ae80d481cf1b042a780f300423932072c0c1151503560108e588147435c03d889303ed020600e83e1224e008c0618a7480c722b443282c50586435c0fb4023800600740ff801b002a16e403190eb04120a3c14b826904ce435c449827107f20ff401183d500ea021406a87b50102028c3548c9922e2039424084f120c62c04605813d1b0e35c41268d4e81cb15a444791711f7e1294235844703023b2a051c54f01e6028a040c0170ad607fc32a884101021aa40b083271ce10356001801d03fe006c00a806304120a5c147826904ce16e486b827107f2008c03a83fd002e15ac3ad86ab0a9e03cc64c80810147057474540819082124c24383ef0265008e10490eb002e07fc16581072016008c0e588410055018e001801d03fe006c00a912707c2034c03184f11fda13a2031c003003a07fc00d8015224e0f8406a888d01a61aa410085b901460b4c16a82cd00c60ff424f80811151035600a801d07c2449c00181ff003616e4147826904ce435c13883f901aa1ed40158841115a0fbc049817d024e39dc6878e731b7e11046f740d58eb6034a051c01d03aa435c2fd828714e9024e15c843e803700742dc801b085a024c36e82710bad024e86c85d7002a03b4049801b003a035437280a32452042a051c01507ea006c00e80d50dca195c07686e122e20414049856b0cea15a4205840f008a10b428080030b7203d42fe855b1126294405781cb0aa20b5c0eb80810886111c0d68a2302f2217474582110c9a197c5868af3160e2ac455180e7101a03943ef4093803620ec049409f8dca041c7a9900a8127175c084801b085a007400a85b9223a09c416686e122e2069c00a801b085a16e488e801d04e21b848b885690ad6062c0b98109000606cc0498e8b01820d22049d0d908160fd421685b9223a09c4370917108ce028c2b4856b03160b34022828f052e17d4042811f013e024c96a8081091a07940bb85268367210424983ef200505ce00a856b0ad2042400d842d003a16e488e8271059a1b848b8818b02e6069e08283f521b1062e2dc8097081e0daa0b9c01b085a00742dc82cd223a0054084804502e603045dd4173802a006c21685b9223a007413882cd0212011486c828f0816099c2fa81072016443401191c3023e0c440e54139858a00aa084c01d07c2175c00d842d0b7204e400e9127000647540ea90d90bfa103c26b8287021104e62eb8015003610b400e85b9223a09c43709171002a0074893800321b204e4207884102be02fc1f790031d16123c0d94139a1b2103c00e912709ae0a3c133802a81f703ec2534133a5ba40ba07ec2d106ea0dc409c408f87c2135a00dc01b003a00542dc8c550bae436491783f5081e035488e82cd0dae45c407e80ed020a04cc0478711074a0b140b9408f8266005400d85d721b20fd42dc922f223a007416680d50dae45c40768105081e15ac9358c55011e0e640b5807b02e7224c08f416b820a0c4424383ef0895042e36a810a8267005400d85d721b20fd42dc922f223a007416680d50dae45c40768105008a03f42078133073e3d4c0ac80c10115056623e8106820b011410581c1020a0962099c015003616e4917911d0bae007486c80d50dae45c4166840f24d6315404783990126120424387248127112c040809e811f005407680fd0b7248bc88e85d7003a4364166840f0182011404780931ea503f600a801b0b7248bc88e85d7003a0b340768045041203f409983a301ea17f42ad8fd48267005400e801b0bae436406a80fd119203b4104840f18aa000c14785f51ce205cc188811f85c2058458040fd802a006c2dc922f223a03b410480450bae007486c80d50dae45c4166840f07ea49ac62a83a12622099c04f8081023e082498882670742041c96a8f532632144c235923701f9047e078849306fd046e1ea80f1820e199c886409f8632027a076c01d21b2103c066d12707c213a200dc01b0816436200dc01b081e4362038c0731152127a00dc01b0bad007e08f8e4b046235c200dc0f1002a033400d801d00e2195c00f837500fe042c86c407f808a0b5c16282030daa01fc7bc401f8006005400e856b1182007c7458e4d023603b42a788a282130d2474540718006007400d80f1002a15ac0668e8b1c9a042409980ed0a9e) (ReplayFast.packedGroup 6 0x201c3cc89c880d7420c21b40518d82475c93491bd02aa014403593748107102c36091d724d61892040c45b0aee0f4203fc13f004901ee8eb8155217619da03ac50902aa01ce50980c280e30eac2cc8bd880c71f7c1c887a680b700c4726405984de293201ac3bf1c9500be12b857501321022015c4b10af500a613b8164804f0c8c2e2402384721272010c40b1909007e2058618803b103431f401b8466043200bc0451065005616885588007000c00e802103fe006c0118017002a16e43868fa901c500560018015003a07fc00d80210d6e008c00b870d003e03f435783a500b20b140fb401fa0fa01c200bc003003a07fc00d80210d6a008c2dc8017011e1adc0608034802f008c001801d03fe006c01086b70d6a1a2c00a85b9054e007c04b878d1fda04a400b802700b641f4039849f0ad2045c0ad4027803a005c00a801f1fda04a42dc8021054e008c00181ff00361adc35a868b0caa00a473b8e73014e39fa00bc015003e3fb4094878d012e16e400e8021054e000c0ff801b002e15a401186a30d5e1adc35a868b20fa009c017807500b645c40ad802b0996045c36f872309021234099402b802a000c00e81ff00360084351868b0d6a008c2dc82a7003e1e347f6812900b645c435b86af002e025c83e8027005e01d402c808507aa15a403d815b0056132c08b84130f6a09ac28981270bf60c0c76a9239094a113474190911d01016e65c8cc1014e32f202cc56900f6162a013c015000600740ff801b00421a8c32a9171004e00742dc8021000607fc00d870904e20fe400a8fed002e1adc35a805905a2224c2fd837d06ee0c441f7812702b5016632a80f106221b52015c5b9077500a6351917103aa07140e085b9054e005c38a870904e217ec1fe81e1121e018c1bb8095010601cc043849f00b6110c251401f803a008400181ff0036008c35b801f1171009e2e980170b721c2424984870cce09c41fc844b005a113a011c003003a07fc00d80210d6e0054011804721d60f84014802f097e009a014c015003a008c87583e10f1a000c0ff801b00421ad435b81190b72023c02380970382075414392e905b217ec99f867d086200a2013c003003a008c875801503fe006c01086b50d6e046489383e1008e0a3c01782690e2a1ed45f280270622024a013ce770a7639ca011c015000600740ff801b00421abc35b80270e1a0e8c0118fa920de0a1491540238042009c001801d03fe006c38684bf002a1adc00b802300fe32640108003003a07fc00d870d0046174c00a801707460e6c07a85fb0ab6113a013c021002a009c7d48003003a07fc00d86b70d6a02bc10491e10ab60872014c0eb01f5009e00a8003003a07fc00d801700421a8c35b86b50b72009c104828f04d2099c3da8893193239c48b88029023e1c24249827107f20ff40b5402980560c4408d8092804f0054001801d03fe006c01086b7224e0f840af81c503aa4ba405e80d08043000c00e81ff0036005401084bf004e103c3c68fed06a60eac8758fa705160f8407e81390751009e014840b00b23e9c2918027085a000c00e81ff00361aa400a85b90ad244742f9407f87c200be01582c5034a3f52014c021000600740ff801b002a016403f809f008a00a40178081005310b42dc80fd04e2022c3708029104e470c1d6409f8006007403f8059085a07fc00d8021097e00542dc912707c202fc53b8851011629cc2cf83cf143d022e2dc85690ad6174c1b5407f80b210b40108003003a07fc00d80150b721efc88e807f008a082407a881d0bfa156c0e5407f80b2000c00e81ff0036008425f8015224e0f8403f910b051629d203fc5b90ad215ac2e9896106d50166001801d03fe006c00a802100b201c4022807f011600be10182f70b7200bc7d483510f7e0e9a045c07f002a000c00e81ff0036008402c81cd06a20eaa03fc003002a00740ff801b0042016403880fd193201fc17b80a30d560e9a03fc003003a07fc00d802101fa435c02c8c99002a01c40228159018201fc045889303d217ea02cc021000600740ff801b002a16e4057820900b23ea40e687bf1039016600a8209008a0084001801d03fe006c07e90d7103a072c2ad85fb193203d2011c1d5050a17ea010c0590046000c00e81ff0036008429181831d15008600a80d301ca080c001801d03fe006c0108023085a033406a85b9223a01142ec802f07ea06fc04f80871d160f0c37286e10942192427c409f813e03340608a74813f005406980e50406082c001801d03fe006c0108023085a033406a85b9223a0f5474580c1013e0f0a072c015003a0084066808101a503562dc88ad111a0b0c920867d059d034e066801d00e10336010801d002a02bc10491e1039a156c4208b0a815f00740664023804601662dc8021011d008e01080590046153c07980e4805f3ea42dc81d30ab60eea011c01d0046005410483e10042000c0ff801b111a202440a86210c2211642a78828804716e400a8021011e008c001801d03fe006c03880c1005e011442088ad20320c04045408f881e1762040c0450b723ea42ec8fc71e6e0fd415480af077501c6893808e80470084001801d03fe006c00a85b91f4e0a3c7d48fc71e6e0fd4207826921ae17e40af8045015d0086001801d03fe006c00a85b90ad215ac2e98021085a0dac01181d50bfa)))) (q (q (q (ReplayFast.packedGroup 6 0x8e40d08f7700163e2a044d167225500ae458802a805f0c4c342802e809b1a4c053402b882e14cc912402781c200ac0268cdf083216cc01384b302ce04c4203874d0ebe42240078112804f337c13185b30a8205040138d0d0112345c2568171241a1e8c88087e50f061dac008920703360c8c115408984c610648d480db0f96012404440db8062344421482630b6610648d487d3101e4afc2f4402799de036c68c840f04c616cc2a0814f15d6249c68181a10266345c2568171241a1e8c3f287830ed61f2c90392190456066c15d862f004d04ce13185b3099221cc0928163060a31cc20340db84c616cc2a0841922ca036c26e87cd0f96343467787831dce04dc0a780b5080e345c004816325364392096cdc71c5e012c0ac40db88321802026c0e10056013406d829d083236846de8f650265036e0ae80da809b04b420c91a90f963b9c3e9880f0b663e543278c61009a36f2096c13b083204b48d4413b829e04ec14e815f9b923fb46d5413b8276106414e86011b7904ee0a780db230a04ea0acc23903b104ee20c91a904721f3424b88db0f06373495a936107424c9a06dc29d18c2319418d814102b100ae07080db1a36337c26e8cef0006346466f841b00561804686402b99be053c0018d190b6200c420d91a90f9a1f2c3f288db1dce465c09b8d17028200aa09bc4ad0f4500ae28085b104e634446108c2508da19ac68e86931e7a00ac2e384af0ac61fec3ed84651619036e06d813701eb000c4448dc881b703d409b80db027505361ee885a81b722242d88541006237046308c6509920f7489b87cd0f9e1f543f288db00de1ce43b9827321fa3734349814d0b96171c25784b10ac6182c39880390282040c7f7819d000e0b7c06d414d82823cf209dc8891b42150425981310b6205346de813b060e08f43c5414d826212cc2a091370f9a1f949b484e51b9a1a2c9ce41379b9605341ee919481eb04dc07a80031b92105474f413782be16c41ee91370f9e04dc39c920482bf22246e340f59d4203d46e5415d825a14a20add0d10e821f343a3852d0ace455c8d44157983a37220a6cc171b95013e14e8d80809b10640818541029a47f41ee87cb0f9e1f547b287390ee63fbc0368ef1033a002c027804d03fa0e14818817481c303840ab8cce82b3040c2a0852907ba1f343e787d500de1ce43b990451fde01b4778819d08a2001c027804d03fa0d943cd82fa82af040c01c8541272a34fa070d0f10e821f34070884919bd038685a874101c104e614e8d3e82671f2c294412799be208c68c411fa15214a208ccc6f04be201c3cc8f3a822f051c29b817105d6483a08ac0311d1104360188e82821300c47424105a0b235f202cc4f300b1038e82c8e4c815b097c21385b30462100441e874d0209022e0148e55011600a472c80ad0212393c728853b1b6605c42a6810d01c5043e22d80e6821b10342a6815109861ae4725813f1621042604580291c9e01ae6d99077001601aa07ac17107ba4292073c05d036101562128537095a3bd402a87e30b561e8a02ac171095a3bd40a387e30fda3b9c3e187a30ee640148cb80b70a1e16bc0cd805521c60db41c340ad8052358c0459121015903161ee8068815b00a472740ab8cb20f42051c3db137d01ae2d881368053022c07a80291d4e3a4403580a302aa043c6ff86d300863e0468c40a3811603d40148ea71d2239e405186291bfd028e748806b0a7605442a69141162101ae7488d7f00f2039a014c06b005203d406180ad021901ae045806b0052022c6898d790496265439f8ee5015600a407a80c51af2028c0a9813d13f1028e0628d131af2092c7398389146a3ccc08189da805300a407a8117237a028c045810901d214ec8b581190162045208cc7d50ee614ec2308f171b790426051803101ea045c03e840d0116054429d80fd0212046208dc0b11b7904660588dcc82131534084826f09e62eda08bc0a3011601ae29d80d1049601aa068c0b11a7d01ae20b806a8053034407a8a970051043e26181ee805300a4087817b01d22ce208acdbd025e3682087c0d1008643b407a40d181a222e2086c17b01d22842068c2450496356a051cdc301ea022c0878425021a03448de8e73084a028a087ce2b048a05c421291d0821b08946bc410b81fe14ec0b441078a76041a056c40d02a202b2084c05d0a9a13b4215831f044503ee10f87ff0012417a07ac08b01ea3a446e480311d0e3a642998417095a05c40838ea5085610dc3e580fb0f45041e0879164820b000478040f5811603d40828a1716d5041607a808b22da1f342568417020308cc47c8f7a81fb02c46e040fb8b520a0a07cd12707c22fa207ac08b1b86035474640f18256444200dc1f5003503b63a680b681d700c46bb40e7a1024d9a072c1f50ace3c92071c17b1689035621284ad149e002400585b10466096c7bb40d184922a5c739408b8116394a066c41b0449022e74f8e8f0116371c68b841b07ba083a05ec1fb012b469489b408b812a3a3c06680bd01a2022c8de8e771b8e034e20d80a281a3150474b40cd875e02bc05e85411d2e022c5d340bd8162371a057c5671c5d028e1c485b104b6040479d800925f21e4204fcf0f211a0d0204ace9f1afa092c45c409382ae3b5a047cf89238a1162045c249152e39da043c25f25a102161c482490f26) (ReplayFast.packedGroup 6 0xc4043d0591d11014e0139059006202ac8de80ef1c9a37040188e710712324c12f808700a6164c88b40ab804e2a5c055411582a213ea043c41904be021c408880f0f321d543e98281198e063c21b40ab8b56009c82c80311ce238a472681f501564a1c95e4037804e41640754023806e009c01180eb01f702ec20690c081eb00c47384023825a045401880231c5100ae015916c817f4dac72e40bd8b9202c620d88070a5a1d243e990f70142062421b409f88e208140654095877e1de4157409383ea055a027c53b11c100de82c8027809e049c0278037004e337c20d8093044a333a049c04f19be009c01b809314f6345a049c04f0126337c6118027006e47d41ea814702fd024e0278d150a82013c01b80270162337a036c25b01f61e82027c027006e01b40278027140634fa036c24b1dae1d0c39c81fb07ba3c2c049819500d9013e0138031006e09dc027912707c207ec05e80951d0646f404f8e70817b170c71482130cfd0256013804f03f6449c04a404f804e280c05e802704ee030c07a804720aa103405f80971b420f74908804f1b8d03d60138277018600dc2e1821303f60ebc01c8a270f8a0cf205ec0f5017a371205fc037004e09dc05f841909e608cc0fd8aa8817f009c5018dca817b0f7405e8026815b3a6c8b68ea0806f00c401b8d11006200dc7438003006200dc744802703f60f748d28528806f00dc68c8037015a02fc09c40ad806e009c0018cdf199e02b468d4157834208b44a841398006346c013825d1a0641cc1168f090f1e30ac01340f587ba106c6178026806f009c13b8157006e02fc6e4825b083620bc3a98ee70f2e1f2c07a8e9f005245b474c91bd1cf208bc14d40f582ae00dc05f802704ee04e475280c301ea0074860413982ae00dc05f8dc9004e106c4178ee70f961d4c407927d0aee43341ea8f7e817f1cac0134079a37a05440b94037804e09dc01b8d7f00f2372412d82a5132900de0138003006e09dc05f84f304de04e41188a2e806f09dc2798dcb1b02012c89c80371f89055e01381751c6237240258eeb02ad05d60138277000613cc0ba8dab009644e43a78739007226e20bac02703ce07cc0018dcb083606e20b9ce7b0c5238020b5c2771d3e14e401441218f020efa017c40d02a23fac261892702423fec8568379062600bc307861b11c904ce36e813282bb0c1c0ae4169881a013a0aec1670c721d348518009000e37c411440d7a61a0442059c41b082e36da02fc6b526de15342ed926b17e213d42ab82aa809f151c25e8899255e017c0994027809e009c68a80d7081a310466f841b02ba000c68c80b31a2e45ac83b87cd0f96002c46d85b10612497c6818cef02cb05447f540b380623444059814719dd02ce20680031a3200c4688809709ee106c0b380b30612340c8de8d0d023e01242f740b388361ffc2968ee70fa602cc21a8049249905760278cdf1a3605940ae8d1682cb013c0138d1501ae00c46888161988204ee0a3813a82bb05c429d841d22c9053611a901681af013c06b81278062344206bc04f1882009c68a80d7000634646678cdf047e049c68b81318a7641dc00088d4824f000c68c823f007a23542a2846d0546347206bcd1b199e309c66f81270262340c01e813d01ae115468e41318832036a093cccf024e346a089c3090efa0aba011c263004504362d2916a818b16cc983404f804e310402780c5026204340188dc1009632640898df7029a41dc742414d881a025c27b86650a8e16fc44790bc8227106c7c081131d0904c60628003004e04c46e48e9908360f7401c8103232601a4944873902c63a7c3e787b122923a9a098c027009e031404b815d081a05340b0909f1b56011c8de90ed026236f46d083071715058611c823d1b5646f46de415d829a37120acc517016904c61b192c51eb5047e097816705ea428a062c0c5023e04b60188dc0823f00c474491271e91044e081816720721d5c09580c90e9a1d44226806f0ebe1dbc94582fb0222065c18e8e70818b013c0138c41023e007409881131b96106c01c813702060312089c12d02a2051c7f5814d1b8e040c29d83dd022504b609d80e90c62106476f874f0e722aaa08fc131081a047c6e5812d02a23fac0ae8daa825b368409d8f811b8d047e206841b023e32c409b8edf0e9a3b9c3e592491d52153409684c302a2051c15981ef1fd63a843088e7b1c6614ec15e813f15d904b6700813b02f63a8429d84b5118a3dea08fc04b081a047c0a88feb025a051e0a884c320c21034214846d0a8e31d4195897f209a0c5208fc41b027603a408f8ede825b41dc096413b881a025c214846d097a18f426f8133081220dc1c08a1902f20b5c9c24113822636aa055c24f1db1013e09d8031009e009c0a3800302b202ac6e44159806e307c6e283dd047e3d5410d8741082e1f346e3914908da1bb20a3cdc11ec6000c01892f31d0d04ee0138d7b1a7e106c02580311aee0f7484384351afa1f2c82184de81071534041404f804e013c7c8813a81570f74055413b80623a6c6e58e89026e04f443c413782c605c426f8ea08267151c8d141319b8a0a7474d404f809e34fa089d1830fb902ae952910e80ab196c0554027804e342401388891b6501360a3804d00a90226773808881c30f5c3c2408982e2022409b40db8b66136a053c5ab04c6)) (q (ReplayFast.packedGroup 6 0x21e20d801b000639bc0b8837b22d500d60438023009e00c420d801b0006009c6c08e891c66010c19b81370069021e011804f0036000c72b40359cf60e2412084f3239900a601180310036000c04380268047013c20d8027004600a401a9059007a02940548091020e391a054c453031900d60148023009e00c401a80911c5100d6018841b017d00a6011804f004e02a4012803504be00a482c81071d2e15040554029804e010c018841b00363a0c8d481270fa6187c3cb91bf01e9008e011804f0836036c01880271c52387482c80ae8047013c01380b10046097c0128043066e00a40838e77024246fa02ac783077d00a60138043066e00c420d90590a8e03d41c48241237e0ab409f91cd0f22059c3d680291bed009601380eb20b20152011cd63003601f400180311c9a04ec72981710a76009c1ef805d083645ac83b87cb0046002c77386d1225639642f186b50a9a108c0128de08163013c018801b00fa000c6ad8e291c3a04ec057c1071c5d02ae20d8437045a0ed201ac41b0036009c7288d6309ba46a40218de10f9a187c3c180348153013c20d801b004e356c7168e1d008613748d48dd70fa6187c3cb858681230e547f282430e8e1cfc3cb8ee70099022e1d98e7680ab358c0838d7c809f009c00d90eb0062000c02a8d811d1238cc82c804f1d41015620d805301b60152038c0270a76151474590591d45015602980310836006c03e802718fe38a402e905907be38bc29d817122d6064c011814502861b447168e23010638d2029c027003643ac0298d830a8a03ac02e841b20b20f7c6be81710da20aec011c7d30f96203c3e193510045014e013801b21d603ac20d80531af646a43e580890209014e00d807d007f102c02f402b8a760e52014c34300490076148808b052d006e00d8027003a35fc0188e8720b2448474f401d8036009c00e827700623a1c01f90591d3e250c0148dc902e2041c1c98ea501ce116c0158e99237a39e4117838e807f006c00e802704ee00c47438e3120b23a7c014816b1b9205c40838ea501ce0ebc22d802b1d3200fc54b8e78807f07d41c986ef04ee0c6c12081bb00e20eac24182f2803b009c00d8dc900623a1c02e8e550176106c021905907be3a7c046853b02e203fc00e876902820d6c005819908b63fc47648ea4803b009c00d8e550176010c6e480311d0e01741ef808d01fe416474f853b003a3a64054917702524b246ff401b807e006c029802720b2371c4a191c880a704b401fc01b019a00fa026c25f1eda331a01fc01b0136014c013803f009a017482c83df00aa394a040cf130b121c8a029c03f009a006c02980810856009c10480450b6208fc87489230e821f3488780bd0b4216745b94081804e017404d806ba0b20f7c75080558216402a029c823003500fe01f804d0036106c70e90d10e821f349248e5921a21d043e6880502b645ac72b8e510266394a01fc05300d60134620801b007e04c4717403f804e01741ef8055083643443a087cd24921d1c296803f100a159c46a85cf22d614c43458ea31d42039c03084711e260faa035c02720b20132029c01b01360d3a026c0311c9a01340138209003616c411f80bd05f216845a7404d803600c471d803101620c247144025881a130c08a40238bce0204288401b80460094026801b12860244029916b0f9a29ec6e284ad0201014e00d802700d6024402191bd00a614ec08d40919b8e02441ec8e968123371c8de8e770492034a035c0311d0a14ec070401b8036250c29d8a7b067a456a029d16b0faa1dcc3e987970a76009c1ef805d07124af40f8809101fe44fa00dce2f015e006c6e3404d804a008c6be853b01a1009601180e300a60094026806a811709a41338134809b009c05d87a9021200c4026402580a6009c20691bd030a394c725916b0faa1dcc7298db302e204fc012808a80a7014c055806b9ca601ac72840ab804e00c41d780e5009a0f7c055853322da1f2c059833d0ace47e4044842b1c6502ce02180bb016502ae01380bb075e37144ea81710156283c0ef817a809b009c6e08c93192e3a0c093804d03be39c2072c027017600c40218e85015e3a5c2a080b3951246045f34053804e010c01880531ca602cc70e862b1c9a45ac29d856724ee1f2c85883e91b661f0c72b8171021e1432071c0271882008c6be8d3f01c603946bd8533006245b46bb87d500ba0f7c3b9900b03a203fc80a40e5804e038c69f80231afa30fc0188d7700ba0f7c80580ff0a7645ac0b887cd0f961f543af8ee70ee640940cc8d4d025204fc8308d6f080e360427680e70d5a11fc9bf40e38046356c0868d7c806f1ddc07240178176005a011c027006e008c82c805b00623a0c2a080e1806203f202dc02720b2016a01bc0370046044c071802720b2259c2a0813901ea077c0938da11b8212cc1d880e0824f13740934139804e02ec18d801707aa04b410691f2824f00c46fb4113806e009c011803101c641642a089671c5237042b384dd086e37dc3e681df0b9a39c2071c031004e416474140ab9c5a044c73a4023804602ac071803681df12f42a3897f0d7d038e04b840d09ee16fc0778155006201f401380e320b2326407e85310d7d038e071802681df009c82c803101de39c472680d31b8102ae01b8053804e02ec021919e8047008c01b8053004e) (ReplayFast.packedGroup 6 0x3b9c3db876f136a02d405180d304c2018a019c1410e6e1cd439d87e50f820884773876f09ce12bc05a819d08a209841c683910e5204d43fd814f034603dc439401d9882033404b842d0a8e103401981b10cca02c42df801c80ef3ef409e89230e861ce49c3406d802600e402580d90206482414c874d0e9e036c3a0875f0e72409403380b103f2017c7aa8029081a0592031c54320a20674031880c8027004c0754033813242f42e0828c803b223c945811e802700cc07080e30026042c00e832900510076009810b01c2038c02180770082017a009c0e1002600a4071801d01b6052c208803d00ae108452590011dd203640588163099213644da85a901a608fc19d401d807a015c2108c41019a038c09e892314964004774873f01b202c40b187b7085a12f42a387b108de149c40b83bd01a6081422d83c1031e164c2cd805f075e1ebc56081530269004e07180cd188203841d880570026036c05d84210b62011405881df026a1a740368209003901b60d6805e802702ec07d90fb22ee017c09a801301610186064812b225d011625981671f49010602b8421046620c40d2806d0e9a07c42b08783039e067c82e403381d600cc022905901b2038c02f825101ce116c2b383df08560ebc41280b1027a292c87f800901b6052409a815315ad00ce02280eb077204e41d780e30052017c2b380410066066c085403387be018404b80e709da017405d81a9014226ac073847108560f7c8c6806109da416402e831f008602ec04f803317ce0234624848b03be020409a80f30d9203f45fe40a1808645dc19a4045808a028407580e30216416450580d8808b0284075804520b2038c08580d501b10116022905901c600a406d810b01b216c48de8233084a04d4876815c814305a407590590856017418f8209008a310404d83df21d213b407380cb00c246348058471090a03fc04080d901c6034c09e8171047e14f4050416981d61ea405d8028828f025c0a38168833707d40cd41b1812e103427b41ad834e0b9207ec6950d3a03f20d3c56700bd069611991b2833709140d0906d0ef2417204cc099098610220cbc44d0ead065627180e08327053c569411f823e04d2050c9390141063e2d887b101a63d641298561262a04d20c6c6f7016d05de0b3817682b31bdc5bd4001884e098c661823f000a00040ac418b82e218220b9c26302e506268088ede830b053c09a41839dc602da0bfd0890e9a428a053c427014d01ee92b807a828f4e6c0a3417d883e4a720b5c42702d505ee3f08704807700ec02581f31f9105760ae80b082f30c6c0b38b2b141a2de20bbc171015105d6058903b01d505ce0f5919282d7098c77f8f1a82bb04bc0ae402583ea09140128001057d00960fa825f048a00920afc3210e99056e1318eff077d055e27780aa828b017c3b280b08037006c1ab41438036496a09cc01b091104de00d8ec0826b006c73941338036363a098c01b1b1904b600d8cd2824f006c6a841218036364208dc01b1a4d045600d8e408227006c755410f80363af2086c01b1cc9042e00d8e4e8213006c733410780363982082c01b1b11040600d8eb681fb006c75d40f58036362a075c01b1a2503a600d8c9a81cb006c64f40e380363a42070c01b1d01036e00d8e8c81b3006c74740d380363a52068c01b1b85033600d8ca08183006c74940bf803634a205ec01b1d7102ce00d8e628163006c6fc40af80363832056c01b1c1d02ae00d8dda8153006c70540a5803633ca04ec01b1c09024600d8de48117006c68f4089803638da043c01b1b0901f600d8e5a80f3006c75640718036348a035c01b1a15017e00d8e2a80b7006c71f405980363882029c01b1c89013e00d8d06806f006c71e40318036357a015c01b1c8500a600d8d78804f006c6224025857e09fc00480370f21008e2b380948037008c012801b0006372a012c025083200c401180271b8241648e48dc6804b00ac01180271a7e3714014804f00621f343e98dc10ebe1e5c82c8025004e006c01183b71b4203a47cb402b8052008c00d85c3004e34fc02183371b7a4ae40498da102a2057a014c0230036009c6d990eb1a7d009601192b11b79008e014809b004e00c401280230036000c744805d00d500a600d802300523fb4015803104ee009400180271d1241647508079012100ae01280270036000c01490eb1cad00a6012801b00063602012c029004a026c060801b00060162012c029004e008c022801b004a00ac02991fd09ba1f2c044805b00be41646fe861f0115017e01880270046011400d81270c3e0ecc738405b80b6394a029c0290062009c7418e5120b2041c74b402b8036008c7f68129005200ac0188027008a2a5c876805f00a641640838dfd250a39da02fc031004e393482c911480a739c49428df68057006c00184f28053014c015813d009e014c20d82630051013e018802723fa45ac01ace8320b23a5a015c031003601f4205805f00e2014c20d8ff280531f343e587411dce26c404e40238836013c011802b005202940548087114200f401a40a9804600ac014804f0121029600d80030a8214ec76140918036000c72b8e9b0a82006c00180271d36360475080ad09ba010c0b887d51c021dcc30f91751cf500d600d800301b23922015c04f004600a401a80870036000c719802b1d41))) (q (q (ReplayFast.packedGroup 6 0x3600180c121d60034075874f0096004e081873900250046011842704c60efc5bd8787014a12a43b18060801b109c0068135005e098c008814c801b31040064011a09e2dec83d81670039003619b801902aa1b04207807b00a248bc16d82d50c2e1b340778180800f001c00680010262001408091bd026a000c09b8427008e098c87680af060e059c0c18060801b026c002800d01b5003e02e8831006900367f68129008e46f48768135001a02c400180c1084e059c81c874d0ebe1e0c18382630b66035a006c00d008e43b40588047237a03ec09a90ed1fda04a4004c0c902ce000c137830702221d8c3a8800f02120e2412d8008801f109c0c6400da37a04d402390ed1fda04a405280c902ce000c05f8427014a12a41318c6c80171d443f98753101e109c368853d02e24d447ab4009845e05e2003c007000a0004001803100561b9c08a80370276022400490eb013d00263738003000200c400280370276022402b85470c2a04d401580591e021d343c1800902a2055a004c5470c2a04d402c8389027e12f401083ab00e627b2003c115000a00dc02d8003005600040188171000e0164907874d0ea21d7c3b79025015605442618011004204d403f8052800f016c001802b000a00dc3738001006243ac027803f2412014c3a9880f018900160008029001200cc00280070035001600280b0801300140bb8033084e098c2d980b11f2e1d8c3a880b900160112002c005005a003c87580e3001e02ec0068005006600243d4801707aa00e2004c03301b2017c2568171014d0016019801b0012416400283d5006600e63de80e08013132400681350066006c3c988db001100b601680ea801b0034007827700da00b614c80d8801b003c13b8033084e00141ea806d009605ca003c0070016109c0068007896616ac213817f0a06001c3b3932c801f042c01685c30066003c09a811700360362016c039001e04d40168793021900e60078135005a043401984270ffe3b9c01c815900d500e609a88030fd23bd405987ff0f6e00cc2d5842720b201f41d880450122001400183d5010100b601687ff1dce0214031402d806631bc08b801b021d00961178584804701543a6400f8066042c12f8003001e053c137814115c100460a783b70239003e007801b0066042c0bb8cc70e9a1d7c007801b02ee050c46780b0801f042c00780250065003e019810b04be000c007826f046628ba007c0c3001e042c0a0800304de035402180650066097c02f823300822b240a7801c801f00cc2d5810b04be109c033800b001b003c7c740058036026c0018263000a1d343c88141001a41648278011026a053c0ef826f00fa28e4119804d26f601e2008c31b023201f400b80230111003600284c900131d34131842716f60122002c01b11b600143c98134800b026c00d82630f064a5403785ab084e1324008823300be053c0a08047000a08ac1828125024600b40638163016e1d3c39c806d009600e401e4005808e05040028009001a067c05a874f0e7200f4036c0eb03be042a01ec103206e0bea008c09b029e050400d82630f064a542d584270992000c268905b044e0024008819f060a3dec09281230032033c0b180b90ea21dbc02f808f1592064c13784d303be3bc4075401b8036038a00ec03d0139006e00e803300364164085807701c1006e00d803304c6109c001826f0136030c035878d109a013c83985bb0f0612ac024401b8066098c001826f00ca006c04d401d8006030404d90eb003a03aa024c5b304c6109c3a6880b016a413c05b80490116058c214846d07a617b4046406782ce4224076401d84c6109c02580b50e9e1ce43a68783013616cc06690eb081e025c0a08fef020600e403381f10142132400e844d26e201b430f8aeb029e006402f812503424a6a00ec78300de037c06e801d018e00341158305064a061409240a1884e012c9c780b080db0f546208135077e017c89384290ffa0994036401b81861e3400d82131435027e820804e81370004014408d88520bb2040c109234201f203bc86b0ea6203c0be406da2e23cda034c53d072d007e00f8fda80bb098c83d400180060004060403d814a41640544001800200f402f805d01c2015c034405d807a017c03680eb20b2062c06c403d80da03ac09e809b04c600f409a807701c201741ef90592016036407f817120f61d343a887410ebe1dbc87890250332036c0588531237101de13181e2807b098c01e81e301c100f603680eb027a00f482c80d920f608ec7d640018002038a036c03304c6109c7fa8b7a80d3109c1318eff1fa1018e00181371eea097c08d907b12f2043c82c81128067000c060401d80de1e0c82b80dc802707e40de40038006038c00e80130072040c0258076803b00a4036842d002601940668c41003a0f8c1f2842101c211b40a380db0066034c2a5866b1f32426c0ba8403106e08dc1ea92ee80670504081803900963cf43f587e70a5a1ce4034401d8096007406d938f016213240a0810301ca03a401c842d0b62018c070846d0cd6034c27586930312058c0b7816d0a5e1b3c040873700661f941f38f3c81031a4c08180390096464c03385a10b4605ec97e4069a5fa464c2d0806680c7012c9c780b10992050408180e501d200e428083db232601a439b87350e76058c0b7816d0fca) (ReplayFast.packedGroup 4 0x2c43cb84c31e76002a007c09b001e00cc075804301f602ec19b9055028a04d2007c04b0136103400392090e9a1d7c0199025016205447f5816b00bd003606480f0801707bc09a4009a41e097c0054007800e000400481310002003c0938167001a021c02b83b1000604cc13191290e9a032438c400f801a001400081050816009c0c88003001e1b048dc8153030e151c1a58457085e3f6c04c400f800200340438057000604cc213815b026900360028001020a009c0c881ab001a04d4007801101ea05c4001814d02650046830840b003e31d2007c1ab001a04d400080030266049c00790590021003e0008191000a0414007803f0241003e00080f5000604cc2138068801b001400081050816009c0c886c101060484006800f024d003600180010266098c006400f800600040998427000a041403480f520b240cc0cb812c801b00040138191000a04140418121000604cc21390612372061c90a854708ae11ec07a8fdb02e2002c9958edf0ae204b42aa93008013001c00280e30012003487580710096003c009874e801f0014004800d21d601c40018ec7017900360028009000602f4083800d00e2003c0048005020e000c0af80bc801b000c0028009017a040c01d4009801a06bc0068075026a000c00480ad01260242004c12f0011)) (q (ReplayFast.packedGroup 3 0xa40058033001212f42068003000e04d40aa91bd0d72017c12287f101d641640ca400b801600cc0048003000e03ac82c85f701c1002e00180250065000e001800980120362001c10b001a002c1dc809b0066001400380030b8615f4008800f075e301407c92db0b1a085c02180bb002a0b1414a83370751004600380030066002c2be83b9000a026c02391bd0ade04d411e8ba8801b002c1dc80050136003402380fb21da449c0ba400d80be003c00284bd013607bc006400f834e001a006c135012a00ca005c0e1000a026c0018160800b001406d4009800a036c007809b000e00cc085825f0012483c00680d30ea6) (ReplayFast.packedGroup 0 0x6880050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28201 : (runProg 6 (evenMask 217) (s28201,get4 s28201 0) p28201).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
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
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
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
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h34 h38 h52 h56 h71 h74 h80 h85 h86 h98 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s28201 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3811,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1016,(R Z4768 u8 8),Z1016,Z1016⟩,⟨(R u101 Z1899 101),(R (R Z5848 u56 56) u120 120),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2857 u120 120),(R (R Z7360 u34 34) u98 98),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z182,Z4114,Z182,Z182⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4875 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2254 108),Z6366,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z3143 121),(R (R (R Z7733 u34 34) u98 98) u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u16 (R u10 Z566 10) 16),(R (R Z4406 u56 56) u120 120),(R u16 (R u10 Z566 10) 16),(R u16 (R u10 Z566 10) 16)⟩,⟨(R u91 Z1430 91),Z5152,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2382,Z6795,Z2382,Z2382⟩,Z3280⟩,⟨⟨(R (R Z775 u71 71) u80 80),Z4616,(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨(R u91 Z1598 91),(R Z5433 u86 86),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2604 52),(R (R Z6999 u34 34) u98 98),(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3859,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1057 21),(R Z4790 u8 8),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u37 Z1971 37),(R (R Z5989 u34 34) u98 98),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2942 121),(R Z7504 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4166,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4902 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2270 108),(R (R (R Z6540 u34 34) u98 98) u104 104),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3181,(R (R Z7761 u34 34) u98 98),Z3181,Z3181⟩⟩,⟨⟨Z666,Z4460,Z666,Z666⟩,⟨Z1503,(R (R Z5188 u56 56) u120 120),Z1503,Z1503⟩,⟨Z2426,Z6851,Z2426,Z2426⟩,(R Z3314 u120 120)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4666,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1647,(R (R (R Z5490 u56 56) u86 86) u120 120),Z1647,Z1647⟩,⟨(R u52 Z2663 52),(R (R (R Z7058 u34 34) u71 71) u98 98),(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3572⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R Z3974 u8 8),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1106,(R (R (R (R Z4809 u8 8) u56 56) u86 86) u120 120),Z1106,Z1106⟩,⟨(R u121 Z2096 121),Z6066,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2977 121),(R Z7543 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R (R Z403 u71 71) u80 80) u104 104),Z4218,(R (R (R Z403 u71 71) u80 80) u104 104),(R (R (R Z403 u71 71) u80 80) u104 104)⟩,⟨(R u91 Z1378 91),Z5082,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2310 101),Z6584,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3204,(R Z7815 u104 104),Z3204,Z3204⟩⟩,⟨⟨(R u16 (R u10 Z684 10) 16),Z4524,(R u16 (R u10 Z684 10) 16),(R u16 (R u10 Z684 10) 16)⟩,⟨Z1521,Z5251,Z1521,Z1521⟩,⟨(R u16 Z2450 16),(R Z6892 u71 71),(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3373⟩,⟨⟨Z913,Z4704,Z913,Z913⟩,⟨Z1791,Z5606,Z1791,Z1791⟩,⟨(R u101 Z2740 101),(R (R (R Z7128 u34 34) u71 71) u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4062 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1160 21),(R Z4840 u8 8),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z2193 u44 44),(R (R (R Z6129 u34 34) u71 71) u98 98),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R Z3075 u44 44),(R Z7661 u104 104),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u10 Z485 10),Z4306,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u27 Z1396 27),(R (R Z5111 u56 56) u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2350 u38 38),(R Z6739 u71 71),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3251⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R (R Z4574 u56 56) u120 120),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R Z1552 u86 86),(R (R Z5378 u56 56) u120 120),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2541,Z6954,Z2541,Z2541⟩,Z3445⟩,⟨⟨(R u91 Z967 91),(R Z4751 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R Z5749 u56 56) u120 120),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨Z2806,(R (R Z7333 u34 34) u98 98),Z2806,Z2806⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3818,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1027,(R Z4774 u8 8),Z1027,Z1027⟩,⟨(R u101 Z1904 101),(R (R Z5857 u56 56) u120 120),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u57 Z2924 57),(R Z7371 u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z187,Z4128,Z187,Z187⟩,⟨Z1235,(R Z4883 u8 8),Z1235,Z1235⟩,⟨(R u108 Z2258 108),(R (R Z6454 u34 34) u98 98),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3155,(R (R Z7739 u34 34) u98 98),Z3155,Z3155⟩⟩,⟨⟨(R u108 Z611 108),Z4426,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1470,Z5163,Z1470,Z1470⟩,⟨Z2398,(R (R Z6819 u34 34) u98 98),Z2398,Z2398⟩,Z3291⟩,⟨⟨(R u16 Z781 16),Z4624,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u16 Z1620 16),(R Z5444 u86 86),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R Z2642 u116 116),(R Z7010 u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R (R Z4795 u8 8) u56 56) u120 120),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1995 101),Z5994,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2946,(R (R Z7522 u34 34) u98 98),Z2946,Z2946⟩⟩,⟨⟨Z295,Z4178,Z295,Z295⟩,⟨Z1307,(R Z5058 u86 86),Z1307,Z1307⟩,⟨(R u108 Z2275 108),(R (R Z6552 u34 34) u98 98),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3192,(R (R Z7768 u34 34) u98 98),Z3192,Z3192⟩⟩,⟨⟨Z671,Z4468,Z671,Z671⟩,⟨Z1507,(R (R Z5204 u56 56) u120 120),Z1507,Z1507⟩,⟨Z2431,(R Z6861 u104 104),Z2431,Z2431⟩,Z3319⟩,⟨⟨(R Z878 u85 85),Z4676,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1655 u80 80),(R (R (R Z5499 u56 56) u86 86) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2700,(R Z7065 u71 71),Z2700,Z2700⟩,Z3589⟩⟩,⟨⟨⟨Z88,(R Z3983 u8 8),Z88,Z88⟩,⟨Z1110,(R Z4814 u8 8),Z1110,Z1110⟩,⟨(R u121 Z2109 121),Z6078,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2981 121),Z7559,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4250,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1382 91),(R Z5088 u86 86),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2317 101),Z6678,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3208⟩,⟨⟨(R u10 Z688 10),Z4536,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1530,(R (R Z5308 u56 56) u120 120),Z1530,Z1530⟩,⟨Z2464,Z6920,Z2464,Z2464⟩,Z3380⟩,⟨⟨Z929,(R (R Z4714 u56 56) u120 120),Z929,Z929⟩,⟨Z1808,Z5661,Z1808,Z1808⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R (R Z7134 u34 34) u71 71) u98 98),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3670⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4076,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1183,(R Z4847 u8 8),Z1183,Z1183⟩,⟨(R u108 Z2198 108),(R Z6150 u71 71),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R Z3100 u116 116),Z7673,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4320 u86 86),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1401 27),Z5115,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2358,(R Z6746 u71 71),Z2358,Z2358⟩,Z3259⟩,⟨⟨(R u16 Z727 16),Z4584,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u27 Z1565 27),Z5403,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2574,Z6976,Z2574,Z2574⟩,Z3463⟩,⟨⟨(R u91 Z979 91),(R Z4755 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1885 37),(R (R Z5775 u56 56) u120 120),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2829 u56 56),Z7340,(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3825,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1037 u116 116),(R (R (R Z4780 u8 8) u56 56) u120 120),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R Z1957 u98 98) u104 104),(R (R Z5869 u56 56) u120 120),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R u121 Z2932 121),(R Z7376 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z191,Z4144,Z191,Z191⟩,⟨(R (R Z1250 u86 86) u120 120),(R Z4888 u8 8),(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,⟨(R u108 Z2262 108),Z6514,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3168,(R (R (R Z7745 u34 34) u98 98) u104 104),Z3168,Z3168⟩⟩,⟨⟨(R Z639 u5 5),Z4438,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1494 u85 85),(R (R Z5174 u56 56) u120 120),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2407,(R (R Z6839 u34 34) u98 98),Z2407,Z2407⟩,Z3297⟩,⟨⟨(R u16 Z789 16),Z4650,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u16 Z1625 16),(R Z5454 u86 86),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u52 Z2649 52),(R Z7015 u104 104),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 Z1098 21),(R (R Z4800 u8 8) u86 86),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R (R Z2032 u38 38) u56 56),Z6026,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u57 Z2954 57),(R (R Z7528 u34 34) u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4186,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1344,(R (R Z5069 u56 56) u120 120),Z1344,Z1344⟩,⟨(R u37 Z2284 37),(R (R Z6564 u34 34) u98 98),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3196,Z7786,Z3196,Z3196⟩⟩,⟨⟨(R u16 Z675 16),(R (R Z4498 u56 56) u120 120),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1511,(R Z5211 u86 86),Z1511,Z1511⟩,⟨Z2435,Z6881,Z2435,Z2435⟩,Z3339⟩,⟨⟨Z898,Z4686,Z898,Z898⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5507 u86 86),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7089 u71 71),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4010 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1114,(R Z4825 u8 8),Z1114,Z1114⟩,⟨(R u10 Z2136 10),Z6082,(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7646 u34 34) u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z455 u74 74),Z4268,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1387 91),(R Z5092 u86 86),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2329,Z6722,Z2329,Z2329⟩,Z3219⟩,⟨⟨Z706,Z4546,Z706,Z706⟩,⟨Z1539,(R (R Z5348 u56 56) u120 120),Z1539,Z1539⟩,⟨Z2488,(R Z6924 u104 104),Z2488,Z2488⟩,Z3386⟩,⟨⟨Z933,Z4724,Z933,Z933⟩,⟨Z1815,(R (R Z5702 u56 56) u120 120),Z1815,Z1815⟩,⟨Z2784,(R Z7140 u71 71),Z2784,Z2784⟩,Z3692⟩⟩,⟨⟨⟨Z172,Z4086,Z172,Z172⟩,⟨(R (R Z1198 u71 71) u85 85),(R Z4861 u8 8),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u108 Z2205 108),(R (R Z6254 u34 34) u98 98),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z3111 57),(R (R Z7688 u34 34) u98 98),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4332 u86 86),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1422 91),Z5131,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2371,Z6770,Z2371,Z2371⟩,Z3265⟩,⟨⟨(R u16 Z733 16),Z4594,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u91 Z1584 91),Z5409,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2591 u98 98) u116 116),Z6983,(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,Z3473⟩,⟨⟨Z989,(R Z4759 u8 8),Z989,Z989⟩,⟨(R u101 Z1891 101),(R (R Z5783 u56 56) u120 120),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2847,Z7347,Z2847,Z2847⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3841,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1044 21),(R (R Z4784 u8 8) u86 86),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1961 37),(R Z5957 u71 71),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2938 121),Z7391,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4154,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z4898 u8 8) u56 56) u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2266 108),(R (R Z6536 u34 34) u98 98),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3175,(R (R Z7756 u34 34) u98 98),Z3175,Z3175⟩⟩,⟨⟨(R Z644 u5 5),Z4448,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R Z1499 u85 85),Z5180,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2417,(R (R Z6845 u34 34) u98 98),Z2417,Z2417⟩,Z3306⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R (R Z4658 u56 56) u120 120),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1636,(R (R (R Z5469 u56 56) u86 86) u120 120),Z1636,Z1636⟩,⟨(R u52 Z2656 52),Z7028,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3551⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3881,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u21 Z1102 21),(R (R Z4804 u8 8) u86 86),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z6046,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2973 121),Z7534,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z326 u5 5),Z4207,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1356 u74 74),Z5076,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u37 Z2296 37),(R Z6572 u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3200,(R Z7806 u104 104),Z3200,Z3200⟩⟩,⟨⟨Z679,Z4514,Z679,Z679⟩,⟨Z1515,(R (R (R Z5218 u56 56) u86 86) u120 120),Z1515,Z1515⟩,⟨Z2443,(R Z6887 u71 71),Z2443,Z2443⟩,Z3353⟩,⟨⟨Z906,(R (R Z4694 u56 56) u120 120),Z906,Z906⟩,⟨Z1765,(R (R Z5582 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u101 Z2729 101),(R Z7115 u71 71),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4036 u8 8) u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1150 21),(R (R (R Z4834 u8 8) u56 56) u120 120),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R (R Z2168 u74 74) u98 98),Z6100,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7651 u34 34) u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u10 Z478 10),Z4292,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u91 Z1391 91),(R (R (R Z5098 u56 56) u86 86) u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2341,(R Z6732 u71 71),Z2341,Z2341⟩,Z3240⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4554,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R Z1548 u86 86),Z5370,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u121 Z2525 121),Z6931,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3413⟩,⟨⟨(R u27 Z941 27),(R Z4733 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1825,(R (R Z5734 u56 56) u120 120),Z1825,Z1825⟩,⟨(R (R Z2802 u86 86) u120 120),Z7311,(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩,Z3716⟩⟩,⟨⟨⟨Z176,Z4098,Z176,Z176⟩,⟨Z1202,(R Z4866 u8 8),Z1202,Z1202⟩,⟨Z2222,Z6282,Z2222,Z2222⟩,⟨(R u121 Z3132 121),(R (R Z7694 u34 34) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u91 Z557 91),(R (R (R Z4355 u56 56) u86 86) u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1426 91),Z5137,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2378,Z6776,Z2378,Z2378⟩,Z3271⟩,⟨⟨(R (R Z771 u71 71) u80 80),(R (R Z4606 u56 56) u120 120),(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨(R u91 Z1591 91),(R Z5420 u86 86),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2595 52),(R (R (R Z6993 u34 34) u98 98) u104 104),(R u52 Z2595 52),(R u52 Z2595 52)⟩,Z3491⟩,⟨⟨(R u52 Z1005 52),(R (R (R Z4764 u8 8) u56 56) u120 120),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u101 Z1895 101),(R (R Z5811 u56 56) u120 120),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2853 u120 120),(R (R (R Z7354 u34 34) u98 98) u104 104),(R Z2853 u120 120),(R Z2853 u120 120)⟩,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3814,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1018,(R (R Z4769 u8 8) u86 86),Z1018,Z1018⟩,⟨(R u101 Z1901 101),(R (R Z5849 u56 56) u120 120),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2858,(R (R Z7361 u34 34) u98 98),Z2858,Z2858⟩⟩,⟨⟨Z184,Z4115,Z184,Z184⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4876 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2255 108),(R Z6370 u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z3144 121),(R (R Z7735 u34 34) u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u16 (R u10 Z576 10) 16),(R (R Z4408 u56 56) u120 120),(R u16 (R u10 Z576 10) 16),(R u16 (R u10 Z576 10) 16)⟩,⟨Z1446,(R (R Z5153 u56 56) u120 120),Z1446,Z1446⟩,⟨Z2388,(R (R Z6796 u34 34) u98 98),Z2388,Z2388⟩,Z3283⟩,⟨⟨(R Z776 u71 71),Z4618,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1606,(R (R (R Z5439 u56 56) u86 86) u120 120),Z1606,Z1606⟩,⟨Z2632,(R (R Z7000 u34 34) u98 98),Z2632,Z2632⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3860,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z4791 u8 8),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1972 37),(R (R Z5990 u34 34) u98 98),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2943 121),(R (R Z7512 u34 34) u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4168,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4917 u56 56) u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2271 108),(R (R Z6545 u34 34) u98 98),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3186,(R (R Z7762 u34 34) u98 98),Z3186,Z3186⟩⟩,⟨⟨Z668,Z4462,Z668,Z668⟩,⟨Z1504,Z5190,Z1504,Z1504⟩,⟨Z2427,(R Z6857 u104 104),Z2427,Z2427⟩,(R Z3315 u120 120)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4668,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1650,(R Z5492 u86 86),Z1650,Z1650⟩,⟨(R u52 Z2667 52),(R Z7059 u71 71),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3978 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1107,(R (R Z4810 u8 8) u86 86),Z1107,Z1107⟩,⟨(R u121 Z2100 121),(R Z6070 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2978 121),(R Z7544 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R (R (R Z404 u71 71) u80 80) u104 104),Z4220,(R (R (R Z404 u71 71) u80 80) u104 104),(R (R (R Z404 u71 71) u80 80) u104 104)⟩,⟨(R u91 Z1379 91),Z5083,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2311 101),Z6594,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3205,Z7835,Z3205,Z3205⟩⟩,⟨⟨(R u16 Z685 16),Z4526,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1526,(R (R Z5273 u56 56) u120 120),Z1526,Z1526⟩,⟨(R u16 Z2451 16),(R (R Z6893 u71 71) u104 104),(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3375⟩,⟨⟨Z918,Z4708,Z918,Z918⟩,⟨Z1796,Z5610,Z1796,Z1796⟩,⟨Z2753,(R (R (R (R Z7129 u34 34) u71 71) u98 98) u104 104),Z2753,Z2753⟩,Z3663⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z4064 u86 86),(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u21 Z1164 21),(R Z4842 u8 8),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2194 u44 44),(R (R (R Z6130 u34 34) u71 71) u98 98),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u108 Z3090 108),(R Z7662 u104 104),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z512,Z4308,Z512,Z512⟩,⟨(R u27 Z1397 27),Z5112,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2351 u38 38),(R (R Z6740 u71 71) u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3252⟩,⟨⟨Z724,(R (R Z4576 u56 56) u120 120),Z724,Z724⟩,⟨(R u27 Z1554 27),Z5379,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 Z2542 52),(R (R Z6972 u34 34) u98 98),(R u52 Z2542 52),(R u52 Z2542 52)⟩,Z3446⟩,⟨⟨(R u91 Z971 91),(R Z4752 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1879 37),(R (R Z5757 u56 56) u120 120),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2821,Z7334,Z2821,Z2821⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3820,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1029,(R Z4776 u8 8),Z1029,Z1029⟩,⟨(R u101 Z1939 101),(R (R Z5863 u56 56) u120 120),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u57 Z2929 57),(R Z7372 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z188,(R Z4130 u86 86),Z188,Z188⟩,⟨Z1244,(R (R (R Z4885 u8 8) u56 56) u120 120),Z1244,Z1244⟩,⟨(R u108 Z2259 108),(R (R Z6494 u34 34) u98 98),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3158,(R (R Z7740 u34 34) u98 98),Z3158,Z3158⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4428,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1476,Z5165,Z1476,Z1476⟩,⟨Z2401,(R Z6821 u104 104),Z2401,Z2401⟩,Z3293⟩,⟨⟨(R u16 Z783 16),Z4632,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1621,(R (R (R Z5450 u56 56) u86 86) u120 120),Z1621,Z1621⟩,⟨(R Z2644 u116 116),(R Z7011 u104 104),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z4797 u8 8),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1996 101),Z6006,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2947 57),(R (R (R Z7523 u34 34) u98 98) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z296 u86 86),Z4180,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u10 Z1319 10),Z5061,(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨Z2276,(R (R Z6558 u34 34) u98 98),Z2276,Z2276⟩,⟨Z3193,(R Z7773 u104 104),Z3193,Z3193⟩⟩,⟨⟨(R u16 (R u10 Z672 10) 16),Z4472,(R u16 (R u10 Z672 10) 16),(R u16 (R u10 Z672 10) 16)⟩,⟨Z1508,(R Z5208 u86 86),Z1508,Z1508⟩,⟨Z2432,Z6873,Z2432,Z2432⟩,Z3321⟩,⟨⟨Z883,(R (R Z4678 u56 56) u120 120),Z883,Z883⟩,⟨(R Z1656 u80 80),(R (R (R Z5503 u56 56) u86 86) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u37 Z2703 37),(R (R (R Z7085 u34 34) u71 71) u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3986 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1111,(R Z4819 u8 8),Z1111,Z1111⟩,⟨Z2112,Z6079,Z2112,Z2112⟩,⟨(R u121 Z2982 121),(R (R Z7633 u34 34) u98 98),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4256 u86 86),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1383 91),(R Z5089 u86 86),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2320 101),Z6688,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3209⟩,⟨⟨(R u10 Z689 10),(R (R Z4538 u56 56) u120 120),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1533,(R Z5314 u86 86),Z1533,Z1533⟩,⟨(R u108 Z2467 108),Z6921,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3382⟩,⟨⟨(R Z930 u86 86),(R (R Z4716 u56 56) u120 120),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1812,(R (R Z5676 u56 56) u120 120),Z1812,Z1812⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R (R Z7135 u34 34) u71 71) u98 98),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3689⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4078,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1195 u71 71) u85 85),(R Z4849 u8 8),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u108 Z2200 108),(R Z6162 u71 71),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨Z3105,Z7675,Z3105,Z3105⟩⟩,⟨⟨(R u91 Z541 91),(R Z4324 u86 86),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1403 27),Z5116,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2365,Z6765,Z2365,Z2365⟩,Z3260⟩,⟨⟨(R u16 Z728 16),Z4586,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u27 Z1566 27),(R (R Z5404 u56 56) u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2585,Z6977,Z2585,Z2585⟩,Z3469⟩,⟨⟨(R u91 Z980 91),(R Z4756 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5776,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R Z2830 u56 56),Z7341,(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3830,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1038 u116 116),(R Z4781 u8 8),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1958,(R (R Z5870 u56 56) u120 120),Z1958,Z1958⟩,⟨(R u121 Z2933 121),Z7383,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z192,Z4146,Z192,Z192⟩,⟨(R (R Z1251 u86 86) u120 120),(R (R (R Z4890 u8 8) u56 56) u120 120),(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨(R u108 Z2263 108),(R (R Z6533 u34 34) u98 98),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3172,(R (R (R Z7746 u34 34) u98 98) u104 104),Z3172,Z3172⟩⟩,⟨⟨(R Z640 u5 5),Z4442,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1495 u85 85),Z5175,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2409,(R (R (R Z6840 u34 34) u98 98) u104 104),Z2409,Z2409⟩,Z3300⟩,⟨⟨(R u16 Z790 16),Z4652,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u16 Z1626 16),(R (R (R Z5460 u56 56) u86 86) u120 120),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u52 Z2650 52),Z7022,(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3876,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 Z1099 21),(R (R Z4801 u8 8) u86 86),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z6030 u71 71),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2955 57),(R (R Z7529 u34 34) u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z4194 u86 86),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1351,Z5072,Z1351,Z1351⟩,⟨(R u37 Z2285 37),(R (R Z6566 u34 34) u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3197,Z7790,Z3197,Z3197⟩⟩,⟨⟨(R u10 Z676 10),(R (R Z4500 u56 56) u120 120),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1512,(R Z5214 u86 86),Z1512,Z1512⟩,⟨Z2437,Z6882,Z2437,Z2437⟩,Z3341⟩,⟨⟨Z901,Z4688,Z901,Z901⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z5528 u56 56) u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R (R Z7108 u34 34) u71 71) u98 98),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4022 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1115,(R Z4826 u8 8),Z1115,Z1115⟩,⟨(R (R Z2138 u34 34) u44 44),Z6084,(R (R Z2138 u34 34) u44 44),(R (R Z2138 u34 34) u44 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7647 u34 34) u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u10 Z471 10),Z4278,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u91 Z1388 91),(R Z5093 u86 86),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2330,(R Z6723 u104 104),Z2330,Z2330⟩,Z3233⟩,⟨⟨Z707,Z4548,Z707,Z707⟩,⟨Z1542,(R (R Z5359 u56 56) u120 120),Z1542,Z1542⟩,⟨(R u57 Z2497 57),Z6926,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3388⟩,⟨⟨(R Z934 u86 86),Z4728,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1817,(R (R Z5703 u56 56) u120 120),Z1817,Z1817⟩,⟨Z2796,(R (R Z7147 u71 71) u104 104),Z2796,Z2796⟩,Z3694⟩⟩,⟨⟨⟨Z173,Z4090,Z173,Z173⟩,⟨(R Z1199 u71 71),(R Z4862 u8 8),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z2207,Z6258,Z2207,Z2207⟩,⟨(R u57 Z3112 57),(R (R (R Z7689 u34 34) u98 98) u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4344 u86 86),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1423 91),(R (R Z5134 u56 56) u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2374,(R Z6771 u104 104),Z2374,Z2374⟩,Z3267⟩,⟨⟨Z739,Z4596,Z739,Z739⟩,⟨(R u91 Z1585 91),(R (R Z5412 u56 56) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2592 u98 98),Z6986,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3475⟩,⟨⟨Z1001,(R Z4760 u8 8),Z1001,Z1001⟩,⟨(R u101 Z1892 101),(R (R Z5784 u56 56) u120 120),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2849,Z7350,Z2849,Z2849⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3843,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1046 21),(R Z4785 u8 8),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u37 Z1962 37),(R Z5959 u71 71),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2939 121),Z7395,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z247,Z4156,Z247,Z247⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z4899 u8 8) u56 56) u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2267 108),(R (R (R Z6537 u34 34) u98 98) u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3176,(R (R Z7757 u34 34) u98 98),Z3176,Z3176⟩⟩,⟨⟨Z647,Z4452,Z647,Z647⟩,⟨Z1500,(R (R Z5183 u56 56) u120 120),Z1500,Z1500⟩,⟨Z2418,(R (R Z6846 u34 34) u98 98),Z2418,Z2418⟩,Z3309⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R (R Z4659 u56 56) u120 120),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1641,(R (R (R Z5477 u56 56) u86 86) u120 120),Z1641,Z1641⟩,⟨(R u52 Z2657 52),Z7030,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1103 21),(R (R Z4805 u8 8) u86 86),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u57 Z2067 57),Z6058,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2974 121),Z7536,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z391,Z4208,Z391,Z391⟩,⟨(R Z1357 u74 74),Z5077,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2299,Z6578,Z2299,Z2299⟩,⟨Z3201,(R Z7807 u104 104),Z3201,Z3201⟩⟩,⟨⟨Z681,Z4518,Z681,Z681⟩,⟨Z1516,(R Z5221 u86 86),Z1516,Z1516⟩,⟨(R u16 Z2444 16),(R Z6889 u71 71),(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3355⟩,⟨⟨Z908,(R (R Z4696 u56 56) u120 120),Z908,Z908⟩,⟨Z1786,Z5587,Z1786,Z1786⟩,⟨(R u101 Z2732 101),(R Z7116 u71 71),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4044 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1151 21),(R Z4836 u8 8),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2170,(R Z6106 u71 71),Z2170,Z2170⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7652 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u10 Z480 10),(R (R Z4298 u56 56) u120 120),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u91 Z1392 91),(R Z5099 u86 86),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2342,(R Z6734 u71 71),Z2342,Z2342⟩,Z3241⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4562,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1549,Z5372,Z1549,Z1549⟩,⟨(R u121 Z2529 121),(R (R Z6949 u34 34) u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3417⟩,⟨⟨(R u27 Z945 27),(R (R Z4736 u8 8) u86 86),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u52 Z1828 52),(R (R Z5739 u56 56) u120 120),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R (R Z2803 u86 86) u120 120),(R Z7312 u104 104),(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩,Z3718⟩⟩,⟨⟨⟨Z178,Z4100,Z178,Z178⟩,⟨Z1203,(R Z4869 u8 8),Z1203,Z1203⟩,⟨(R u108 Z2250 108),Z6358,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z3136 121),(R (R Z7695 u34 34) u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u91 Z558 91),(R (R (R Z4356 u56 56) u86 86) u120 120),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1427 91),(R (R Z5144 u56 56) u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2379,Z6777,Z2379,Z2379⟩,Z3274⟩,⟨⟨(R (R Z772 u71 71) u80 80),(R (R Z4608 u56 56) u120 120),(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨(R u91 Z1592 91),(R (R (R Z5427 u56 56) u86 86) u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2597 52),(R (R Z6995 u34 34) u98 98),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3495⟩,⟨⟨(R u52 Z1008 52),(R Z4765 u8 8),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u101 Z1896 101),(R (R Z5812 u56 56) u120 120),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2854 u120 120),(R (R Z7356 u34 34) u98 98),(R Z2854 u120 120),(R Z2854 u120 120)⟩,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3816,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1021,(R Z4770 u8 8),Z1021,Z1021⟩,⟨(R u101 Z1902 101),(R (R Z5853 u56 56) u120 120),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z2915 57),(R Z7362 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z185,Z4118,Z185,Z185⟩,⟨Z1232,(R Z4880 u8 8),Z1232,Z1232⟩,⟨(R u108 Z2256 108),Z6382,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z3149 121),(R (R Z7736 u34 34) u98 98),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u16 (R u10 Z577 10) 16),Z4416,(R u16 (R u10 Z577 10) 16),(R u16 (R u10 Z577 10) 16)⟩,⟨Z1447,Z5154,Z1447,Z1447⟩,⟨Z2389,Z6797,Z2389,Z2389⟩,(R Z3285 u56 56)⟩,⟨⟨(R u16 Z778 16),Z4620,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u16 Z1609 16),(R Z5441 u86 86),(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨Z2639,(R Z7001 u104 104),Z2639,Z2639⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z4792 u8 8),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1973 37),(R (R Z5991 u34 34) u98 98),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2944 121),Z7513,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z288,(R (R Z4174 u56 56) u120 120),Z288,Z288⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4948 u56 56) u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2272 108),(R (R Z6546 u34 34) u98 98),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3187,(R (R Z7766 u34 34) u98 98),Z3187,Z3187⟩⟩,⟨⟨Z669,Z4464,Z669,Z669⟩,⟨Z1505,Z5191,Z1505,Z1505⟩,⟨Z2429,(R Z6858 u104 104),Z2429,Z2429⟩,(R Z3316 u120 120)⟩,⟨⟨(R u65 Z859 65),Z4670,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1653 u80 80),(R Z5493 u86 86),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R u52 Z2670 52) u56 56),(R (R Z7060 u71 71) u104 104),(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3980 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,(R (R Z4811 u8 8) u86 86),Z1108,Z1108⟩,⟨(R u121 Z2102 121),(R Z6072 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2979 121),(R Z7545 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4227,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u91 Z1380 91),(R (R Z5084 u56 56) u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2313 101),(R Z6606 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3206,Z7836,Z3206,Z3206⟩⟩,⟨⟨(R u16 Z686 16),Z4528,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1527,(R (R Z5294 u56 56) u120 120),Z1527,Z1527⟩,⟨(R u16 Z2455 16),(R Z6896 u71 71),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3376⟩,⟨⟨Z924,(R (R Z4710 u56 56) u120 120),Z924,Z924⟩,⟨Z1799,(R (R Z5613 u56 56) u120 120),Z1799,Z1799⟩,⟨Z2771,(R (R (R Z7131 u34 34) u71 71) u98 98),Z2771,Z2771⟩,Z3666⟩⟩,⟨⟨⟨Z141,Z4070,Z141,Z141⟩,⟨Z1173,(R Z4844 u8 8),Z1173,Z1173⟩,⟨(R Z2195 u44 44),(R (R (R Z6131 u34 34) u71 71) u98 98),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u108 Z3094 108),(R Z7664 u104 104),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u27 Z518 27),Z4310,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1399 27),Z5113,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2353 u38 38),(R Z6742 u71 71),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3257⟩,⟨⟨(R u16 Z725 16),Z4580,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u27 Z1559 27),(R (R Z5386 u56 56) u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 Z2552 52),Z6973,(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3447⟩,⟨⟨(R u91 Z973 91),(R (R Z4753 u8 8) u86 86),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1880 37),(R (R Z5770 u56 56) u120 120),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2824,(R Z7335 u104 104),Z2824,Z2824⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1032,(R Z4777 u8 8),Z1032,Z1032⟩,⟨(R u101 Z1940 101),(R (R Z5864 u56 56) u120 120),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2930 121),(R Z7374 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z189,Z4138,Z189,Z189⟩,⟨(R Z1248 u86 86),(R Z4886 u8 8),(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R u108 Z2260 108),(R (R Z6496 u34 34) u98 98),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3161,(R (R (R Z7742 u34 34) u98 98) u104 104),Z3161,Z3161⟩⟩,⟨⟨Z618,Z4430,Z618,Z618⟩,⟨Z1477,(R (R Z5168 u56 56) u120 120),Z1477,Z1477⟩,⟨Z2404,(R (R Z6829 u34 34) u98 98),Z2404,Z2404⟩,Z3294⟩,⟨⟨(R u16 Z784 16),(R (R Z4634 u56 56) u120 120),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u16 Z1622 16),(R Z5452 u86 86),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R Z2645 u116 116),(R Z7013 u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1096 21),(R Z4798 u8 8),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u101 Z1998 101),Z6010,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2949 57),(R (R Z7525 u34 34) u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z297 u86 86),Z4182,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u10 Z1324 10),Z5065,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u37 Z2278 37),(R (R Z6561 u34 34) u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3194,(R Z7775 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u16 Z673 16),Z4480,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1509,(R Z5209 u86 86),Z1509,Z1509⟩,⟨Z2433,Z6875,Z2433,Z2433⟩,Z3325⟩,⟨⟨Z894,(R (R Z4680 u56 56) u120 120),Z894,Z894⟩,⟨(R Z1657 u80 80),(R (R (R Z5504 u56 56) u86 86) u120 120),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u37 Z2706 37),(R Z7086 u71 71),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3599⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3995 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1112,(R (R (R Z4822 u8 8) u56 56) u120 120),Z1112,Z1112⟩,⟨Z2117,Z6080,Z2117,Z2117⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7643 u34 34) u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u65 Z447 65),Z4260,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1384 91),(R Z5090 u86 86),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2322 101),Z6717,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3210⟩,⟨⟨(R u10 Z690 10),(R (R Z4540 u56 56) u120 120),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1536,(R Z5316 u86 86),Z1536,Z1536⟩,⟨(R u108 Z2473 108),(R (R Z6922 u34 34) u98 98),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3384⟩,⟨⟨(R Z931 u86 86),(R (R Z4718 u56 56) u120 120),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1813,(R (R Z5689 u56 56) u120 120),Z1813,Z1813⟩,⟨(R Z2778 u38 38),(R (R (R Z7136 u34 34) u71 71) u98 98),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3690⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4080,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1196 u85 85),(R Z4852 u8 8),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2201 108),(R Z6166 u71 71),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z3106 57),Z7676,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4326 u86 86),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1404 27),Z5120,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2367,Z6768,Z2367,Z2367⟩,Z3263⟩,⟨⟨(R u16 Z729 16),Z4590,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u27 Z1571 27),Z5405,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2588 u98 98) u116 116),Z6980,(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,Z3470⟩,⟨⟨(R u91 Z982 91),(R Z4757 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1889 101),(R (R Z5779 u56 56) u120 120),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2832,(R (R Z7343 u34 34) u98 98),Z2832,Z2832⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1040 u116 116),(R Z4782 u8 8),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1959 37),(R (R Z5871 u56 56) u120 120),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2934 121),Z7387,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z193,Z4150,Z193,Z193⟩,⟨(R Z1252 u120 120),(R Z4891 u8 8),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u108 Z2264 108),(R (R Z6534 u34 34) u98 98),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3173,(R (R (R Z7747 u34 34) u98 98) u104 104),Z3173,Z3173⟩⟩,⟨⟨(R Z642 u5 5),Z4444,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1496,Z5177,Z1496,Z1496⟩,⟨Z2411,(R (R Z6842 u34 34) u98 98),Z2411,Z2411⟩,Z3302⟩,⟨⟨(R u16 Z796 16),Z4654,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1628,(R Z5462 u86 86),Z1628,Z1628⟩,⟨(R u52 Z2651 52),Z7024,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3548⟩⟩,⟨⟨⟨Z35,Z3879,Z35,Z35⟩,⟨(R u21 Z1100 21),(R (R Z4802 u8 8) u86 86),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6038,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2956 57),(R (R Z7530 u34 34) u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z4196 u86 86),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1354 u74 74),(R Z5073 u86 86),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u37 Z2291 37),(R (R Z6568 u34 34) u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3198,(R Z7803 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u10 Z677 10),Z4508,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1513,(R Z5215 u86 86),Z1513,Z1513⟩,⟨Z2438,Z6883,Z2438,Z2438⟩,Z3351⟩,⟨⟨Z904,Z4690,Z904,Z904⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5555 u56 56) u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z7110 u71 71) u104 104),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4024 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1148,(R Z4827 u8 8),Z1148,Z1148⟩,⟨(R u108 Z2144 108),Z6094,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7649 u34 34) u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u10 Z472 10),Z4286,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u91 Z1389 91),(R Z5095 u86 86),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2335,Z6725,Z2335,Z2335⟩,Z3234⟩,⟨⟨Z717,Z4550,Z717,Z717⟩,⟨Z1545,Z5366,Z1545,Z1545⟩,⟨(R u121 Z2516 121),Z6929,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3390⟩,⟨⟨(R Z935 u86 86),Z4730,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1818,Z5710,Z1818,Z1818⟩,⟨(R Z2800 u120 120),(R (R Z7151 u71 71) u104 104),(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3696⟩⟩,⟨⟨⟨Z174,Z4094,Z174,Z174⟩,⟨(R (R Z1200 u71 71) u85 85),(R (R (R Z4864 u8 8) u56 56) u120 120),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨Z2211,Z6270,Z2211,Z2211⟩,⟨(R u57 Z3117 57),(R (R Z7691 u34 34) u98 98),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4348 u86 86),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1424 91),Z5135,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2376,Z6773,Z2376,Z2376⟩,Z3268⟩,⟨⟨Z750,Z4598,Z750,Z750⟩,⟨(R u91 Z1586 91),(R (R Z5413 u56 56) u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2593 u98 98) u116 116),Z6990,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3488⟩,⟨⟨(R u52 Z1002 52),(R Z4761 u8 8),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u101 Z1893 101),(R (R Z5785 u56 56) u120 120),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2850,Z7351,Z2850,Z2850⟩,Z3755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 Z1051 21),(R Z4787 u8 8),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u37 Z1969 37),Z5966,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2940 121),(R (R Z7502 u34 34) u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4162,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R (R Z4900 u8 8) u56 56) u120 120),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2268 108),(R (R (R Z6538 u34 34) u98 98) u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3178,(R (R Z7758 u34 34) u98 98),Z3178,Z3178⟩⟩,⟨⟨Z648,(R (R Z4454 u56 56) u120 120),Z648,Z648⟩,⟨Z1501,Z5184,Z1501,Z1501⟩,⟨Z2420,(R (R Z6847 u34 34) u98 98),Z2420,Z2420⟩,(R Z3311 u120 120)⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R (R Z4660 u56 56) u120 120),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1643,(R Z5481 u86 86),Z1643,Z1643⟩,⟨(R u52 Z2661 52),(R Z7056 u71 71),(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3564⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3890,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u21 Z1104 21),(R (R Z4806 u8 8) u86 86),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u57 Z2076 57),(R (R Z6062 u34 34) u98 98),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2975 121),(R Z7540 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R (R Z401 u71 71) u80 80) u104 104),Z4210,(R (R (R Z401 u71 71) u80 80) u104 104),(R (R (R Z401 u71 71) u80 80) u104 104)⟩,⟨(R Z1358 u74 74),Z5078,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u101 Z2304 101),Z6580,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3202,(R Z7809 u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u16 (R u10 Z682 10) 16),Z4520,(R u16 (R u10 Z682 10) 16),(R u16 (R u10 Z682 10) 16)⟩,⟨Z1517,Z5228,Z1517,Z1517⟩,⟨(R u16 Z2445 16),(R Z6890 u71 71),(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3359⟩,⟨⟨Z909,Z4700,Z909,Z909⟩,⟨Z1787,(R (R Z5594 u56 56) u120 120),Z1787,Z1787⟩,⟨(R u101 Z2734 101),(R (R (R Z7118 u34 34) u71 71) u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4058,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 Z1152 21),(R Z4838 u8 8),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2181,(R Z6121 u71 71),Z2181,Z2181⟩,⟨Z3052,Z7654,Z3052,Z3052⟩⟩,⟨⟨(R u10 Z481 10),(R (R Z4300 u56 56) u120 120),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u91 Z1393 91),Z5108,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2345,(R Z6737 u71 71),Z2345,Z2345⟩,Z3245⟩,⟨⟨(R Z721 u80 80),Z4568,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1550 u86 86),Z5376,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u121 Z2532 121),Z6950,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3441⟩,⟨⟨(R u27 Z947 27),(R Z4741 u8 8),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u52 Z1837 52),(R (R Z5747 u56 56) u120 120),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R Z2804 u86 86),Z7314,(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3719⟩⟩,⟨⟨⟨Z179,(R (R Z4106 u56 56) u120 120),Z179,Z179⟩,⟨Z1212,(R Z4873 u8 8),Z1212,Z1212⟩,⟨(R u108 Z2252 108),(R (R Z6362 u34 34) u98 98),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z3137 121),(R (R Z7696 u34 34) u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z560,(R Z4360 u86 86),Z560,Z560⟩,⟨(R u91 Z1428 91),Z5150,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2380,Z6778,Z2380,Z2380⟩,Z3276⟩,⟨⟨(R Z773 u80 80),Z4612,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1596 91),(R Z5431 u86 86),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2600 52),(R (R Z6996 u34 34) u98 98),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3496⟩,⟨⟨(R u52 Z1009 52),(R Z4766 u8 8),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u101 Z1897 101),Z5841,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2855 u120 120),(R (R Z7357 u34 34) u98 98),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3817,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1026,(R Z4772 u8 8),Z1026,Z1026⟩,⟨(R u101 Z1903 101),Z5854,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2917 57),Z7364,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z186,Z4126,Z186,Z186⟩,⟨Z1233,(R Z4882 u8 8),Z1233,Z1233⟩,⟨(R u108 Z2257 108),Z6390,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z3150 121),(R (R Z7738 u34 34) u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4424,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u21 Z1455 21),(R (R Z5161 u56 56) u120 120),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2392,(R Z6798 u104 104),Z2392,Z2392⟩,(R Z3288 u56 56)⟩,⟨⟨(R u16 Z780 16),Z4622,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u16 Z1618 16),(R Z5443 u86 86),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R Z2641 u116 116),Z7004,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3862,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z4793 u8 8),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1974 37),(R (R Z5992 u34 34) u98 98),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2945 121),(R Z7514 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4176 u56 56) u120 120),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z5038 u56 56) u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2274 108),(R (R Z6550 u34 34) u98 98),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3188,(R (R Z7767 u34 34) u98 98),Z3188,Z3188⟩⟩,⟨⟨Z670,Z4466,Z670,Z670⟩,⟨Z1506,(R Z5193 u86 86),Z1506,Z1506⟩,⟨Z2430,(R Z6860 u104 104),Z2430,Z2430⟩,Z3317⟩,⟨⟨(R u65 Z866 65),Z4672,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1654,(R (R (R Z5495 u56 56) u86 86) u120 120),Z1654,Z1654⟩,⟨(R (R u52 Z2673 52) u56 56),(R Z7063 u71 71),(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3982 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1109,(R (R Z4812 u8 8) u86 86),Z1109,Z1109⟩,⟨(R u121 Z2106 121),Z6077,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2980 121),Z7552,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z406,(R (R Z4238 u56 56) u120 120),Z406,Z406⟩,⟨(R u91 Z1381 91),Z5085,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2316 101),Z6654,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3207⟩,⟨⟨(R u16 Z687 16),Z4530,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1529,(R (R Z5307 u56 56) u120 120),Z1529,Z1529⟩,⟨(R u108 Z2462 108),Z6918,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3378⟩,⟨⟨Z925,(R (R Z4712 u56 56) u120 120),Z925,Z925⟩,⟨Z1801,(R (R Z5634 u56 56) u120 120),Z1801,Z1801⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R (R Z7132 u34 34) u71 71) u98 98),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3668⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4072,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1181,(R Z4846 u8 8),Z1181,Z1181⟩,⟨(R u108 Z2197 108),(R Z6146 u71 71),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u108 Z3097 108),(R Z7665 u104 104),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u27 Z522 27),Z4312,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1400 27),Z5114,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2355 u38 38),(R Z6745 u71 71),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3258⟩,⟨⟨(R u16 Z726 16),Z4582,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u27 Z1560 27),(R (R Z5399 u56 56) u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u52 Z2554 52),(R Z6974 u104 104),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3449⟩,⟨⟨(R u91 Z977 91),(R Z4754 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1882 37),Z5774,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2827 u56 56),Z7338,(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3824,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1036,(R Z4778 u8 8),Z1036,Z1036⟩,⟨(R u101 Z1941 101),(R (R Z5865 u56 56) u120 120),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2931 121),(R Z7375 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z190,Z4142,Z190,Z190⟩,⟨(R (R Z1249 u86 86) u120 120),(R Z4887 u8 8),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨(R u108 Z2261 108),Z6498,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z3166,(R (R (R Z7743 u34 34) u98 98) u104 104),Z3166,Z3166⟩⟩,⟨⟨Z621,Z4434,Z621,Z621⟩,⟨Z1483,Z5171,Z1483,Z1483⟩,⟨Z2406,Z6830,Z2406,Z2406⟩,Z3296⟩,⟨⟨(R u16 Z787 16),Z4644,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u16 Z1623 16),(R Z5453 u86 86),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2646,(R Z7014 u104 104),Z2646,Z2646⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1097 21),(R (R Z4799 u8 8) u86 86),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R (R Z2009 u71 71) u104 104),Z6018,(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨(R u57 Z2952 57),(R (R Z7526 u34 34) u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z298 u86 86),Z4184,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1329,Z5066,Z1329,Z1329⟩,⟨(R u37 Z2281 37),(R (R Z6562 u34 34) u98 98),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3195,Z7782,Z3195,Z3195⟩⟩,⟨⟨(R u16 Z674 16),Z4488,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1510,(R Z5210 u86 86),Z1510,Z1510⟩,⟨Z2434,Z6877,Z2434,Z2434⟩,Z3326⟩,⟨⟨Z896,Z4684,Z896,Z896⟩,⟨(R Z1658 u80 80),(R (R (R Z5505 u56 56) u86 86) u120 120),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u37 Z2708 37),(R (R Z7087 u71 71) u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3604⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4006 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1113,(R Z4823 u8 8),Z1113,Z1113⟩,⟨(R u10 Z2124 10),Z6081,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7644 u34 34) u98 98) u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4262,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1385 91),(R Z5091 u86 86),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2325,(R (R Z6721 u34 34) u98 98),Z2325,Z2325⟩,Z3211⟩,⟨⟨Z705,Z4544,Z705,Z705⟩,⟨Z1538,(R (R (R Z5323 u56 56) u86 86) u120 120),Z1538,Z1538⟩,⟨(R (R Z2485 u80 80) u104 104),Z6923,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3385⟩,⟨⟨(R Z932 u86 86),(R (R Z4720 u56 56) u120 120),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1814,(R (R Z5698 u56 56) u120 120),Z1814,Z1814⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7139 u71 71),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3691⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4082,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R Z1197 u71 71) u85 85),(R (R (R Z4855 u8 8) u56 56) u120 120),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u108 Z2203 108),Z6238,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z3110 57),Z7680,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4328 u86 86),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1421 91),Z5127,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2368,(R (R Z6769 u34 34) u98 98),Z2368,Z2368⟩,Z3264⟩,⟨⟨(R u16 Z732 16),Z4592,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u91 Z1580 91),(R (R Z5408 u56 56) u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2590 u98 98) u116 116),(R (R Z6982 u34 34) u98 98),(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,Z3472⟩,⟨⟨Z985,(R Z4758 u8 8),Z985,Z985⟩,⟨(R u101 Z1890 101),Z5780,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2843,Z7344,Z2843,Z2843⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1041 u116 116),(R Z4783 u8 8),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u37 Z1960 37),Z5954,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2936 121),Z7389,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4152,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R Z1253 u86 86) u120 120),(R (R (R Z4894 u8 8) u56 56) u120 120),(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨(R u108 Z2265 108),(R (R Z6535 u34 34) u98 98),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3174,(R (R Z7754 u34 34) u98 98),Z3174,Z3174⟩⟩,⟨⟨(R Z643 u5 5),Z4446,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1498 u85 85),(R (R Z5179 u56 56) u120 120),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2416,(R (R Z6843 u34 34) u98 98),Z2416,Z2416⟩,Z3303⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4656,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1634,(R Z5466 u86 86),Z1634,Z1634⟩,⟨(R u52 Z2655 52),Z7026,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1101 21),(R (R Z4803 u8 8) u86 86),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6040,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2972,(R Z7531 u104 104),Z2972,Z2972⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4204,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1355,Z5074,Z1355,Z1355⟩,⟨(R u37 Z2294 37),(R Z6570 u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3199,(R Z7805 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u10 Z678 10),Z4512,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1514,(R Z5216 u86 86),Z1514,Z1514⟩,⟨(R u16 Z2439 16),(R Z6885 u71 71),(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3352⟩,⟨⟨Z905,Z4692,Z905,Z905⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z5568 u56 56) u120 120),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z7113 u71 71),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4034 u8 8) u56 56) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1149 21),(R Z4828 u8 8),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u108 Z2155 108),Z6098,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7650 u34 34) u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u10 Z475 10),Z4288,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1390 91),(R Z5096 u86 86),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2339,Z6730,Z2339,Z2339⟩,Z3239⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4552,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R Z1547 u86 86),(R (R Z5369 u56 56) u120 120),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u121 Z2519 121),Z6930,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3412⟩,⟨⟨Z936,Z4732,Z936,Z936⟩,⟨(R u52 Z1824 52),(R (R Z5713 u56 56) u120 120),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R (R Z2801 u86 86) u120 120),(R (R Z7310 u34 34) u98 98),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,Z3707⟩⟩,⟨⟨⟨Z175,Z4096,Z175,Z175⟩,⟨Z1201,(R Z4865 u8 8),Z1201,Z1201⟩,⟨Z2214,Z6276,Z2214,Z2214⟩,⟨(R u57 Z3118 57),(R (R Z7692 u34 34) u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u91 Z555 91),(R (R (R Z4354 u56 56) u86 86) u120 120),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1425 91),Z5136,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2377,Z6774,Z2377,Z2377⟩,Z3270⟩,⟨⟨Z763,Z4600,Z763,Z763⟩,⟨(R u91 Z1590 91),(R (R Z5414 u56 56) u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2594,(R (R Z6992 u34 34) u98 98),Z2594,Z2594⟩,Z3489⟩,⟨⟨Z1003,(R Z4762 u8 8),Z1003,Z1003⟩,⟨(R u101 Z1894 101),(R (R Z5807 u56 56) u120 120),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2852,(R (R Z7353 u34 34) u98 98),Z2852,Z2852⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3858,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 Z1053 21),(R Z4789 u8 8),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u37 Z1970 37),Z5986,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2941 121),Z7503,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4164,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4901 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2269 108),(R (R (R Z6539 u34 34) u98 98) u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3180,(R (R Z7760 u34 34) u98 98),Z3180,Z3180⟩⟩,⟨⟨Z665,(R (R Z4456 u56 56) u120 120),Z665,Z665⟩,⟨Z1502,(R (R Z5187 u56 56) u120 120),Z1502,Z1502⟩,⟨Z2424,(R Z6848 u104 104),Z2424,Z2424⟩,(R Z3312 u120 120)⟩,⟨⟨Z830,Z4664,Z830,Z830⟩,⟨Z1645,(R Z5487 u86 86),Z1645,Z1645⟩,⟨(R u52 Z2662 52),(R Z7057 u71 71),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3891,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1105 21),(R (R Z4807 u8 8) u86 86),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u121 Z2093 121),(R (R Z6064 u34 34) u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2976 121),(R Z7541 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z4212,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R u27 Z1377 27),Z5081,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2307 101),Z6582,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3203,(R Z7811 u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u16 (R u10 Z683 10) 16),Z4522,(R u16 (R u10 Z683 10) 16),(R u16 (R u10 Z683 10) 16)⟩,⟨Z1518,Z5248,Z1518,Z1518⟩,⟨Z2449,(R (R (R Z6891 u34 34) u71 71) u98 98),Z2449,Z2449⟩,Z3372⟩,⟨⟨Z911,Z4702,Z911,Z911⟩,⟨Z1788,Z5596,Z1788,Z1788⟩,⟨(R u101 Z2738 101),(R Z7119 u71 71),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4060,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1158,(R Z4839 u8 8),Z1158,Z1158⟩,⟨Z2188,(R Z6123 u71 71),Z2188,Z2188⟩,⟨(R u52 Z3070 52),Z7655,(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨(R u10 Z482 10),Z4304,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u27 Z1395 27),Z5110,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2348,(R (R (R Z6738 u34 34) u71 71) u98 98),Z2348,Z2348⟩,Z3246⟩,⟨⟨(R Z722 u74 74),Z4572,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R Z1551 u86 86),Z5377,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2537,(R Z6951 u104 104),Z2537,Z2537⟩,Z3443⟩,⟨⟨(R u27 Z954 27),(R (R (R Z4747 u8 8) u56 56) u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u108 Z1853 108),(R (R Z5748 u56 56) u120 120),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2805 u86 86) u120 120),Z7317,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,Z3724⟩⟩,⟨⟨⟨Z181,(R (R Z4108 u56 56) u120 120),Z181,Z181⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4874 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2253 108),(R (R Z6364 u34 34) u98 98),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z3138 121),Z7699,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z565,(R Z4364 u86 86),Z565,Z565⟩,⟨(R u91 Z1429 91),Z5151,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2381,Z6794,Z2381,Z2381⟩,Z3277⟩,⟨⟨(R (R Z774 u71 71) u80 80),Z4614,(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R u91 Z1597 91),(R Z5432 u86 86),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2601 52),(R (R Z6998 u34 34) u98 98),(R u52 Z2601 52),(R u52 Z2601 52)⟩,Z3512⟩,⟨⟨Z1010,(R Z4767 u8 8),Z1010,Z1010⟩,⟨(R u101 Z1898 101),(R (R Z5847 u56 56) u120 120),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2856 u120 120),(R (R Z7359 u34 34) u98 98),(R Z2856 u120 120),(R Z2856 u120 120)⟩,Z3810⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28201 ok28201)
