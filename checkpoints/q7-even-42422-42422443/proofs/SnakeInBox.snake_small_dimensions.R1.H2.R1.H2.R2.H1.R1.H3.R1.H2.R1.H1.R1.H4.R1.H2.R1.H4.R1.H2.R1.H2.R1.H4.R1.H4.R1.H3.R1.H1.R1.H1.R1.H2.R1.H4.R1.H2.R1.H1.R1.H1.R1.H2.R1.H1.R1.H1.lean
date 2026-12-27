import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s32752 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391829) (lf 57349) (lf 57349)) (node (lf 2751766537) (lf 1134992877669023772) (lf 2751766537) (lf 2751766537)) (node (lf 184724396580936) (lf 9150593972437638709312) (lf 184724396580936) (lf 184724396580936)) (node (lf 9372022478413690945710) (lf 693631313797922828) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 110510650499207) (lf 105562781081664) (lf 110510650499207) (lf 110510650499207)) (node (lf 1564851) (lf 1035951069262037088) (lf 1564851) (lf 1564851)) (node (lf 1117015867118911640) (lf 1112492471449255948) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8389615675) (lf 999877188910628878) (lf 8389615675) (lf 8389615675))) (node (node (lf 10671562903) (lf 1026927928699289640) (lf 10671562903) (lf 10671562903)) (node (lf 864795044787683484) (lf 8265105201110486532124) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 9371954918371161194702) (lf 882803944261713956) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023841377) (lf 8191093043734633545754) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 105014032031887) (lf 131954817695811) (lf 105014032031887) (lf 105014032031887)) (node (lf 56630687883271) (lf 123156980039726) (lf 56630687883271) (lf 56630687883271)) (node (lf 6913040425) (lf 103363220307976) (lf 6913040425) (lf 6913040425)) (node (lf 3408153) (lf 999920069864292422) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 163834346553378) (lf 1144006673993547816) (lf 163834346553378) (lf 163834346553378)) (node (lf 12544308438262509879364) (lf 9150611991234194735176) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023635) (lf 8781532961585907662860) (lf 2023635) (lf 2023635))) (node (node (lf 7379454317793767399556) (lf 878307490654584856) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8120705081) (lf 1080956279746527256) (lf 8120705081) (lf 8120705081)) (node (lf 14698569883) (lf 1152998479011700748) (lf 14698569883) (lf 14698569883)) (node (lf 70926889492573) (lf 122056126218266) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1269787) (lf 15436636262) (lf 1269787) (lf 1269787)) (node (lf 12953575599) (lf 9298275991627431346204) (lf 12953575599) (lf 12953575599)) (node (lf 8657838161) (lf 107764152582212) (lf 8657838161) (lf 8657838161)) (node (lf 141304358969569) (lf 1062934181703106586) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 6510092313) (lf 131955758227542) (lf 6510092313) (lf 6510092313)) (node (lf 13490495625) (lf 136352327729216) (lf 13490495625) (lf 13490495625)) (node (lf 893035) (lf 8117306057544056471560) (lf 893035) (lf 893035)) (node (lf 3326245) (lf 1153043558988234832) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630814725) (lf 3391859) (lf 4630814725) (lf 4630814725)) (node (lf 167130062766120) (lf 864790094165835828) (lf 167130062766120) (lf 167130062766120)) (node (lf 12618104422856248672278) (lf 9372063005305799114848) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7852564565) (lf 8781650055176219508748) (lf 7852564565) (lf 7852564565))) (node (node (lf 1216014782356905990) (lf 878304192388087836) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 4228341787) (lf 7379454319987958022172) (lf 4228341787) (lf 4228341787)) (node (lf 139103322218715) (lf 16577232932) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224719085) (lf 120958896275516) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8043618172539877081226) (lf 954870335466537012) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8657575993) (lf 105564391079976) (lf 8657575993) (lf 8657575993)) (node (lf 7315693637) (lf 135804584968262) (lf 7315693637) (lf 7315693637)) (node (lf 9482770506747171700928) (lf 999889283538534436) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 10773348927599102173188) (lf 1135032463510175844) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1794243) (lf 139652204838996) (lf 1794243) (lf 1794243)) (node (lf 200119438647396) (lf 999873890375745544) (lf 200119438647396) (lf 200119438647396)) (lf 3408183))) (node (node (node (lf 4765048839) (lf 3441021) (lf 4765048839) (lf 4765048839)) (node (lf 11363716799950966136882) (lf 1008916277358231624) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16711868569) (lf 16577003528) (lf 16711868569) (lf 16711868569)) (node (lf 974935) (lf 693632412638461966) (lf 974935) (lf 974935))) (node (node (lf 79724123619464) (lf 878294296917508126) (lf 79724123619464) (lf 79724123619464)) (node (lf 68723570860061) (lf 136349911810076) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825498701911) (lf 14764925020) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023726687) (lf 15972810822) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 103364630364300) (lf 1008911878976176192) (lf 103364630364300) (lf 103364630364300)) (node (lf 1859779) (lf 8265096200508301541416) (lf 1859779) (lf 1859779)) (node (lf 9003074083391570215076) (lf 1153042462899437660) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3227913) (lf 1071964470836248644) (lf 3227913) (lf 3227913))) (node (node (lf 3154452519) (lf 702645114417414168) (lf 3154452519) (lf 3154452519)) (node (lf 7449747535) (lf 16913399932) (lf 7449747535) (lf 7449747535)) (node (lf 13503516619794991923246) (lf 8707502790911056789516) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3260741)))) (node (node (node (node (lf 286727) (lf 3359063) (lf 286727) (lf 286727)) (node (lf 335881) (lf 1008893187614048286) (lf 335881) (lf 335881)) (node (lf 5704933395) (lf 1117024661869101120) (lf 5704933395) (lf 5704933395)) (node (lf 17181843694) (lf 7231862344203410636812) (lf 17181843694) (lf 17181843694))) (node (node (lf 110510650499205) (lf 123154967126112) (lf 110510650499205) (lf 110510650499205)) (node (lf 1564823) (lf 1144037460319125600) (lf 1564823) (lf 1564823)) (node (lf 8255152219) (lf 76973800472588) (lf 8255152219) (lf 8255152219)) (node (lf 17114833147) (lf 990869989521752078) (lf 17114833147) (lf 17114833147))) (node (node (lf 14429642899) (lf 1135014319756378152) (lf 14429642899) (lf 14429642899)) (node (lf 1135011022429913244) (lf 1080987066340999196) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 9371954918370892693662) (lf 90167940087844) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023611969) (lf 846761397039104026) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 122608365592719) (lf 1144024269602144328) (lf 122608365592719) (lf 122608365592719)) (node (lf 98531217821732469624815622) (lf 109963242962996) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121000009) (lf 120955406614536) (lf 8121000009) (lf 8121000009)) (node (lf 3195163) (lf 1062971565098647622) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335435) (lf 3195245) (lf 1335435) (lf 1335435)) (node (lf 516143) (lf 12886081600) (lf 516143) (lf 516143)) (node (lf 1531287651155091524) (lf 1144046260170244168) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 2056371) (lf 999876089399001100) (lf 2056371) (lf 2056371))) (node (node (lf 1155085) (lf 1008913529116033048) (lf 1155085) (lf 1155085)) (node (lf 12416622761) (lf 1080987066072563736) (lf 12416622761) (lf 12416622761)) (node (lf 68725718605909) (lf 806229005224329230) (lf 68725718605909) (lf 68725718605909)) (node (lf 68726792364093) (lf 103365099356196) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10404369013426501156891) (lf 16644595832) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12819325087) (lf 95668115193886) (lf 12819325087) (lf 12819325087)) (node (lf 17248821469) (lf 107760126132292) (lf 17248821469) (lf 17248821469)) (node (lf 141304358772929) (lf 1062934181703188506) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1297089473536032792) (lf 1026943873429831776) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 876623) (lf 123158724870216) (lf 876623) (lf 876623)) (node (lf 1007723) (lf 9445471630853560107016) (lf 1007723) (lf 1007723)) (node (lf 3309867) (lf 8707863122861712195676) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (node (lf 20401618984) (lf 1135006071808557108) (lf 20401618984) (lf 20401618984)) (node (lf 14430134423) (lf 1117024664285020260) (lf 14430134423) (lf 14430134423)) (node (lf 16712114389) (lf 90169483231246) (lf 16712114389) (lf 16712114389))) (node (node (lf 87420906365063) (lf 954870333855924252) (lf 87420906365063) (lf 87420906365063)) (node (lf 138001394393243) (lf 8486258964412544385052) (lf 138001394393243) (lf 138001394393243)) (node (lf 123709890928797) (lf 13153894451) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224522429) (lf 140750105870396) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6241361947) (lf 131954483036212) (lf 6241361947) (lf 6241361947)) (node (lf 106115624304824) (lf 125355600674856) (lf 106115624304824) (lf 106115624304824)) (node (lf 59930162274341) (lf 140749501890630) (lf 59930162274341) (lf 59930162274341)) (node (lf 9482761497348356702400) (lf 990882084149657636) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 99517145063557) (lf 1135033563021803622) (lf 99517145063557) (lf 99517145063557)) (node (lf 1925259) (lf 139652339056726) (lf 1925259) (lf 1925259)) (node (lf 139104396091621) (lf 990866690986868744) (lf 139104396091621) (lf 139104396091621)) (lf 3359035))) (node (node (node (lf 10134610055) (lf 3408255) (lf 10134610055) (lf 10134610055)) (node (lf 846777897163571364) (lf 1117002668415320136) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16711852233) (lf 98415418064904) (lf 16711852233) (lf 16711852233)) (node (lf 2023639) (lf 738668408912248846) (lf 2023639) (lf 2023639))) (node (node (lf 9731932296) (lf 963877533244899358) (lf 9731932296) (lf 9731932296)) (node (lf 11658900736126696767516) (lf 1080966175619760156) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 69825364451359) (lf 15838666860) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304358985951) (lf 15838576720) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 990895282651873420) (lf 131954483134528) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11953868501719538221060) (lf 1080987067146305576) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6913024071) (lf 76974940848136) (lf 6913024071) (lf 6913024071)) (node (lf 3195149) (lf 1062957271447371844) (lf 3195149) (lf 3195149))) (node (node (lf 11745435815) (lf 711654512695427100) (lf 11745435815) (lf 11745435815)) (node (lf 5302181903) (lf 139654889193596) (lf 5302181903) (lf 5302181903)) (node (lf 140203907735783) (lf 90169349013516) (lf 140203907735783) (lf 140203907735783)) (lf 3227975)))) (node (node (node (node (lf 548899) (lf 3539287) (lf 548899) (lf 548899)) (node (lf 101166412513444) (lf 11275468840) (lf 101166412513444) (lf 101166412513444)) (node (lf 14295916691) (lf 9298113886230101524552) (lf 14295916691) (lf 14295916691)) (node (lf 111830139851395718072385586) (lf 7231970430594467725324) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 110511187435657) (lf 16107307147) (lf 110511187435657) (lf 110511187435657)) (node (lf 2023575) (lf 136355549151352) (lf 2023575) (lf 2023575)) (node (lf 104576584825608357357961242) (lf 1112510063635562508) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17114816747) (lf 1152999578523009038) (lf 17114816747) (lf 17114816747))) (node (node (lf 7895918115861830975622) (lf 13087752250) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362592287) (lf 1080989265364287516) (lf 4362592287) (lf 4362592287)) (node (lf 70925010329693) (lf 1062947929356861476) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926620958785) (lf 882790194729222170) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 999903581552459918) (lf 1035944475614822484) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 40136939708425) (lf 116560715481146) (lf 40136939708425) (lf 40136939708425)) (node (lf 1621361843396968520) (lf 140746616209416) (lf 1621361843396968520) (lf 1621361843396968520)) (node (lf 3178785) (lf 1153051255569743942) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597603) (lf 3342701) (lf 1597603) (lf 1597603)) (node (lf 7449468943) (lf 15033565280) (lf 7449468943) (lf 7449468943)) (node (lf 14832804037) (lf 9298185950421209350228) (lf 14832804037) (lf 14832804037)) (node (lf 9224480056518695862450) (lf 990868890010124300) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 147336437276676) (lf 1116999920173121560) (lf 147336437276676) (lf 147336437276676)) (node (lf 12953526425) (lf 86871887822876) (lf 12953526425) (lf 12953526425)) (node (lf 53332555767837) (lf 98415820718094) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672121417788) (lf 120957285662756) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 102815008792731) (lf 900827139535339566) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325151) (lf 123155906297886) (lf 17114325151) (lf 17114325151)) (node (lf 15504023779) (lf 1112511166905303108) (lf 15504023779) (lf 15504023779)) (node (lf 141304224686305) (lf 846766894597242916) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 11208532131) (lf 1117015862219309152) (lf 11208532131) (lf 11208532131)) (node (lf 1679555) (lf 136352864600136) (lf 1679555) (lf 1679555)) (node (lf 16040943843) (lf 882780298453483528) (lf 16040943843) (lf 16040943843)) (lf 3244337))) (node (node (node (lf 1006706695) (lf 3449251) (lf 1006706695) (lf 1006706695)) (node (lf 417827) (lf 1116994971833925690) (lf 417827) (lf 417827)) (node (lf 14430150857) (lf 1144050660901109880) (lf 14430150857) (lf 14430150857)) (node (lf 16980549813) (lf 9530114062) (lf 16980549813) (lf 16980549813))) (node (node (lf 113811198828687) (lf 1026927927893983260) (lf 113811198828687) (lf 113811198828687)) (node (lf 1126003273486450842) (lf 95667980976156) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139103053717661) (lf 1466438) (lf 139103053717661) (lf 139103053717661)) (node (lf 139104127525053) (lf 122058944790596) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 4093878285) (lf 900827140340645946) (lf 4093878285) (lf 4093878285)) (node (lf 140750441922744) (lf 139649252048936) (lf 140750441922744) (lf 140750441922744)) (node (lf 134706081079493) (lf 122057803939920) (lf 134706081079493) (lf 134706081079493)) (node (lf 3252619) (lf 1153011673150914596) (lf 3252619) (lf 3252619))) (node (node (lf 810740302977712260) (lf 138554572824700) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 13758931085) (lf 136354475212896) (lf 13758931085) (lf 13758931085)) (node (lf 9298240007368016167116) (lf 8191345235418162102280) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3195197))) (node (node (node (lf 40134926082057) (lf 3309953) (lf 40134926082057) (lf 40134926082057)) (node (lf 1098981675319574692) (lf 131955623592020) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15101141145) (lf 639588116323221516) (lf 15101141145) (lf 15101141145)) (node (lf 13872528070710259515448) (lf 7231970431693979353102) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14161207443) (lf 1144021518340046878) (lf 14161207443) (lf 14161207443)) (node (lf 139101174472891) (lf 8265042150715703230492) (lf 139101174472891) (lf 139101174472891)) (node (lf 105785658228184424664121374) (lf 882803943590625306) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 140203773386943) (lf 129757136912476) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2080595983) (lf 1135014321366990912) (lf 2080595983) (lf 2080595983)) (node (lf 125908377215173) (lf 9150611973642008690728) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143526567) (lf 9445363544462503018504) (lf 131407143526567) (lf 131407143526567)) (node (lf 3326221) (lf 8707854102468317904964) (lf 3326221) (lf 3326221))) (node (node (lf 15503515811) (lf 864776900026302492) (lf 15503515811) (lf 15503515811)) (node (lf 16040845519) (lf 1144046258425413678) (lf 16040845519) (lf 16040845519)) (node (lf 132507191861423) (lf 9395896332) (lf 132507191861423) (lf 132507191861423)) (lf 3195211)))) (node (node (node (node (lf 1204357) (lf 3277149) (lf 1204357) (lf 1204357)) (node (lf 7181131823) (lf 963862688898400296) (lf 7181131823) (lf 7181131823)) (node (lf 8043744303020015894674) (lf 9298167929425630068808) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007251) (lf 882782497476739084) (lf 2007251) (lf 2007251))) (node (node (lf 7379382255801213173892) (lf 138548129915004) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3825639449) (lf 1144050654458658936) (lf 3825639449) (lf 3825639449)) (node (lf 14832853147) (lf 1071933685114978316) (lf 14832853147) (lf 14832853147)) (node (lf 16846119099) (lf 107762474844186) (lf 16846119099) (lf 16846119099))) (node (node (lf 1261038683667218440) (lf 14228676692) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 8523341883) (lf 9150620974244193681436) (lf 8523341883) (lf 8523341883)) (node (lf 8657838175) (lf 103366106071100) (lf 8657838175) (lf 8657838175)) (node (lf 141304359002361) (lf 8781532969282489057306) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 6510092319) (lf 1144030866671910996) (lf 6510092319) (lf 6510092319)) (node (lf 5436416069) (lf 139650460008506) (lf 5436416069) (lf 5436416069)) (node (lf 1925227) (lf 693629114774667272) (lf 1925227) (lf 1925227)) (node (lf 3326241) (lf 1071977664975962192) (lf 3326241) (lf 3326241)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (node (lf 130854635823270) (lf 16912613500) (lf 130854635823270) (lf 130854635823270)) (node (lf 1098999269653364932) (lf 1117024664016584800) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121131061) (lf 1152998479011381260) (lf 8121131061) (lf 8121131061))) (node (node (lf 918820095555379338) (lf 878294296783290396) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16711622809) (lf 8412426952121298173980) (lf 16711622809) (lf 16711622809)) (node (lf 12839366271999406669852) (lf 12013748250) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224768189) (lf 140748495257636) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 6862900449933387776138) (lf 1135014320159031342) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 532541) (lf 139648580960286) (lf 532541) (lf 532541)) (node (lf 8634112179769926238370) (lf 16576544838) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141303956250817) (lf 8191237164420267802660) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 55528894308389) (lf 1144037463741677664) (lf 55528894308389) (lf 55528894308389)) (node (lf 1695939) (lf 123159530176596) (lf 1695939) (lf 1695939)) (node (lf 1639378441399517284) (lf 8707745983091911983112) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3391797))) (node (node (node (lf 1543626759) (lf 3219847) (lf 1543626759) (lf 1543626759)) (node (lf 1466531) (lf 131954281414720) (lf 1466531) (lf 1466531)) (node (lf 16711950551) (lf 806222407751811080) (lf 16711950551) (lf 16711950551)) (node (lf 9298276040562678857908) (lf 130851414065166) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 7600842271574581174410) (lf 1116978478823964700) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 35738222026781) (lf 109961632350236) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298167940976811278492) (lf 974928) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 9445872513899808129212) (lf 655430) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 103914386186381) (lf 1035935129162006586) (lf 103914386186381) (lf 103914386186381)) (node (lf 581699) (lf 8412616109902717845544) (lf 581699) (lf 581699)) (node (lf 1099008066820260036) (lf 135805658841168) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3547567) (lf 1071960072789737532) (lf 3547567) (lf 3547567))) (node (node (lf 1026919682161262724) (lf 1144050654123114616) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1062970472097415308) (lf 136354743648356) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1135037413930598604) (lf 7231763265011608305676) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3547567))) (node (node (node (lf 9740205152083657170950) (lf 107213659177000) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1564857) (lf 1008923973939626070) (lf 1564857) (lf 1564857)) (node (lf 1008923978503880856) (lf 9395658764) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2056315) (lf 8117450176030667472910) (lf 2056315) (lf 2056315))) (node (node (lf 2080579607) (lf 900827139132686376) (lf 2080579607) (lf 2080579607)) (node (lf 106115557138589) (lf 9150485866255372320796) (lf 106115557138589) (lf 106115557138589)) (node (lf 123710025097375) (lf 84670381948954) (lf 123710025097375) (lf 123710025097375)) (node (lf 9445881518900173848766) (lf 130856782774366) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 6375596047) (lf 963880284506996808) (lf 6375596047) (lf 6375596047)) (node (lf 8412634141899923931268) (lf 1144046258022760488) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135255904018598) (lf 639585919246123016) (lf 135255904018598) (lf 135255904018598)) (node (lf 3260687) (lf 122052099571782) (lf 3260687) (lf 3260687))) (node (node (lf 8486285992611741450374) (lf 1026906486611935260) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1513262256791076936) (lf 8265042170506912530496) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 9372026984762366017710) (lf 130851279847436) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3244369))))) (node (node (node (node (node (lf 155653) (lf 3424597) (lf 155653) (lf 155653)) (node (lf 335909) (lf 1144000076923781148) (lf 335909) (lf 335909)) (node (lf 1728595) (lf 9298167925027583557696) (lf 1728595) (lf 1728595)) (node (lf 141303419363565) (lf 8117261023746805940236) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 92919001325703) (lf 109960827592776) (lf 92919001325703) (lf 92919001325703)) (node (lf 1466535) (lf 131956428898400) (lf 1466535) (lf 1466535)) (node (lf 1794139) (lf 882782497342382092) (lf 1794139) (lf 1794139)) (node (lf 8523833435) (lf 1062927584633339918) (lf 8523833435) (lf 8523833435))) (node (node (lf 10268893319) (lf 1035935127954047016) (lf 10268893319) (lf 10268893319)) (node (lf 1135012671898730676) (lf 1080981568782778396) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 8265145767599913156766) (lf 90164651515940) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023841345) (lf 8707601877799440515098) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 122606218076303) (lf 131954818703432) (lf 122606218076303) (lf 122606218076303)) (node (lf 98531217821735768226848834) (lf 16107552814) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8121016393) (lf 107761266884616) (lf 8121016393) (lf 8121016393)) (node (lf 3490073) (lf 1062970465587003462) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 1342130966965370914) (lf 11678122030) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1531274456545771588) (lf 1080990367828721736) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 2023603) (lf 9445615748240659480588) (lf 2023603) (lf 2023603))) (node (node (lf 1155211) (lf 900827138058944536) (lf 1155211) (lf 1155211)) (node (lf 8120639529) (lf 105563317338136) (lf 8120639529) (lf 8120639529)) (node (lf 16846119067) (lf 9529876494) (lf 16846119067) (lf 16846119067)) (node (lf 70926889492541) (lf 129752707727386) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 32437673631771) (lf 1966219) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953575583) (lf 9372062967922403770396) (lf 12953575583) (lf 12953575583)) (node (lf 15101321437) (lf 135802839941188) (lf 15101321437) (lf 15101321437)) (node (lf 141304358969537) (lf 1153006175592693786) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1297071879068287000) (lf 1117010368419266646) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 13490487432) (lf 138551351017536) (lf 13490487432) (lf 13490487432)) (node (lf 8255299691) (lf 8191093033839028895752) (lf 8255299691) (lf 8255299691)) (node (lf 3162411) (lf 1071986461069115472) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9463472261) (lf 3424627) (lf 9463472261) (lf 9463472261)) (node (lf 20401471528) (lf 900818891184865332) (lf 20401471528) (lf 20401471528)) (node (lf 12618104419007622332438) (lf 9372081019704308629600) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7852433461) (lf 8781713105571002810380) (lf 7852433461) (lf 7852433461))) (node (node (lf 1216014783430647814) (lf 878307490923020316) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 8254873627) (lf 7822176177757792567324) (lf 8254873627) (lf 8254873627)) (node (lf 123709890977949) (lf 12616958003) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224719037) (lf 122058407919676) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1286173) (lf 1008913530995081268) (lf 1286173) (lf 1286173)) (node (lf 1056833) (lf 109962437656616) (lf 1056833) (lf 1056833)) (node (lf 7315693605) (lf 129754385449030) (lf 7315693605) (lf 7315693605)) (node (lf 9482770506747171569856) (lf 1062939679261245476) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 99517145063587) (lf 1144039662764933220) (lf 99517145063587) (lf 99517145063587)) (node (lf 1925315) (lf 123159664394326) (lf 1925315) (lf 1925315)) (node (lf 132507057873125) (lf 1062924286098456584) (lf 132507057873125) (lf 132507057873125)) (lf 3424567))) (node (node (node (lf 9597689991) (lf 3539325) (lf 9597689991) (lf 9597689991)) (node (lf 11363716797751741530148) (lf 1026930675867746376) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 15101239497) (lf 806234502379896840) (lf 15101239497) (lf 15101239497)) (node (lf 2040055) (lf 693632413309550606) (lf 2040055) (lf 2040055))) (node (node (lf 79724123619464) (lf 13087522846) (lf 79724123619464) (lf 79724123619464)) (node (lf 35738221977629) (lf 138548935098396) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332690001951) (lf 16577691740) (lf 53332690001951) (lf 53332690001951)) (node (lf 115457138711704186634747966) (lf 17180917830) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 120956816408716) (lf 1008913531800387648) (lf 120956816408716) (lf 120956816408716)) (node (lf 1613893) (lf 1080980470076440616) (lf 1613893) (lf 1613893)) (node (lf 1099008066820014244) (lf 1062971569863491678) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3293449) (lf 1153029265336877124) (lf 3293449) (lf 3293449))) (node (node (lf 6912548903) (lf 10201727000) (lf 6912548903) (lf 6912548903)) (node (lf 5436465167) (lf 17047617662) (lf 5436465167) (lf 5436465167)) (node (lf 13503584176538449985582) (lf 8781289767206029213708) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3293509)))) (node (node (node (node (lf 548871) (lf 3408215) (lf 548871) (lf 548871)) (node (lf 92919941079177) (lf 1116979578671136798) (lf 92919941079177) (lf 92919941079177)) (node (lf 6107619411) (lf 1135039060378615872) (lf 6107619411) (lf 6107619411)) (node (lf 17181843692) (lf 738667309400621068) (lf 17181843692) (lf 17181843692))) (node (node (lf 92919001325701) (lf 123158389719136) (lf 92919001325701) (lf 92919001325701)) (node (lf 2023615) (lf 131956697333860) (lf 2023615) (lf 2023615)) (node (lf 6241869851) (lf 135799081844748) (lf 6241869851) (lf 6241869851)) (node (lf 16980599019) (lf 999877188910710798) (lf 16980599019) (lf 16980599019))) (node (node (lf 10671546503) (lf 1144021519011135528) (lf 10671546503) (lf 10671546503)) (node (lf 1135012671898681500) (lf 9150593952646429409308) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 9371950412022486253726) (lf 135800692539428) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926889590881) (lf 8117414153830718210074) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 855771350710796430) (lf 963886881576763476) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1646665) (lf 138550545711156) (lf 1646665) (lf 1646665)) (node (lf 8120999977) (lf 122054918258696) (lf 8120999977) (lf 8120999977)) (node (lf 3244315) (lf 1071978764487606342) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597579) (lf 3244397) (lf 1597579) (lf 1597579)) (node (lf 385039) (lf 13422952520) (lf 385039) (lf 385039)) (node (lf 14832804051) (lf 8412724220483030745172) (lf 14832804051) (lf 14832804051)) (node (lf 1859795) (lf 1062926485121712140) (lf 1859795) (lf 1859795))) (node (node (lf 147336437276676) (lf 1026927927625547800) (lf 147336437276676) (lf 147336437276676)) (node (lf 12416622745) (lf 1080990364607496216) (lf 12416622745) (lf 12416622745)) (node (lf 51133398294557) (lf 806234502782550030) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658419804) (lf 107763145932836) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10404369013426366930962) (lf 16913031292) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 17114325179) (lf 105563719991326) (lf 17114325179) (lf 17114325179)) (node (lf 140752589668572) (lf 135802840023108) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224751857) (lf 1071941381092147226) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 1335331) (lf 1035951072684589152) (lf 1335331) (lf 1335331)) (node (lf 876635) (lf 125357748158536) (lf 876635) (lf 876635)) (node (lf 16040960235) (lf 7231970428395444469768) (lf 16040960235) (lf 16040960235)) (node (lf 3326251) (lf 8781650099156684619868) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221601413) (lf 3375481) (lf 13221601413) (lf 13221601413)) (node (lf 1466419) (lf 864793392700719162) (lf 1466419) (lf 1466419)) (node (lf 14967038103) (lf 1117024664419237990) (lf 14967038103) (lf 14967038103)) (node (lf 16712114357) (lf 103363622961166) (lf 16712114357) (lf 16712114357))) (node (node (lf 96216999387271) (lf 963877533110681628) (lf 96216999387271) (lf 96216999387271)) (node (lf 855787295844221082) (lf 1080956280014962716) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 139103322218701) (lf 13154803780) (lf 139103322218701) (lf 139103322218701)) (node (lf 139104664527069) (lf 13153910852) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 33537051025421) (lf 1116999922052169780) (lf 33537051025421) (lf 33537051025421)) (node (lf 1153027620231151800) (lf 16107503656) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 130307497681093) (lf 140754065293382) (lf 130307497681093) (lf 130307497681093)) (node (lf 3162371) (lf 999889283538616356) (lf 3162371) (lf 3162371))) (node (node (lf 125906229469349) (lf 1144040762276560998) (lf 125906229469349) (lf 125906229469349)) (node (lf 8634058124478226382986) (lf 125359358771296) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 132507057823949) (lf 999873890375827464) (lf 132507057823949) (lf 132507057823949)) (lf 3391803))) (node (node (node (lf 11208351879) (lf 3441023) (lf 11208351879) (lf 11208351879)) (node (lf 9002857885867424759972) (lf 1135017066924834888) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295834777) (lf 135798813409288) (lf 14295834777) (lf 14295834777)) (node (lf 2039929) (lf 738668409583337486) (lf 2039929) (lf 2039929))) (node (node (lf 1204243) (lf 1008913529518686238) (lf 1204243) (lf 1204243)) (node (lf 11658900736126696718364) (lf 8265006121918684200988) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 69825364418591) (lf 16577822828) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358887647) (lf 15972810832) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 120958896808076) (lf 1116998270033264704) (lf 120958896808076) (lf 120958896808076)) (node (lf 11953940559313576148996) (lf 9298167911833444024360) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449927751) (lf 630578719320277000) (lf 7449927751) (lf 7449927751)) (node (lf 3244301) (lf 1071964470836330564) (lf 3244301) (lf 3244301))) (node (node (lf 11342766215) (lf 756690508969213980) (lf 11342766215) (lf 11342766215)) (node (lf 7449862223) (lf 1080969475362652206) (lf 7449862223) (lf 7449862223)) (node (lf 132507192058031) (lf 103363488743436) (lf 132507192058031) (lf 132507192058031)) (lf 3293511)))) (node (node (node (node (lf 9518817198302440767492) (lf 3440987) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 92919873962120) (lf 837761899331797032) (lf 92919873962120) (lf 92919873962120)) (node (lf 14698602707) (lf 8486511190180933402696) (lf 14698602707) (lf 14698602707)) (node (lf 2023669) (lf 846753700457709580) (lf 2023669) (lf 2023669))) (node (node (lf 110512261177481) (lf 16107307075) (lf 110512261177481) (lf 110512261177481)) (node (lf 9076653869361316282518) (lf 138554572406908) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967087323) (lf 1112511163147206668) (lf 14967087323) (lf 14967087323)) (node (lf 17114816731) (lf 8191345238716696985614) (lf 17114816731) (lf 17114816731))) (node (node (lf 1253401) (lf 12886040640) (lf 1253401) (lf 1253401)) (node (lf 8523358271) (lf 9150611967044938924060) (lf 8523358271) (lf 8523358271)) (node (lf 6510338141) (lf 1112518861339328548) (lf 6510338141) (lf 6510338141)) (node (lf 14167680482238421270592) (lf 8117450182627737239578) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 999903581552427150) (lf 131955624009812) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 5436416071) (lf 16107651130) (lf 5436416071) (lf 5436416071)) (node (lf 1621351947657871400) (lf 6051225685288554807304) (lf 1621351947657871400) (lf 1621351947657871400)) (node (lf 3211553) (lf 1153052355081388102) (lf 3211553) (lf 3211553)))) (node (node (node (lf 7158066364012550996100) (lf 3162479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403384938639) (lf 15302000740) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443482325) (lf 9298276022413756923988) (lf 16443482325) (lf 16443482325)) (node (lf 2007157) (lf 999876089399083020) (lf 2007157) (lf 2007157))) (node (node (lf 702640716170477700) (lf 1135014318682636312) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16711688377) (lf 7379409283991684235292) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057693) (lf 135799216062478) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792886373586534460) (lf 122056797306916) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 120407194837147) (lf 1008913530592428078) (lf 120407194837147) (lf 120407194837147)) (node (lf 1581121) (lf 125354929586206) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 1062957276212330564) (lf 15369789603) (lf 15369789603)) (node (lf 141304224686273) (lf 882795691616272420) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 15235063971) (lf 1117015865977405536) (lf 15235063971) (lf 15235063971)) (node (lf 1794253) (lf 138551887888456) (lf 1794253) (lf 1794253)) (node (lf 16846282987) (lf 882780299124572168) (lf 16846282987) (lf 16846282987)) (lf 3309873))) (node (node (node (lf 1543577607) (lf 3506553) (lf 1543577607) (lf 1543577607)) (node (lf 417811) (lf 1135009370343440442) (lf 417811) (lf 417811)) (node (lf 16711868629) (lf 1144052859924365436) (lf 16711868629) (lf 16711868629)) (node (lf 16443547861) (lf 120955809267726) (lf 16443547861) (lf 16443547861))) (node (node (lf 6420178585566483398790) (lf 1035913685531148316) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1126004372998078618) (lf 98966515908636) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9298167940976811344076) (lf 2023494) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 9445872513900345131228) (lf 129755526299716) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6241361933) (lf 954870335869190202) (lf 6241361933) (lf 6241361933)) (node (lf 140750441906360) (lf 7379535391378320605224) (lf 140750441906360) (lf 140750441906360)) (node (lf 134706081079461) (lf 122053777408080) (lf 134706081079461) (lf 134706081079461)) (node (lf 3318163) (lf 882808885755805756) (lf 3318163) (lf 3318163))) (node (node (lf 1026919682362613922) (lf 139654084452478) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 15906611405) (lf 138553498501216) (lf 15906611405) (lf 15906611405)) (node (lf 1135039063399416036) (lf 8707854069482969071624) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3277117))) (node (node (node (lf 9740061028098481635332) (lf 107212585435160) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 516119) (lf 1117009265485086804) (lf 516119) (lf 516119)) (node (lf 16711950489) (lf 806222408020246540) (lf 16711950489) (lf 16711950489)) (node (lf 17249018101) (lf 846754799969337358) (lf 17249018101) (lf 17249018101))) (node (node (lf 14161240211) (lf 13087604776) (lf 14161240211) (lf 14161240211)) (node (lf 103916399665309) (lf 8412616103305648078876) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202833862875) (lf 98416626024474) (lf 140202833862875) (lf 140202833862875)) (node (lf 9445881521099734106334) (lf 130856648556636) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 6375596059) (lf 1144019867797536832) (lf 6375596059) (lf 6375596059)) (node (lf 125908377247941) (lf 1080990365681238056) (lf 125908377247941) (lf 125908377247941)) (node (lf 135255904018658) (lf 78074452492296) (lf 135255904018658) (lf 135255904018658)) (node (lf 3162383) (lf 8781641078763290329156) (lf 3162383) (lf 3162383))) (node (node (lf 11745419399) (lf 900805697045331996) (lf 11745419399) (lf 11745419399)) (node (lf 14966972559) (lf 9298276001523035996206) (lf 14966972559) (lf 14966972559)) (node (lf 140203773452495) (lf 120955675049996) (lf 140203773452495) (lf 140203773452495)) (lf 3342667)))) (node (node (node (node (lf 1335429) (lf 3293533) (lf 1335429) (lf 1335429)) (node (lf 163831125229602) (lf 1026913083681701928) (lf 163831125229602) (lf 163831125229602)) (node (lf 1744981) (lf 9371954905720602493000) (lf 1744981) (lf 1744981)) (node (lf 2007219) (lf 882782498147827724) (lf 2007219) (lf 2007219))) (node (node (lf 7379454313395251101828) (lf 138551552508028) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8120639541) (lf 1144052853481914492) (lf 8120639541) (lf 8120639541)) (node (lf 14967070931) (lf 1112519959240359948) (lf 14967070931) (lf 14967070931)) (node (lf 9372081034554964132026) (lf 10335338522) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10268893321) (lf 14362894422) (lf 10268893321) (lf 10268893321)) (node (lf 4228243487) (lf 1117024659453181980) (lf 4228243487) (lf 4228243487)) (node (lf 70925010313297) (lf 135802303070268) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304359002337) (lf 84667764621338) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 4362313753) (lf 1008923977362178134) (lf 4362313753) (lf 4362313753)) (node (lf 44535120437257) (lf 109964048269376) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449976939) (lf 7231862342004387381256) (lf 7449976939) (lf 7449976939)) (node (lf 3195173) (lf 1153042459476590672) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630585349) (lf 3309935) (lf 4630585349) (lf 4630585349)) (node (lf 130853629116558) (lf 17046831230) (lf 130853629116558) (lf 130853629116558)) (node (lf 1761367) (lf 1135039062526099552) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 8191345237617185357836) (lf 8389566565) (lf 8389566565))) (node (node (lf 918820095354028164) (lf 10470121500) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9150449853405299277976) (lf 9150296715071022415900) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12839492374438441861148) (lf 16577151002) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139105067180253) (lf 107764756545596) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8043492070650799079562) (lf 878304193998700596) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8657575997) (lf 1080987066475216926) (lf 8657575997) (lf 8657575997)) (node (lf 1876069) (lf 120958292295750) (lf 1876069) (lf 1876069)) (node (lf 141303956119745) (lf 8707745998485074772004) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 10773348927599102173218) (lf 1035953271707844708) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1794255) (lf 16107864148) (lf 1794255) (lf 1794255)) (node (lf 200118431989860) (lf 9445615746041636225032) (lf 200118431989860) (lf 200118431989860)) (lf 3506485))) (node (node (node (lf 2617368583) (lf 3375485) (lf 2617368583) (lf 2617368583)) (node (lf 1466515) (lf 1116998270368809024) (lf 1466515) (lf 1466515)) (node (lf 15101255833) (lf 9127223304) (lf 15101255833) (lf 15101255833)) (node (lf 991351) (lf 140747018862606) (lf 991351) (lf 991351))) (node (node (lf 7600842271574514024582) (lf 1116999920441557020) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 68723839311931) (lf 116558702215196) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298154428528259072156) (lf 2023504) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 9335178535360133824700) (lf 14764703814) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 121506572230797) (lf 900827140743299136) (lf 121506572230797) (lf 121506572230797)) (node (lf 680003) (lf 8486403086197690269736) (lf 680003) (lf 680003)) (node (lf 1099008066820260004) (lf 140754065293392) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3383707) (lf 107757508804676) (lf 3383707) (lf 3383707))) (node (node (lf 1026919682362613892) (lf 1144050657881211000) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1695823) (lf 16108011622) (lf 1695823) (lf 1695823)) (node (lf 1135039063399366860) (lf 639588117598289932) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3178821))) (node (node (node (lf 9740205152083657170948) (lf 1179787) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1515687) (lf 1117010364996714582) (lf 1515687) (lf 1515687)) (node (lf 1117015867253227672) (lf 12013633548) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8523849851) (lf 8781532962685419290638) (lf 8523849851) (lf 8523849851))) (node (node (lf 5838675991) (lf 954870334661230632) (lf 5838675991) (lf 5838675991)) (node (lf 139101174472885) (lf 9298059818845317169180) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202833862815) (lf 135800021450778) (lf 140202833862815) (lf 140202833862815)) (node (lf 9408965512754617893054) (lf 130857722298476) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6375858207) (lf 1008916280780783688) (lf 6375858207) (lf 6375858207)) (node (lf 8412670170696942895236) (lf 9372080988917983051816) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365720846502) (lf 8117206978352254140424) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3293455) (lf 129749620490310) (lf 3293455) (lf 3293455))) (node (node (lf 1384489) (lf 1035913685866692636) (lf 1384489) (lf 1384489)) (node (lf 1513262256791076936) (lf 9150485886046581620800) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8855513644349823500462) (lf 140746884644876) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3260753))))) (node (node (node (node (node (lf 286725) (lf 3490133) (lf 286725) (lf 286725)) (node (lf 2751766537) (lf 756691608480841758) (lf 2751766537) (lf 2751766537)) (node (lf 5839167571) (lf 9371954901322555981888) (lf 5839167571) (lf 5839167571)) (node (lf 16175186156) (lf 8191048000041778364428) (lf 16175186156) (lf 16175186156))) (node (node (lf 110511187370119) (lf 109964250185800) (lf 110511187370119) (lf 110511187370119)) (node (lf 1466519) (lf 1117015862554853472) (lf 1466519) (lf 1466519)) (node (lf 6376104027) (lf 882782500765073420) (lf 6376104027) (lf 6376104027)) (node (lf 8523833403) (lf 1071934784022298638) (lf 8523833403) (lf 8523833403))) (node (node (lf 14429659287) (lf 131954482937896) (lf 14429659287) (lf 14429659287)) (node (lf 9298023808194401697948) (lf 9371909845535072895004) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9371954918371161194654) (lf 98417297113124) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023808609) (lf 8781388854094412939290) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 122608365592731) (lf 1117002671837872200) (lf 122608365592731) (lf 122608365592731)) (node (lf 98530627489893313900199942) (lf 102266661453876) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121016361) (lf 9127378952) (lf 8121016361) (lf 8121016361)) (node (lf 3522841) (lf 1071977664975962182) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1597575) (lf 3309929) (lf 1597575) (lf 1597575)) (node (lf 1433647) (lf 12080775220) (lf 1433647) (lf 1433647)) (node (lf 1531287651155091538) (lf 9150620998433449492552) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 2056419) (lf 76971183226892) (lf 2056419) (lf 2056419))) (node (node (lf 1171595) (lf 954870333587488792) (lf 1171595) (lf 1171595)) (node (lf 8120639513) (lf 9150395792063801491480) (lf 8120639513) (lf 8120639513)) (node (lf 9224371956933029675162) (lf 12013649934) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889361469) (lf 130852219371546) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10404224882845128286226) (lf 1966147) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 17114341567) (lf 92369580261406) (lf 17114341567) (lf 17114341567)) (node (lf 141302345490653) (lf 107757508788275) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358904033) (lf 990876586591518746) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1297089473536049180) (lf 1135024766928781398) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 647235) (lf 139650862661696) (lf 647235) (lf 647235)) (node (lf 909419) (lf 8707601867903835865096) (lf 909419) (lf 909419)) (node (lf 3195179) (lf 1153051255569743952) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074084997) (lf 3506547) (lf 11074084997) (lf 11074084997)) (node (lf 20401618990) (lf 1026919680751468596) (lf 20401618990) (lf 20401618990)) (node (lf 12618104422856248573974) (lf 1080990369707769956) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980582645) (lf 9445804899425009385484) (lf 16980582645) (lf 16980582645))) (node (node (lf 1216014783430770703) (lf 900805696709787676) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 94905178124558541550665754) (lf 8264898035527627112476) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766869) (lf 12617932860) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224653533) (lf 129754989428796) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1946378253) (lf 1026927929504596020) (lf 1946378253) (lf 1946378253)) (node (lf 141300197744829) (lf 116559507521576) (lf 141300197744829) (lf 141300197744829)) (node (lf 7852564549) (lf 135805524607046) (lf 7852564549) (lf 7852564549)) (node (lf 9482770506746634698944) (lf 1071946878650204196) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 125905424130211) (lf 131956831969382) (lf 125905424130211) (lf 125905424130211)) (node (lf 1925339) (lf 16107880534) (lf 1925339) (lf 1925339)) (node (lf 139104396091627) (lf 1071931485487415304) (lf 139104396091627) (lf 139104396091627)) (lf 3506487))) (node (node (node (lf 10134560903) (lf 3359103) (lf 10134560903) (lf 10134560903)) (node (lf 103916265447589) (lf 1035937875122503752) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711950549) (lf 846775145363636232) (lf 16711950549) (lf 16711950549)) (node (lf 2089207) (lf 8707556835206096961550) (lf 2089207) (lf 2089207))) (node (node (lf 9731948684) (lf 878307491057238046) (lf 9731948684) (lf 9731948684)) (node (lf 68723839311925) (lf 139648446742556) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825498701855) (lf 15838576691) (lf 69825498701855) (lf 69825498701855)) (node (lf 115457138711704186634616894) (lf 14764703824) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 120958896808090) (lf 1026927930309902400) (lf 120958896808090) (lf 120958896808090)) (node (lf 55531042054213) (lf 9298113868637915480104) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 1153052358504087662) (lf 1892455) (lf 1892455)) (node (lf 3326217) (lf 990899676335702084) (lf 3326217) (lf 3326217))) (node (node (lf 3154436131) (lf 1026904287588679704) (lf 3154436131) (lf 3154436131)) (node (lf 6375989319) (lf 138555109113976) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735787) (lf 9445372553860781031436) (lf 140203907735787) (lf 140203907735787)) (lf 3342661)))) (node (node (node (node (lf 286739) (lf 3424599) (lf 286739) (lf 286739)) (node (lf 101716168319113) (lf 1134993977180651550) (lf 101716168319113) (lf 101716168319113)) (node (lf 14430150867) (lf 1144046259633373248) (lf 14430150867) (lf 14430150867)) (node (lf 1007733) (lf 738667310071709708) (lf 1007733) (lf 1007733))) (node (node (lf 110511187370117) (lf 125353990381668) (lf 110511187370117) (lf 110511187370117)) (node (lf 1368215) (lf 131956831551590) (lf 1368215) (lf 1368215)) (node (lf 8255168603) (lf 98415686582284) (lf 8255168603) (lf 8255168603)) (node (lf 16980599003) (lf 1062927584633421838) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429708439) (lf 13087653934) (lf 14429708439) (lf 14429708439)) (node (lf 4362592315) (lf 9371954881531346681884) (lf 4362592315) (lf 4362592315)) (node (lf 1843297) (lf 1112510065246175268) (lf 1843297) (lf 1843297)) (node (lf 70926889590849) (lf 8781496940485470027802) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 999886538786652302) (lf 1008922877850550356) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 44535120453701) (lf 105565599039546) (lf 44535120453701) (lf 44535120453701)) (node (lf 6778593321) (lf 129751499767816) (lf 6778593321) (lf 6778593321)) (node (lf 3293467) (lf 1153043558988234822) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1335443) (lf 3260781) (lf 1335443) (lf 1335443)) (node (lf 909359) (lf 14228258900) (lf 909359) (lf 909359)) (node (lf 14295916741) (lf 8486511196778003169364) (lf 14295916741) (lf 14295916741)) (node (lf 1859763) (lf 1071933684510670860) (lf 1859763) (lf 1859763))) (node (node (lf 17985282052) (lf 1035935126880305176) (lf 17985282052) (lf 17985282052)) (node (lf 16711622837) (lf 1117024659184746520) (lf 16711622837) (lf 16711622837)) (node (lf 68725718605853) (lf 846775145766289422) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419772) (lf 11006427172) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10404369013426501148690) (lf 17047249022) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 12819226783) (lf 116558836432926) (lf 12819226783) (lf 12819226783)) (node (lf 1859683) (lf 1112510067393658948) (lf 1859683) (lf 1859683)) (node (lf 141304224751841) (lf 1153006175592775706) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 303139) (lf 131956428505155) (lf 303139) (lf 303139)) (node (lf 1486246157188972610) (lf 126457259802696) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 15906726115) (lf 846751501434454024) (lf 15906726115) (lf 15906726115)) (node (lf 3178801) (lf 9445732885811436437596) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221798021) (lf 3408249) (lf 13221798021) (lf 13221798021)) (node (lf 434227) (lf 954865385248292922) (lf 434227) (lf 434227)) (node (lf 1108007568553951382) (lf 1144046262183510118) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549861) (lf 107761669537806) (lf 16980549861) (lf 16980549861))) (node (node (lf 96217938927759) (lf 1008892087766876188) (lf 96217938927759) (lf 96217938927759)) (node (lf 1126004373065261234) (lf 9150341751067296202780) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123709890863261) (lf 13154312260) (lf 123709890863261) (lf 123709890863261)) (node (lf 139104664527037) (lf 13153992772) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 51129237069837) (lf 1144021519816441908) (lf 51129237069837) (lf 51129237069837)) (node (lf 1153027620231151800) (lf 136350717116456) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 130307497681061) (lf 120958292295760) (lf 130307497681061) (lf 130307497681061)) (node (lf 3195139) (lf 1062939679261327396) (lf 3195139) (lf 3195139))) (node (node (lf 125905424130181) (lf 136355548954691) (lf 125905424130181) (lf 125905424130181)) (node (lf 14832738501) (lf 126458870415456) (lf 14832738501) (lf 14832738501)) (node (lf 139104396091597) (lf 1062924286098538504) (lf 139104396091597) (lf 139104396091597)) (lf 3440955))) (node (node (node (lf 747680011046158471) (lf 3539327) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 1098981675520925874) (lf 1144024266179592264) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16711852185) (lf 98415418146824) (lf 16711852185) (lf 16711852185)) (node (lf 8658034805) (lf 8707601871202370748430) (lf 8658034805) (lf 8658034805))) (node (node (lf 1812127763) (lf 1026927928028200990) (lf 1812127763) (lf 1812127763)) (node (lf 106115557187765) (lf 1080969474154692636) (lf 106115557187765) (lf 106115557187765)) (node (lf 105785658228184424664186958) (lf 17181335680) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304358887615) (lf 17180917840) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1302559) (lf 1116999922857476160) (lf 1302559) (lf 1302559)) (node (lf 11953940565910645915652) (lf 8486529186987256873000) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449927719) (lf 630578719991365640) (lf 7449927719) (lf 7449927719)) (node (lf 3260685) (lf 1153029265336959044) (lf 3260685) (lf 3260685))) (node (node (lf 15503532199) (lf 10470162460) (lf 15503532199) (lf 15503532199)) (node (lf 6375989263) (lf 1080987067548958766) (lf 6375989263) (lf 6375989263)) (node (lf 140203907735759) (lf 107761535320076) (lf 140203907735759) (lf 140203907735759)) (lf 3342663)))) (node (node (node (node (lf 1106053) (lf 3178845) (lf 1106053) (lf 1106053)) (node (lf 101166412513416) (lf 900812294115098664) (lf 101166412513416) (lf 101166412513416)) (node (lf 14430134419) (lf 1080987069293789256) (lf 14430134419) (lf 14430134419)) (node (lf 2056437) (lf 8117414146134136815628) (lf 2056437) (lf 2056437))) (node (node (lf 110512261243017) (lf 16107724944) (lf 110512261243017) (lf 110512261243017)) (node (lf 4362543157) (lf 139654084034686) (lf 4362543157) (lf 4362543157)) (node (lf 14832853203) (lf 1112518859728715788) (lf 14832853203) (lf 14832853203)) (node (lf 17114816699) (lf 8707854072781503954958) (lf 17114816699) (lf 17114816699))) (node (node (lf 1677910025) (lf 13087801408) (lf 1677910025) (lf 1677910025)) (node (lf 4228341807) (lf 9371972895929856196636) (lf 4228341807) (lf 4228341807)) (node (lf 70925010329681) (lf 882808893070671932) (lf 70925010329681) (lf 70925010329681)) (node (lf 14167680482238152835136) (lf 8191237158922709663770) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 4362330137) (lf 1117009268907638868) (lf 4362330137) (lf 4362330137)) (node (lf 44535120453641) (lf 136351925076026) (lf 44535120453641) (lf 44535120453641)) (node (lf 1621361843396739112) (lf 7231817306008113594376) (lf 1621361843396739112) (lf 1621361843396739112)) (node (lf 3277089) (lf 999920069864292432) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1089541) (lf 3211631) (lf 1089541) (lf 1089541)) (node (lf 131404458745999) (lf 1966224) (lf 131404458745999) (lf 131404458745999)) (node (lf 16443416773) (lf 1080987070233313366) (lf 16443416773) (lf 16443416773)) (node (lf 8389599349) (lf 1062926485121794060) (lf 8389599349) (lf 8389599349))) (node (node (lf 7526974222789667537028) (lf 1144021517937393688) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416524441) (lf 7895918118056491204636) (lf 12416524441) (lf 12416524441)) (node (lf 68725718556701) (lf 990890333842407438) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224768237) (lf 129753378816036) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 102815008776339) (lf 1035935128356700206) (lf 102815008776339) (lf 102815008776339)) (node (lf 532543) (lf 16107421726) (lf 532543) (lf 532543)) (node (lf 15504007331) (lf 1071964470836232243) (lf 15504007331) (lf 15504007331)) (node (lf 141304224555201) (lf 882795692287361060) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1017911383462019235) (lf 1135030260728823904) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1925325) (lf 139651399532616) (lf 1925325) (lf 1925325)) (node (lf 1941613) (lf 8117450172732132589576) (lf 1941613) (lf 1941613)) (lf 3326257))) (node (node (node (lf 2617319431) (lf 3539321) (lf 2617319431) (lf 2617319431)) (node (lf 1482931) (lf 900825488254632000) (lf 1482931) (lf 1482931)) (node (lf 14430150809) (lf 129754385539180) (lf 14430150809) (lf 14430150809)) (node (lf 16443547829) (lf 122055320911886) (lf 16443547829) (lf 16443547829))) (node (node (lf 7600770206283894702214) (lf 1035935127148740636) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1548349) (lf 102265050841116) (lf 1548349) (lf 1548349)) (node (lf 8265136760400524181660) (lf 655411) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 9445872513900345131196) (lf 130855037943876) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6241624093) (lf 1008913531397734458) (lf 6241624093) (lf 6241624093)) (node (lf 1597507) (lf 7379562412976084877352) (lf 1597507) (lf 1597507)) (node (lf 130307497435301) (lf 135804584968272) (lf 130307497435301) (lf 130307497435301)) (node (lf 3416479) (lf 8117450201319434911804) (lf 3416479) (lf 3416479))) (node (node (lf 1026913085091496068) (lf 1135043454868357240) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14832738445) (lf 139653010145376) (lf 14832738445) (lf 14832738445)) (node (lf 1080994218402152652) (lf 8781641045777941495816) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3309885))) (node (node (node (lf 9740205143286557491204) (lf 85771571781660) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 93696104730989123072213014) (lf 1135023663994601556) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711753881) (lf 639588120886624268) (lf 16711753881) (lf 16711753881)) (node (lf 17249018041) (lf 882783596988366862) (lf 17249018041) (lf 17249018041))) (node (node (lf 945853788618670227) (lf 878300894658461736) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 139100906021045) (lf 8486403079600620503068) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202833862871) (lf 135800021368858) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445881521099734106302) (lf 140752253354076) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 2080563215) (lf 1144021520621748288) (lf 2080563215) (lf 2080563215)) (node (lf 8412670172896167502018) (lf 9150620980841263448104) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1108016365720846502) (lf 6051171642093026263048) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3211535) (lf 8781650085962545086532) (lf 3211535) (lf 3211535))) (node (node (lf 15503581351) (lf 954848892573876252) (lf 15503581351) (lf 15503581351)) (node (lf 16040714383) (lf 9372062977818008420398) (lf 16040714383) (lf 16040714383)) (node (lf 140203773452463) (lf 122055186694156) (lf 140203773452463) (lf 140203773452463)) (lf 3178833)))) (node (node (node (node (lf 1597573) (lf 3342685) (lf 1597573) (lf 1597573)) (node (lf 163834346455074) (lf 131952670801960) (lf 163834346455074) (lf 163834346455074)) (node (lf 51132995625029) (lf 8486529204579442917448) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056439) (lf 8191237151226128269324) (lf 2056439) (lf 2056439))) (node (node (lf 7379454317793297612932) (lf 878287699444989976) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4362543145) (lf 85772107743256) (lf 4362543145) (lf 4362543145)) (node (lf 16846151899) (lf 1152998479011143692) (lf 16846151899) (lf 16846151899)) (node (lf 2072701) (lf 10335420442) (lf 2072701) (lf 2072701))) (node (node (lf 12416393353) (lf 15033983072) (lf 12416393353) (lf 12416393353)) (node (lf 8523341871) (lf 1135039057962696732) (lf 8523341871) (lf 8523341871)) (node (lf 6510321745) (lf 1112510066856788028) (lf 6510321745) (lf 6510321745)) (node (lf 141304359002305) (lf 990876586591436826) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 6509797401) (lf 1026938375871692886) (lf 6509797401) (lf 6509797401)) (node (lf 4899512329) (lf 123158187999296) (lf 4899512329) (lf 4899512329)) (node (lf 7315742819) (lf 738665110377365512) (lf 7315742819) (lf 7315742819)) (node (lf 3227941) (lf 1062971565098647632) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483134469) (lf 3342703) (lf 2483134469) (lf 2483134469)) (node (lf 130854635823246) (lf 864786795630952494) (lf 130854635823246) (lf 130854635823246)) (node (lf 52232641470535) (lf 1144046261780856928) (lf 52232641470535) (lf 52232641470535)) (node (lf 8389566549) (lf 8781641047976964751372) (lf 8389566549) (lf 8389566549))) (node (node (lf 1171471) (lf 13087506460) (lf 1171471) (lf 1171471)) (node (lf 1531963) (lf 9371657643955939688476) (lf 1531963) (lf 1531963)) (node (lf 12839492372788973043740) (lf 11006271524) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139105067180221) (lf 12617039932) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8043618172539944263818) (lf 878307492533633076) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8657575997) (lf 95668786282536) (lf 8657575997) (lf 8657575997)) (node (lf 6778806341) (lf 135804450734150) (lf 6778806341) (lf 6778806341)) (node (lf 141303419248833) (lf 90165322760228) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 10773348921001831055364) (lf 131956697751652) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1925327) (lf 136353669906516) (lf 1925327) (lf 1925327)) (node (lf 200119438647402) (lf 74772159971336) (lf 200119438647402) (lf 200119438647402)) (lf 3522869))) (node (node (node (lf 4764852231) (lf 3391869) (lf 4764852231) (lf 4764852231)) (node (lf 1482805) (lf 1135012668878323776) (lf 1482805) (lf 1482805)) (node (lf 16711868617) (lf 12013600776) (lf 16711868617) (lf 16711868617)) (node (lf 1040503) (lf 6051225688587089690638) (lf 1040503) (lf 1040503))) (node (node (lf 79724190736521) (lf 1135014318951071772) (lf 79724190736521) (lf 79724190736521)) (node (lf 33539064504349) (lf 123155772080156) (lf 33539064504349) (lf 33539064504349)) (node (lf 9298167940976408625308) (lf 14764703795) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9445872510601273245884) (lf 14898937926) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 121508719730843) (lf 954870336271843392) (lf 121508719730843) (lf 121508719730843)) (node (lf 1614019) (lf 1080973873006575656) (lf 1614019) (lf 1614019)) (node (lf 1062975421309026468) (lf 999920075568562268) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3178761) (lf 990899676335620164) (lf 3178761) (lf 3178761))) (node (node (lf 1368103) (lf 1144052853146370172) (lf 1368103) (lf 1368103)) (node (lf 5436465223) (lf 136354877866086) (lf 5436465223) (lf 5436465223)) (node (lf 1957999) (lf 639588118269378572) (lf 1957999) (lf 1957999)) (lf 3195205))) (node (node (node (lf 84122371432583) (lf 1597584) (lf 84122371432583) (lf 84122371432583)) (node (lf 1515671) (lf 1144031962760986710) (lf 1515671) (lf 1515671)) (node (lf 1117010369560772760) (lf 16577036300) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 8389615723) (lf 78070694854670) (lf 8389615723) (lf 8389615723))) (node (node (lf 5838659603) (lf 963877533915988008) (lf 5838659603) (lf 5838659603)) (node (lf 139101174472861) (lf 9371846795140289593372) (lf 139101174472861) (lf 139101174472861)) (node (lf 140202699612375) (lf 1112511164086730778) (lf 140202699612375) (lf 140202699612375)) (node (lf 2105473) (lf 738675005982015514) (lf 2105473) (lf 2105473))) (node (node (lf 52228882915343) (lf 1026930679290298440) (lf 52228882915343) (lf 52228882915343)) (node (lf 8412670172895966150788) (lf 105564793733166) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8121016421) (lf 84671522357256) (lf 8121016421) (lf 8121016421)) (node (lf 3326223) (lf 130849266335814) (lf 3326223) (lf 3326223))) (node (node (lf 2751782921) (lf 131951865495580) (lf 2751782921) (lf 2751782921)) (node (lf 184723389923400) (lf 8412724209487914467392) (lf 184723389923400) (lf 184723389923400)) (node (lf 9372026984762365821102) (lf 6936669403027247153164) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3293521))))) (node (node (node (node (node (lf 155655) (lf 3539285) (lf 155655) (lf 155655)) (node (lf 466985) (lf 963857191340261406) (lf 466985) (lf 466985)) (node (lf 6107603027) (lf 9150611986836148224064) (lf 6107603027) (lf 6107603027)) (node (lf 140753663541484) (lf 8781343810401557757964) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 84122371432581) (lf 117660831580246) (lf 84122371432581) (lf 84122371432581)) (node (lf 1564839) (lf 1135030261064368224) (lf 1564839) (lf 1564839)) (node (lf 6241869907) (lf 76970511982604) (lf 6241869907) (lf 6241869907)) (node (lf 8255266875) (lf 1152999578522927118) (lf 8255266875) (lf 8255266875))) (node (node (lf 10671546515) (lf 1116999921246863400) (lf 10671546515) (lf 10671546515)) (node (lf 1135012671898730652) (lf 8412724189696705167388) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 9371954918371161129118) (lf 135800692457508) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023808577) (lf 7231970438291049119770) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 122606218043535) (lf 1135017070347386952) (lf 122606218043535) (lf 122606218043535)) (node (lf 98531217785703672605851654) (lf 105565196386356) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912811049) (lf 9127460872) (lf 6912811049) (lf 6912811049)) (node (lf 3162395) (lf 1153042459476590662) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1204363) (lf 3178861) (lf 1204363) (lf 1204363)) (node (lf 385063) (lf 12483428410) (lf 385063) (lf 385063)) (node (lf 1531287650685304900) (lf 1117024662405972040) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2056403) (lf 990868890010042380) (lf 2056403) (lf 2056403))) (node (node (lf 1269899) (lf 963877532842246168) (lf 1269899) (lf 1269899)) (node (lf 12953526453) (lf 1080973871932833816) (lf 12953526453) (lf 12953526453)) (node (lf 1810525) (lf 9530433550) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 140747824168986) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10404368998033204142098) (lf 1966275) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12819325103) (lf 1080956280149180446) (lf 12819325103) (lf 12819325103)) (node (lf 17248821471) (lf 107764152664132) (lf 17248821471) (lf 17248821471)) (node (lf 141304358904001) (lf 999883785980477466) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1297089473536049176) (lf 1144031966183538774) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 745551) (lf 117661166649416) (lf 745551) (lf 745551)) (node (lf 876643) (lf 8781388844198808289288) (lf 876643) (lf 876643)) (node (lf 3244331) (lf 1153052355081388112) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221568645) (lf 3539315) (lf 13221568645) (lf 13221568645)) (node (lf 167130062766120) (lf 131953476108340) (lf 167130062766120) (lf 167130062766120)) (node (lf 14967038163) (lf 9150621013826612281444) (lf 14967038163) (lf 14967038163)) (node (lf 16712114405) (lf 84671925010446) (lf 16712114405) (lf 16712114405))) (node (node (lf 9961593105864873598982) (lf 900827138327379996) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 105016045559963) (lf 8412471988117571960860) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103053766813) (lf 12617441340) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224653501) (lf 130854501072956) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 4093878299) (lf 1035935128759353396) (lf 4093878299) (lf 4093878299)) (node (lf 141300197728441) (lf 123156577386536) (lf 141300197728441) (lf 141300197728441)) (node (lf 6778560549) (lf 130853897093190) (lf 6778560549) (lf 6778560549)) (node (lf 9482770504547611443392) (lf 1153011673150832676) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 125906229436579) (lf 1117019164512288870) (lf 125906229436579) (lf 125906229436579)) (node (lf 1794187) (lf 136353804124246) (lf 1794187) (lf 1794187)) (node (lf 139104127639781) (lf 1152996279988043784) (lf 139104127639781) (lf 139104127639781)) (lf 3522871))) (node (node (node (lf 11208302727) (lf 3383707) (lf 11208302727) (lf 11208302727)) (node (lf 134702859460773) (lf 131954818285640) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101239449) (lf 882803942382665736) (lf 15101239449) (lf 15101239449)) (node (lf 2023655) (lf 6936714440123032567822) (lf 2023655) (lf 2023655))) (node (node (lf 9731948680) (lf 954870333990141982) (lf 9731948680) (lf 9731948680)) (node (lf 11658630518499585720348) (lf 1080962877084827676) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 69825364451415) (lf 15839158380) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304358985967) (lf 14898937936) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 990895282651873420) (lf 1035935129564659776) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11953940565910847266882) (lf 1080981569588084776) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7449927779) (lf 5239505895649074839560) (lf 7449927779) (lf 7449927779)) (node (lf 3178765) (lf 999906875724660804) (lf 3178765) (lf 3178765))) (node (node (lf 6912598055) (lf 131951597060120) (lf 6912598055) (lf 6912598055)) (node (lf 7449731143) (lf 139654620758136) (lf 7449731143) (lf 7449731143)) (node (lf 132507192090799) (lf 84671790792716) (lf 132507192090799) (lf 132507192090799)) (lf 3162439)))) (node (node (node (node (lf 548883) (lf 3490135) (lf 548883) (lf 548883)) (node (lf 828755251310133384) (lf 1144001176435408926) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14698586323) (lf 8265096218100487585864) (lf 14698586323) (lf 14698586323)) (node (lf 958547) (lf 8707601870102859120652) (lf 958547) (lf 958547))) (node (node (lf 92919001391241) (lf 125357412974692) (lf 92919001391241) (lf 92919001391241)) (node (lf 2023591) (lf 1135033559599251558) (lf 2023591) (lf 2023591)) (node (lf 6376087579) (lf 135799081926668) (lf 6376087579) (lf 6376087579)) (node (lf 16980598971) (lf 1071934784022380558) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642887) (lf 13087703092) (lf 14429642887) (lf 14429642887)) (node (lf 4362592303) (lf 8486529180390187106332) (lf 4362592303) (lf 4362592303)) (node (lf 53332690051153) (lf 1112511164757819428) (lf 53332690051153) (lf 53332690051153)) (node (lf 70926889394241) (lf 882790194058133530) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 999903581552459926) (lf 1026937276360065108) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4899528773) (lf 109963645616186) (lf 4899528773) (lf 4899528773)) (node (lf 8120770601) (lf 130851011411976) (lf 8120770601) (lf 8120770601)) (node (lf 3326235) (lf 1071986461069115462) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597587) (lf 3309933) (lf 1597587) (lf 1597587)) (node (lf 7449468943) (lf 14362476630) (lf 7449468943) (lf 7449468943)) (node (lf 121510330785989) (lf 1080987070099095636) (lf 121510330785989) (lf 121510330785989)) (node (lf 1728691) (lf 1152998479011299340) (lf 1728691) (lf 1728691))) (node (node (lf 17985404941) (lf 131954482806808) (lf 17985404941) (lf 17985404941)) (node (lf 12953526441) (lf 1144046256949018648) (lf 12953526441) (lf 12953526441)) (node (lf 68725987057749) (lf 882803942785318926) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658288700) (lf 11006509092) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 87421711769747) (lf 878307492130979886) (lf 87421711769747) (lf 87421711769747)) (node (lf 17114325167) (lf 117658348077086) (lf 17114325167) (lf 17114325167)) (node (lf 6913040483) (lf 999906881429028932) (lf 6913040483) (lf 6913040483)) (node (lf 141304224751809) (lf 8191345245313766752282) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 811043) (lf 131956429316192) (lf 811043) (lf 811043)) (node (lf 1695949) (lf 16107765832) (lf 1695949) (lf 1695949)) (node (lf 16846266603) (lf 8117414143935113560072) (lf 16846266603) (lf 16846266603)) (node (lf 3211569) (lf 9445804944504986124382) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1105927) (lf 3424633) (lf 1105927) (lf 1105927)) (node (lf 483379) (lf 1008908580776837178) (lf 483379) (lf 483379)) (node (lf 15101255893) (lf 1135043461646352504) (lf 15101255893) (lf 15101255893)) (node (lf 16980549845) (lf 9530032142) (lf 16980549845) (lf 16980549845))) (node (node (lf 113810124972175) (lf 1008913529384468508) (lf 113810124972175) (lf 113810124972175)) (node (lf 9224227824150620029082) (lf 9297915703657241051164) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218653) (lf 16577495108) (lf 139103322218653) (lf 139103322218653)) (node (lf 139104664395965) (lf 120959433146436) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 51131384569883) (lf 878307492936286266) (lf 51131384569883) (lf 51131384569883)) (node (lf 140750441922748) (lf 138549740404776) (lf 140750441922748) (lf 140750441922748)) (node (lf 125909316706469) (lf 135804450734160) (lf 125909316706469) (lf 125909316706469)) (node (lf 3227907) (lf 1071946878650286116) (lf 3227907) (lf 3227907))) (node (node (lf 125906229436549) (lf 136355549569144) (lf 125906229436549) (lf 125906229436549)) (node (lf 15906480325) (lf 16107962464) (lf 15906480325) (lf 15906480325)) (node (lf 139104127590605) (lf 1152996279988125704) (lf 139104127590605) (lf 139104127590605)) (lf 3522875))) (node (node (node (lf 1122313) (lf 3211649) (lf 1122313) (lf 1122313)) (node (lf 1098979476296319140) (lf 1008922874427998292) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16711950537) (lf 135798813491208) (lf 16711950537) (lf 16711950537)) (node (lf 8658034745) (lf 8781388847497343172622) (lf 8658034745) (lf 8658034745))) (node (node (lf 10403111059) (lf 131954482855966) (lf 10403111059) (lf 10403111059)) (node (lf 106115557187741) (lf 7822320292945868685340) (lf 106115557187741) (lf 106115557187741)) (node (lf 105784551419033653416149022) (lf 17181892736) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 140204578824415) (lf 122060555403356) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 2080595991) (lf 1135012668542779456) (lf 2080595991) (lf 2080595991)) (node (lf 125907840344261) (lf 1080989266169593896) (lf 125907840344261) (lf 125907840344261)) (node (lf 6912794663) (lf 8781280757807751200776) (lf 6912794663) (lf 6912794663)) (node (lf 3293453) (lf 8191345268403510935620) (lf 3293453) (lf 3293453))) (node (node (lf 11745419427) (lf 837755302262030364) (lf 11745419427) (lf 11745419427)) (node (lf 7449731087) (lf 9150593962542034059310) (lf 7449731087) (lf 7449731087)) (node (lf 140203907735727) (lf 9395814412) (lf 140203907735727) (lf 140203907735727)) (lf 3162443)))) (node (node (node (node (lf 1138821) (lf 3195229) (lf 1138821) (lf 1138821)) (node (lf 101166412497032) (lf 954855489643642920) (lf 101166412497032) (lf 101166412497032)) (node (lf 14698569875) (lf 9150593976835685220424) (lf 14698569875) (lf 14698569875)) (node (lf 2007267) (lf 8781496932788888633356) (lf 2007267) (lf 2007267))) (node (node (lf 6198790635083801870468) (lf 136349106659448) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3825639465) (lf 1135043455203901560) (lf 3825639465) (lf 3825639465)) (node (lf 16846135515) (lf 1071933684510515212) (lf 16846135515) (lf 16846135515)) (node (lf 16846250171) (lf 90170288537626) (lf 16846250171) (lf 16846250171))) (node (node (lf 3825410057) (lf 13423370312) (lf 3825410057) (lf 3825410057)) (node (lf 4228341791) (lf 1080990364875931676) (lf 4228341791) (lf 4228341791)) (node (lf 6510338129) (lf 1112496872717058108) (lf 6510338129) (lf 6510338129)) (node (lf 14167680481138641207360) (lf 8707745992987516633114) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 6509813785) (lf 1135023667417153620) (lf 6509813785) (lf 6509813785)) (node (lf 4899528713) (lf 138550948364346) (lf 4899528713) (lf 4899528713)) (node (lf 1621361843262521384) (lf 693629114103578632) (lf 1621361843262521384) (lf 1621361843262521384)) (node (lf 3293473) (lf 1062970465587003472) (lf 3293473) (lf 3293473)))) (node (node (node (lf 872488965) (lf 3244399) (lf 872488965) (lf 872488965)) (node (lf 104465350049934) (lf 16644178040) (lf 104465350049934) (lf 104465350049934)) (node (lf 134705007206597) (lf 9298185957018279116896) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121131093) (lf 1071933684510752780) (lf 8121131093) (lf 8121131093))) (node (node (lf 918813498284261508) (lf 756690508633669660) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16711622825) (lf 8264852999531353325596) (lf 16711622825) (lf 16711622825)) (node (lf 12839492374438441861204) (lf 1062947927880466446) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224768221) (lf 130852890460196) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 120407194820755) (lf 1116999921649516590) (lf 120407194820755) (lf 120407194820755)) (node (lf 8657575999) (lf 136350046027806) (lf 8657575999) (lf 8657575999)) (node (lf 15772442787) (lf 12013142086) (lf 15772442787) (lf 15772442787)) (node (lf 141303956250849) (lf 8117450188125295378468) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 1351717) (lf 1135030264486920288) (lf 1351717) (lf 1351717)) (node (lf 1679499) (lf 117661971955796) (lf 1679499) (lf 1679499)) (node (lf 68726792478821) (lf 8191237149027105013768) (lf 68726792478821) (lf 68726792478821)) (lf 3375413))) (node (node (node (lf 4764803079) (lf 3187075) (lf 4764803079) (lf 4764803079)) (node (lf 1532083) (lf 1008911879311720512) (lf 1532083) (lf 1532083)) (node (lf 15101255881) (lf 1112466082901360648) (lf 15101255881) (lf 15101255881)) (node (lf 16443416757) (lf 129751902421006) (lf 16443416757) (lf 16443416757))) (node (node (lf 7600842263877932630150) (lf 131954482839580) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 35738222026805) (lf 105563585773596) (lf 35738222026805) (lf 35738222026805)) (node (lf 9298167940976811344028) (lf 1466448) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9445872513900345000124) (lf 140750642741316) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 51131384569869) (lf 1026927929907249210) (lf 51131384569869) (lf 51131384569869)) (node (lf 565315) (lf 1080969474959999016) (lf 565315) (lf 565315)) (node (lf 134705543946405) (lf 135805524607056) (lf 134705543946405) (lf 134705543946405)) (node (lf 3514795) (lf 990895278289109052) (lf 3514795) (lf 3514795))) (node (node (lf 8412526037914533249156) (lf 1135043458626453624) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15906480269) (lf 126459138850916) (lf 15906480269) (lf 15906480269)) (node (lf 1135039063399416012) (lf 78074720927756) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3350935))) (node (node (node (lf 9740205152082650513412) (lf 92368641548328) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1515699) (lf 1144030863249358932) (lf 1515699) (lf 1515699)) (node (lf 1117015867253227720) (lf 1112467182681440268) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 1153058410315284664) (lf 882783597659455502) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1237015) (lf 878307491728326696) (lf 1237015) (lf 1237015)) (node (lf 139100906021021) (lf 1080973872201269276) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202833862863) (lf 98416626106394) (lf 140202833862863) (lf 140202833862863)) (node (lf 9445881521099733975230) (lf 129757271130206) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 4228112399) (lf 954873085252239432) (lf 4228112399) (lf 4228112399)) (node (lf 7822338331541218279556) (lf 1117024660258488360) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135255434215590) (lf 639585918575034376) (lf 135255434215590) (lf 135255434215590)) (node (lf 3244303) (lf 120952453726278) (lf 3244303) (lf 3244303))) (node (node (lf 15503515783) (lf 1008892088102420508) (lf 15503515783) (lf 15503515783)) (node (lf 53331750412361) (lf 1080987068354265146) (lf 53331750412361) (lf 53331750412361)) (node (lf 9372026984762366017742) (lf 129751768203276) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3211601)))) (node (node (node (node (lf 1138823) (lf 3162463) (lf 1138823) (lf 1138823)) (node (lf 163834346553390) (lf 1134999474738790440) (lf 163834346553390) (lf 163834346553390)) (node (lf 64327672045637) (lf 1080989268317077576) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023651) (lf 8707745985290935238668) (lf 2023651) (lf 2023651))) (node (node (lf 7379454317793767399558) (lf 878294296514854936) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 4362543129) (lf 92369177608216) (lf 4362543129) (lf 4362543129)) (node (lf 14967070875) (lf 1153019920293822476) (lf 14967070875) (lf 14967070875)) (node (lf 70926889607229) (lf 120956614574106) (lf 70926889607229) (lf 70926889607229))) (node (node (lf 101165338640520) (lf 15302418532) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953575611) (lf 1144046257217454108) (lf 12953575611) (lf 12953575611)) (node (lf 8657838173) (lf 107756837699635) (lf 8657838173) (lf 8657838173)) (node (lf 141304358969585) (lf 999883785980395546) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 6510092317) (lf 1035945575126450262) (lf 6510092317) (lf 6510092317)) (node (lf 5436416009) (lf 16107700288) (lf 5436416009) (lf 5436416009)) (node (lf 8255283307) (lf 738665111048454152) (lf 8255283307) (lf 8255283307)) (node (lf 3309861) (lf 1071978764487606352) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630618117) (lf 3359091) (lf 4630618117) (lf 4630618117)) (node (lf 4362461225) (lf 837768496401563700) (lf 4362461225) (lf 4362461225)) (node (lf 52232641372183) (lf 9298276029010826690656) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566517) (lf 9445723834631716569100) (lf 8389566517) (lf 8389566517))) (node (node (lf 1215997190170861574) (lf 878300893853155356) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 4094124059) (lf 92369446043676) (lf 4094124059) (lf 4094124059)) (node (lf 12839492374438441811996) (lf 12013830180) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139105067049149) (lf 12617121852) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8043618171440365453450) (lf 900827139937992756) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 532537) (lf 102265856147496) (lf 532537) (lf 532537)) (node (lf 7852630117) (lf 122057803939910) (lf 7852630117) (lf 7852630117)) (node (lf 9482770506747171700960) (lf 990882084149575716) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 10773348927598900822020) (lf 1117018065000661092) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1695883) (lf 138552693194836) (lf 1695883) (lf 1695883)) (node (lf 1639378441399517284) (lf 990866690986786824) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3359031))) (node (node (node (lf 4764917767) (lf 3416479) (lf 4764917767) (lf 4764917767)) (node (lf 93091568025198314593337380) (lf 1144019868133081152) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430052505) (lf 9127780360) (lf 14430052505) (lf 14430052505)) (node (lf 974951) (lf 7231817309306648477710) (lf 974951) (lf 974951))) (node (node (lf 79724123619464) (lf 1144021518205829148) (lf 79724123619464) (lf 79724123619464)) (node (lf 68723570860085) (lf 16107405340) (lf 68723570860085) (lf 68723570860085)) (node (lf 1826911) (lf 14765416540) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 15838576710) (lf 2089087) (lf 2089087))) (node (node (lf 121508719730829) (lf 963877535526600768) (lf 121508719730829) (lf 121508719730829)) (node (lf 1728707) (lf 9150485872852442087464) (lf 1728707) (lf 1728707)) (node (lf 1099004218327990436) (lf 1112511168515915868) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3211529) (lf 999906875724578884) (lf 3211529) (lf 3211529))) (node (node (lf 2751782947) (lf 1144052856904466556) (lf 2751782947) (lf 2751782947)) (node (lf 6376005711) (lf 16644964472) (lf 6376005711) (lf 6376005711)) (node (lf 13503584176538450182222) (lf 8190993956846249820172) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3227973))) (node (node (node (lf 92918464454791) (lf 107214464483380) (lf 92918464454791) (lf 92918464454791)) (node (lf 2023609) (lf 1026943870007279712) (lf 2023609) (lf 2023609)) (node (lf 1117015867253129368) (lf 846775145632071692) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8389615707) (lf 990869989521670158) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838725143) (lf 1008913530189774888) (lf 5838725143) (lf 5838725143)) (node (lf 139100905971869) (lf 1080980469271134236) (lf 139100905971869) (lf 139100905971869)) (node (lf 140202699579551) (lf 846775147242684452) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023841401) (lf 738675006653104154) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 87421577519247) (lf 1035937878545055816) (lf 87421577519247) (lf 87421577519247)) (node (lf 56630687899719) (lf 109962840309806) (lf 56630687899719) (lf 56630687899719)) (node (lf 6913040457) (lf 90169080578056) (lf 6913040457) (lf 6913040457)) (node (lf 3375385) (lf 140746078945350) (lf 3375385) (lf 3375385))) (node (node (lf 335911) (lf 1116978479159509020) (lf 335911) (lf 335911)) (node (lf 184724396580942) (lf 1080987068756918336) (lf 184724396580942) (lf 184724396580942)) (node (lf 9372026984762097385646) (lf 693631313126834188) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3342673))))))
set_option maxRecDepth 524288 in
private def p32752 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16f41f190ed1ce60cec1f183df1d0220b441c88191052216443783db074e148438986df21b643e473f50db8926436a876d0ed07523b7c2de882d1072206441488590dfa0f6c87990fb1b5a0d3c87b50fb8146018c06e80d4a1ef028c3d783db074e0cec122822501b2037429090f71b7e43e60aa84baa1ef14841ef8dc121eb148c5ce50f387523b7c2de882910b21fdc29090f1873e1002877c209049143b61f18e4f07523b7c2de882910b21ebc1ed80a521de018c87680daa17700dc85d50ef814a03a406c90ed844a43ae1a18244a1d338ac3b490e782a202ba872c3a90b7a3e22303c5e50c0d438e01b80aca1c3100486fc24921bb42ac3fe50db8a46141a85dc3a92175436633486650a15435e1fb83a50a1a136426b90cd0836422286ac6690cca1402869c2830c5a15d2868c0ab0ece1da442b88590f0e1d7c093800700ed3eb62908fac84bb09740eb50cf806e01da866d0cd0a3a0f341ee8edaa19b0f7476550cb9c3243260578767218f215c862c78721870afc09450c18dd6141a361c04701391ae635c86c30c6142fe11b8600a17b080c8025091904e20bc42b88210f0e1dbc84850bba16202b285cc6a902ae42de2de8fc7015d206e4ee881aa16b0ec41db90b384b6096401950b19f8e16f2857c60504122d72856c113034202740fd8248a15720843d95089807e422281ac02700320f5c05d50258a3a10024eec821105d14261e880ba8a0b14241dd850493ab0ef41e285028bcb17b42f283ca9363199419590348def199437b4973808e0e841bd496f856e0852136c255055609b24b5c9d512d625bc37f897292d71c1c38689dc92c306b47e2489992d6258481289b0912f226444b47f38fe60eb2854c7dd0fed429e3b887d70ffd42964248760a147408c43a50a18eea427e42c8828a13b192433b509b864a1c9c1a8509988b6142a84bc27b06a10b1612781230589220612782c490cf039444040df811e037a432c86710c925ae4b0896aa12b0a241a85093a10e02b2848c0ab0006049a847c7750fbb21643ee508da02a0daa845cfcb0ecd42260558369210f1dc43eb87e4a10b1fa44248776a107207c42b87f4a1030fa402e80af1f9a03023e4c8670f9141fe1968236a0fb053474c507b83da15da839c32120e541e63c18874a0ef37b40a28e988eab1d543dc8260a0eb03fc2028442a0e707a411b502f8cc640ba838c5c90c1541be2158630a0db198c15b902ea0d70cbc2fd504d8c9a4132834c28704f2085233bc663056e19da833c6630ced4196157905b864a0d2a404d05b1011414e014801703aa09ba3dec32b20a51d663ac87bc84c3093413050638cca1a24379506190be2002827d04f0231417e12a82fb054e1944136505d8cce40e2469c58511a5416e433884aa0b31014212489991321c344405057814a028c072887aa0ab09ec11b5053814e095c34a82d2909f214442750518c9a1b5a827c75710a509c612a82708597095c165504d8b921b524dad0371099258682689b50e1a2582826c70b0e2225ba0c8c331031506360c6828903211b4e32685c90ab21894369504b8ca21b5a3c1c783014e028c8254783814e028c3c19026a0971e0c74f50498a621562165c31f0595411e1538657208b095413650438cc6191c81c827b0ced4106331864b055a19da81fc32506a120fe42f87808eb71d6c41f8610a07b40843bf503ba06e1e0281cc5310aed40de42f87b8a06b1a5437b47bf8eb61efc13a5033813a01c46c1838f1b0940c60fa85eb0af140be3228676a05b1a24318502b8caa09ba814c38d18d1409e0a98de68f0705140a48df28eaf1d5c3c149d984ae199434a863084d70954135426f84aa09ba4eac9d513b21c0c4b550258e1e2752811c0a501460392810c867101108f634486f4847708ec143823ca03f06c40fc46dd893204ea134c25504d11b6636e86150db1313e312855a8ac7095c165455d8cce07c429a857486a7157430b8562869f0d4c13c834e98133024627870318a140763298558a0372e743838bd4904b0ad410a47538ea6209280cc0a307ae012405b50179ff23fec80ac82b202721243ef5011855e0854807c2870695111633084449f6f012c7db500d8146012c1e880b6a017096c0838fbc842f07b42bc4213842609ec10b5009814a035a803c1f50a6215d2802c03d015a400e12190018ed221643d74fff872e3f8a7fec8570f453fee1ab854100760daa3a8c0ad0ed61d443ef836a9ff315042dd4ff78eda3fd641c88189fe70d5c2a4804106d51ea63a987a89fe316ac1e547e390421f8a7f7c7e30f3f20843cf4fed893618c27f5c8590f493fa611780c29f933f243d24fe7893e0f2a7e2c03d1f8a02b27f2c04104020e447f1c05700ed3f862d2822d04393f7e02082030a8e06f27eec2b504213f6e15883509fb31104308880b1faf217c42047e790ae1f9a7eac5a10b751ede13a87b710ce1efa7e9c7a310ae1d9a7e8c05d01851c6e19886890e353f3e06183a904393f363b3877390ae1dca7e5c8570f0d3f2642c87749f8f20bc410876e9f8b06f43b5879d90921e727e1c5430b753f06257863d0d5d3efe20284408e37199427d871b0ded3ef633381ed05253eee1fa80da9f7307140e680329f6f0f441bc457b83ea15ea7dacc4b0b022dda7d9c57f184d3ec6226810509012a9614a829f1549) (ReplayFast.packedGroup 6 0x40e41cf90171eba0de4228837ca2530f6c88383e1076644a47c7911f1f2144a61d983e107b61aa47c28f87223f1bac87f50cba196447a891c0630086037404d51218a52136288fc3df1db91e663eb8798a1970fdc1ea83e107c61c4c34e83db0926432c7418e850d463a1c29284cd90de1bac26c84d30a02056c086818b06461332865c3e107ee1c4c34e83a7219605b40c48183223e1a8c7908521028e44143c988590f12430a88fc3d501460f6c77090f51dc5446686b83caa1eb124c29286eb09a61404334840d08a610cc3a1834904ee435c1e583610c62158c34d50d78b6616c431850cba196148437e834f067643d2865c3db219621bc77150cb87c23b821fbc71307ee432c86b51078d461a947c150d79ef61aa47bb50cb8e260fdc88383db074e0f8c19c815121ce1dbc3b387691042215c42c87b30f0e1e4c1228225221e435c86590f302da060c882851d21863c72879c0a521e5443e74186a91cfd441e71586a91c4d435e1fb83d906c643343b490d710b205b43c991058672069286bc3f707b20d8c86687710fae1ffc200876910b21e4c3b788210f660edc1ed833903520914124822500e2036c0319118a18b00fc1d4911f01591336229874287ef0f6c26683f721963dec7128f7921ce0ce41f6876f1cfa20843d9824504920894862900900c608246de50c59c4a439c3b7882107524312865c3db07c60f7c7408e291f120ce4873876f10421ecc1228249044a432c8048063220d432e1d483df1c52439c3b78821218b20bc2dd853b02a203a489c89f386ba011c1d0837887ef1334389869d07b6124c1fb8f7b1c4a1a8c87383391efe1dbc292882109b21ecc122822513e6443c052912893e70f6c07280e9014a018c89643f7899a0f6c1f183e1220a0fdc7418e2b1f1e0ce4873876910b21e4c86280e913e644dc29090c782da0692862ce2b07c63a0c389869d00c643121fbc3e3220a0f8424984cd0e261a741ed83a50d46432c4f98ddb1d0a3a1c19c90e70a4a21bc3b484d302da216420d8793034a10c41fb90891ce927ce88283e109261c4c34e83db014a431c19c90e70ede1da441088590f661e4c122822513e60362865c7130d460f84266869d07b603940748063218a431e2498e2f1c5a1494437883f09b1431619c80a5220a124c1ed90e70ede1da441088590f661e4c122822501b627ce0b68183034a058486b44cd87520f3426683e313e513361e683a9099a448c4f9cf7b1c4a44847ad44cda1963b6488283db074e0f842668e831c563e3c19c80af226e1d9c0b6818310ae431479044cd8e260ecc34e84cd13fa0f6c19c89f1069e1cf439384d713ee14041fb845113e513361e683a9099a376c8998e74899b13341f083b707b60ce489a913702da060c86383a914623fe4866513790de0d3c514513587b638b4057876f10421ecc1228225225320fc06c50cb879a432c8918f7b1c4a054489c512387be38a47c481512269432e1e683a9220a432c89b8f7aa1970394882912901d2018c1d983b70e261a741ed90cb1c560ce405790d70ede1da441088590f661e4c12281a5044a05b406d50cb87c203948829129079a448c89d816d0306431c1d490caa27744141ed886f06720d3c56b5129879a050c89491391ef60f7c7c45139875244d489bce2522663d6a89ac3a907be38a47af9133a23e02ba898d12f1efa0fac7bc512f87c20f7c7c55129828603940748063076e0f6c8948e2b067202bc3b788210f660914112912d81b620fe0c18160900320fc40051298286039407483cd2252448c266814300c60f341d4912d02da060c86390cba1963fe478750cb87520e9c7fc90caa25b0ecc1db83db10de141c06d8339069e44ae2f78b9ea2530f8471280af0672449e3b788210f6644961168244a2470ea47168f612243439c88fc76f104220bc7fc511d8de2141a88dc22b144544661d48d6b1b8642e46df51178dd617f288ac64f0c61444e34782cca2230d84318510f845639f2886c22b04891f4642c87d0a2170ac41a451099ffa209a883c2091b81431e41790c7104237fc3b780ae8e271c4c76c510582a237ba881c82d05d220e43e95101857e0ba2874c7d70ee11c4e38983e31c9d439621884d48e271c4c75e5091874e051484850b78a3a12ea389c3df07b61c4c8728339105220bc42c88210f5e1dbc1228225216e3704031900901ba439c71450b78e260f7c88090e48e27441c389479590721e52389c71302da060c19c90b72206051c8745103814a0f6c1d48f211b2e16f403180dd1052035c42c822521fb1ebc12250e9867202941ed83a9218e16f46e1806301ba035c86dc22521fa09143d1c7a310ae1eb285bc71302da42dc0a881471bfd42de1d490db1bfe42dc79050db8752436c863c3a7218e209a40bc859102d436e2de8ede8e270f8c1f083df07b60ea438990db1d0a3a0c7408e871ce621bc2de8e7f105a20e440c83a72209436e75e83e10e260f7c1ed83a9074e43a487d91071b86436c2de91031b7d441e1d48edf0b7a440619c9100a20b147487c51038a3a05544168ff50975440641488590f5e43ba87fc5270a0d43f61d48225057e087a87bc4930a0d43a605283db067243a442c87af048a0894879c0d901b643b603180e8a1d30ea441485bd21d1436e6e08dc51b8e21be24986eb0a4a141a389c3a91dbe)) (q (ReplayFast.packedGroup 6 0x544303478d8f521e323e3c2750fb21f1a6eec16b15ad1e2642c87889b9b37346fe81491c2937360a281531e1533e63af876990b21da2558c35f07952a761ae804d06f120e601b83889033258c4ba870512d91f8640c88390fc121be34986f690831aa42de483f806e0824417c0ad20020922415c03721a120a680082448fc71bb411a85fc8fa70c8c1a4827d031d1ee60a8814702aa380a3dac32120aa0d223d8c6250b6615dc30047a594be295c3828a5a8f0f147c25d42cf84ae0b3a3b8c27b04710e961d483a50fc51c4e19c8244899b1bbc28043f78fae1ed21c4c2091ffd0ba61fb83dd05d23afa175c8410c210ba61fb83e507ba3b9c1fb83dd05d20fa47468389099a1dc40c18f2906723e5c0aa82bf07ba0fa474683db05d64374389477187ba0ce47cb8771093e1e1c1a786d91f4a1a945d1478787ba0f9c7d183db223d1dc61ee8f29057e0ce40aa83dd1e520f6c1f48e8d21f61c4e6e6820907520e9c12487af10b21e243d283158256003411042eb8752089412287af1fd6087a174c4cd07120fdc1f483dd1ca21c4c1ee818305d2051c0aa8f2485d31c4c0c1816d06720f741d483a70f0e16f4414882d10b220e43c987af0fa620641748771097a0ce4175864305d20f741ed82450492068c11290dd062a44046cc4315852e0c540f0824d022a080413187b910be1f0413a82bf19f11e1e19c83a70d523c943b881290f0e215c3d683db048a0924112820921ba3722389c33907ce0fa41ee83db07520e9c41587b11d123a3c35485bd105a20e43e9881905d212ec286851f1d221bac283849f0e2520ae0aa8ee48f630ce405183e707ba0ea43d8849f105e20ac2de8829105a216441c87af0fa60ba415e8141004243d47dd482f86720f6c1d48f990d5216f4414882d10b220e43d787d3048a0ba411282bd01b600840a047b187b643ec19c83dd07521ec4415c3dd0d523b923d8c5bd105220b442c88390f5e1f4c3d882e88f670afc79647b186720afc8778d988ee30afc79246a380460752266c38907ee0f941ee83a9099a3e5471990b91f3913361c483f707d20f741d484cd1bba3a2485c8e8c899b0fdc1ee833907b61ecc1fb83dd07120ea4351816d03061dc435485bd105e20843b784cc8ee338c44158f248d470fdc1ee838906721dc4293834f0db22e8c35186a91f351dc61ee83e70ee20f6c879823510de0ce43d88167093e430441f486f82a2055471847b195ae2ac456e8349032e0ac454e477187523e6485c8e3687130fdc1f283dd1dce148c1c44713857e398a303c1471c010e261fb83e907ba0e2472887710c0e0f74774460789261c4c1ea834f07b60ea419c886f0b7a20a4416885910721ebc3e9860703060f743d84607a1ea141c05180db004a181c5cf486f87ba1a8c776471387d20f741d4871310de37747468e910d4642c4873471387ca0f741d48fa11f3a1a8c858871290df0f741ed8493067220fc3d9ce3521ce1dbc41087b3048a0894879816d030620ac794483f86720f741d4883f02da060c43786a30b7a20b4417883910421f4c3b790e71c023e9e0a3910090df38e44158f2c907f0ce41f383dd07b60ea48798507044a20fc35185bd1052216487e483f869e44ac7d3438987ee0f741c48ee89057051c1d390c887130fdc1f483dd071239441f283dd1dce0ea42de882d10721f4c1f383dd07b63bac43781830f631f7c19c87b08fbf051c74e47b185d20afc74e471387ca0f748738e32899b439c6f8438987ee0f9c1f483e507ba0f6c34e838907aa1c4c7458e8f09261332389c3890d3a0fdc389877187ca0f74773471387aa0f9c1ee83db0f623baa1c4c69d07ee0fa41f283dd07121dc47458ddd0926054426984310e2639da3b8c3f707121a741f383e507ba3b9c1ed849309b21ec43b88e368f63432c0c1886e8ee30f6c19c90e70ede20843d98245044a20fc879438987d20f741e683891bba1ec473b4389879a0f941ee83891c661ec47b34389879a0f9c1ee83db07520e9c1d283891c6e386c437816d030638040a3838f0a823fe4413882b10ae21243c387df024e000c1b54389879a0ecc1f383dd07b6430c375886f0a0205b40c1843b07ba0ea41d383a5218a3c4419c815121ce42443b787710ece16ec41087d710ae1ecc3f687870492049c2c0858d000e0e22861c3db074e0ce40a890e70ede1d9c41088570f661e1c122822521e605b40c190c31e5544b601f85410ea144a625c9119902e1fda1fbc3f71d79443e41488590fed43d61128244a1970294437818921e901ee1e690ca80f301ec00080788f63054438947618ec221243d8508d9ff2150484650cb86ba432c26950ff886e10bc86b50db8862134a865c437085e446280bc7450e7e0acc1a447e39ff2150441787e306cd2036428880c8f2f07a411c42cd84ae0b32389c0af0ede208441783a91ff10fde76c871307be432c1fb8f810d523e221fbc71307c6432c88783f707b6405c0b6818321fe3e0c79083390a3a055486d910521ba1e5c6e1910790421ecc87750ff8d523b6a86ec06301ba402280bc71307c6432c887910707ee028c1ed90fb2252405c7c18dc30672082481cc39f04924374812501787c20f6c3548f851f0e36fc37590171e3a127c87f501786720f847c286eb1a7a0f6c1d490db01b600940358527002a141c28283c50c02) (ReplayFast.packedGroup 6 0x483611982350525482e249852309a948260c381890525481e20d91718a2645c2902c4a30795480e1e5813f0d2e0b32900c16d01b547fe42d86aca3fb071c01951fb91021f3c30851f983620a4a8fbc173091e049a8fac52909a547ce2d2821ca3e30fd406a51ef80d201ac14951ed809a0ecc25184a122620df2785c1811e1547ae40287eea3d346f41e54425880a110421290611015479e29386f4a3cb008c0eb51e3a1ae3f9a8f0c7950ef1477e3b991daa3bb01140728098a3b70fb40bc80c0a3b3111c20c51d780ba0fa40b8814501823f3405551d58b3616ea8e9c5ab1fcf029c7f351d189b604fc8e7c329104547361028ffea397421c05542c185820b0c0ed51c987ae471e02480baa38b0fb40be80c4a387070c0194961840625828e0c3e70ad60e0a8dfc03f0a8e02b4843d08706d546f62d785ad0c6146ee01f822b23523f428dcc1d103aa154c82251b78046025a8dac5a521c643a43f951b38b122b328d8c35d079e0f2a8d7c5a507592a761e78a9ca35b00b40ea4a9d8aaa2a728d5c3e90ad608c4842c387210a3f4267cc20121c633e486751a98eea1da405651a7894218c2558c6cb0d763a3c5588630a347468c41c51a59fca468e67c90e2a34301342aa90caa33f0fd487d519d871e463a8cdc5e1106a20dc7f587e91fc246660048386a32f1b0431851958d8a174242fc76f0ece1ea43b9885ea32700f40d680b123233f4c7f0518f8a8e0daa8c6c1e50eea1da4057518b8ece02c28c4c04d0aaa0df28c3c32b0d2a1bea8c2c5310ae9460e38c86d6a2270f9c8895181875e0ef42ea517f844a090a8becfd3043945ee3ce876b016145e634e84bca0eb0fbc83a51778b5e16b48bac42d086a18c28b9c48b025545c624284b8a2df1f9487480aaa2db1f9c3ed516b8a8e0e741b551698fce0e1a8b3c3cf0aa21764327837ca2cb193c36b51638bb213441be5161801202fa8afc41101e945763758500a2b70a4c085c107021600ca8acc7730181455e0638fc9043945563cd81bca193012c1ea90c8a2a7194c21c5151835a08727f3c3f11fcd156e329855aa29f0e841bb514d8d4216f28a5c53b0379452611591490eea030a8a4cfeb0b4208ac1d680110439451e2d083aca1cf439c1b55145875e02d28a1c39106d145063e18826a27344e410e513f902a12e289ed0c3012d44ee3e188271ff144e63d587f2a26f0f4402580b4a26b122c09451338b7a0eac25d51318a9e155c318512f8c8e14c42ad512d801a06f288ecfcb09164474093512b883612e288ec00f0f85444e2b58386a203178441d87eaa1e700dc05550b187ea036283ac0511fd1415602880c2a0a708b45c14fbf845603127d9c69506560b327d8c22f1fa13a3600380c090e3166c11785e290bf030c004821c83cb08ac7e841df83ca077c12147b18456030a30ec61d0f611d4601f875090bb19a47d8485987ba42c242bc3dd20a902861ee80a090a30d5c8964849854e414a3f1c3f50fc5211e1f8911c908b198483a436986ae0da21b6c35706d90d9e1ab836686d70d5c1b544418cc21102421c6611f7d19c632d86708887198422146e58cba1b92371c65d0dc50e0e1ac8382870f0d641c348338afa3eca12fc24d04bd098e1268262870b0d641c2482384ae444a401ce8d0fb30f7489747cf8fb21f3a3c2c7d90f091f1642887c48f8321443e047d790a2200a3d5c7d70f551e863eb87a08f1f1f5c3c7477d8fae1df21d6c8590759004e42c80128f3721643cd480f9046203a402c82310090bae42f82ea9043217c42e47cb90be1f2a40fc82110e11f5641087d48e9f21243a747e990921fa23e1c8570f851d2e42b874a9027215c41947f190ae207a308c8470c211fbe42286108f8b210c3084491902612421d6c7f107591f0e3f783ac84eb1f1413a47c18f8609d23a6c7c104e9004e3a680128e9f1d3c009474b8e96004a860c357073a150401d90c09fa30fa47e850e5808e0de24b9c35d12e514260518508a0f7199c83d423d8cca08f2818c6672061419639390648dbb029c36e50078cce401a10bc667042d04f6053813c8273029c09c413f814e04fa0a0c0a702813fee1ce8ffa81a702940694fbb814a3eea06dc0a501b51bce33286f2954b0a8455242d384ae0b4a168c25705a11bee33286fa8deb199437a413b814e04ea20cc35f083102e605180b88177028c05d40b3814602ca1bbc35d06ed1be633286f881eb096c07a45778cce15da2bdc6670af515ce33385728aeb199c2ba45798cce15e229cc3610a710dd61ae837486fb0d741be437b86ba0dea1bcc35d06f106d612c81b481b3029406c40d5814a035205bc0a3016d02d605180b4889b19a422650d386ba439206bc3f501ad188e31190d2a1df1cac8364fb786ba3eda873c7dd0ebd439602683cd086e155c1be4e8f892e3a3a868c3cd21c920ee410883aa1970f34864c35d08620df2862c047079a0d7421883a106ed430e0328067052543061b59015a02a16ea85cc38d007e42441fe50b1806e42c23b2c7d70ec942c605090918fee1da4055505587260ff2050c39507f9027e04f801501413f5e32686d49f4b0d741e68431009a0dda792c5270e8d076e13a86111fae1f020e9c1db0036074a06bc0a500d608cc06b4f0b82fe0a4a747c4950c613a3689883e507ce3e7a701c81b0b7d37f60b389ec8c0f))) (q (q (ReplayFast.packedGroup 6 0xafc0a7812a8f230f540ad9332817f05c40d287930f221e243b980c5017e0e9c0038126a71305548825387841606c40e853858aa6153431845918cd641042ca859103f614ec0e953838a1e4e061ef83fea19b0ff48668400a54f0ecc953537f808e0dea9bec29b04c54dee12783170f8d4de60bc875ca4cf00ec3fb87f50ff21f743f390a524ce0daa9bbc3e107fd4b6e1f492daa6eb154c2a68e8ea6e721ac37252f187324bc498d537183aa074c0d982670c614dbe1eb80b8a6db0ce4124536b89160524093536980860f448a753678b862d2a9b2c5a107fe4d8e88785baa6c300ec1cd8368a6bf4374973d23b25b94b6e3f3877300ba4b6c060843b25cd4d761e983c50b8a136a9adc057070d4d663688160a6a74d4c77553578f6e30829aac0f308314d4e1ee8ee0a117422c05553518d8e174a955c1531fef3fdc057527d8926183e1e992aa88530f4c93e44238852183c211534f81fe210a9a6c29b0ce14d2e1e88376a54b056c9525349851a08529a3c08f056a047a9a2c52108014d0e025837ca683217423b407580ae0e4403a405580aa1efa99fc58b17414cf604880e8a6771fec1fd53398a5e076a99bc145259d4cd64ff89f993f2162c4f55333808602d2998c39b07f5479600a91e4a65f26d4131532d879a0df28b5c04122d54cae1f492daa6530e641fe4375879a0dd2532c57d14c92e5e31b8670971b13ec19886f8970f0f540af80ba970b44c416ec04d06f90b665c282d915a60b5c56b42d9970a0b6416e8b868ebb01443ae8076970b2b545c282e317192e2e9948ba317160b5c5cb5329a6522e3416f8b86a6530b6c1728b84a64f0dac85483faa64b00fc056532387c6030a990c03b00723402982d303260a36ca98fc6c909ad4c763b487f707f94c6e2a0931987320daa98bc60325791e763ce878aa39700fc8e55315821200ca989c3c507764c4633386650c014c3e32b826ea61b014405f4869904221a2985c7590c214c262708842a60f0f8c0624b598a862d62063c05d07d2031a982c39d072e3d6a981c39907260e7c6d8530187c60ff2978d0a907f94bb697892eca5ff08241018da4a5fb0f141d986030ba14bee3ac8862962f161458b52f98f92216a97bc03f21260da297ac3dd07f94bce33386650bed1d461ab8750a4df091417490ab24dd4bc69788b770b1a3122978c58f0b122dba977d0c301394bb65ae8c1f0b16309a975c59b07c21f0a974c4010b760e2c29d837aa5cf05b42814ff79fee12e2972c48507be0eb226ec05d070d135e26b83b309b9458611582450f5e1eb47f5877322c248d2971c145015d4b860338236a5bf00fc94e4fdd8132026c0f48fdca5bb026404d81e924294b6e02e83848fc31f8425e52d9a14e0ffa96bc38d250d4b562d08220a5a7015c1c252d1a1520da2967c03f01554516021914521b940ee1fa90dc8bd7098c81d81188bb741040e845d38ba60ed42ed457b8bd615ea966c1e904214b2e24f813c83df00cc85981ef05251a2e345868d07950c7618e86e2a593005401181d8a58f08b410f52c5871a0fea961c35d079a0f2a936c03d0a8649b2960c6851101309631e84b50d5d308631e829f05ca098260ec5e50de92d7e17f826c96b730745af8b5b0afa2d6260ecc210b16161460e4c21984a1604610508387be0fe484184eca57f0f8c1fe928d01854af62d585d6a5771a2437b52b989264ade1f883caa56b0f841fe52b3a51a3f42958c50f07f14abe02b92ad22251fae3a987eaa55b49dc05052ab8a5249f2954c5990d3a175a4eac9d50a020cc437a51d1a3a204ea953c3c50ba94a9624c84d4a5470f1426a52a1885610cc8de529f806e4a760a980aaa5370af494cc499027d45762258110a2b30fc48ae475da2b21d7294bc14d091612e294ac3c50ba14a4e2d785ad086e4a462178630a51f45643fa528d8efa1ffa88ed11d0fe94a2e3e187f4a51305c406052878a3a0fea942c5a10a8616ec0de87a18f4220c2941c039239a215c940c7650ffd49fe3758504a4cf499c1c3527d8d8a134a93dc7690fee215a93cd1770ba949de3f487f8a4eb446425f527387e6140a938d10f10ad49be3fe83fca4db16ec7e380aca4d7429c056526989160eb2933c5811ffd499612180c524c71dcc3d652618a4a136292fc00924693fbe0d680410a8e3f7c7f7836a8f4f1e9c3ce8fdea11b0d5c846525d8042027292dc49f032549662d585fc837b06b40de5257837a002403b50c18b424302900c2252401495634e85d8a4a71a3c16752519fde06f2927c3e7235d49363b28076a497061c06a52498a6218c2923c49d0936488a8a0c5a1228216ea922c1ef0369490e02e83e9018149063ee8ffaa3ff1d6c8ff523fa08211ea91ec28d032548ee87d832d21b948e61f9818921f548de11780c4a46b168410e51cf827e473c09d4fe987de3fa2919c603069d48c61ea815b016948be3f09170a45b1a8428f84bea4570a3411c432b8d2a0cac37a4a8194c229e41bf8a80a4530fcc0c190faa44f128c2509222a44b16c48ba52238a96154431852218eba1f9c889521fa2e2476c3be881ca43b178441d877aa43715248ea52198a46134a90bc48309714816023835d079e43941bb854b22ee48148ba5215823a046c149513f891647dc2898fcb227d484e2a991bca4230fac3e14ff98b423fe2907c4190c61) (ReplayFast.packedGroup 6 0x50240a054838732520aa51c9dd1ff1527e245949ea28b4514a50c39919ad524e11685e2a207440c2de45c1a9261702a4fc14909714e9e1ea93a6a93b08d40c48fbaa92b1684a4a549b868614640d2531f82ba14a498f54998a460f54249815f09a9447688e939ca92b5254a44549787aa056c24c84daa92b44248a8478d828e0afc963878d28c5524ea488248a25b44b49b55491a13e1ebaa47c339028e0afc122821f0f5952363e5874ca917126409e54898a9216eaa43c22d0bc145161c5948707b60fcc1cc9483290a03748a28357071e3dec7bc85412282123c2428f1b02b63dda09ac329026a063aa43c38b0732520c9af9485871e0e746de5483871e38929afc06301ba010c9af548186860922367d47f09aa1b3c747547f89b2135c2198e8ea8fb02940318045216551ee0a281531d3d47f60e791fca35b00648d6547984aa09640ec524b80d2492aa3bc3b3078a175a9aec3d30ba64d742ec547582a23b02a39c3e107ba3712a38c3dd07be3702a37d26b07f94a5627d84ff08f549462a381ad24a147ce0d691f2a2e3054c8b84faf87a63ebc36292950c1d2a6e1d78a9aa8db0f74a35c05724cd51a624787c2a42312142d29210a8cf0f841ee8f84a8cb122c2428f26a8c7123c0b98128a8c3095412b8308a8bf096c12b813ea6a70f849a94fad8a2e3eb2a2ec38d07f9516e1c692f4a8b31484764545789ae515624c8160a8a717f436f84f0a813008406a517b807e45ec7ef51a78946469a98cc6d107a600fca02841b21260db266eccdd19aa14ec01f93250ed6404c98c4cdd99ba00fca048cc2a703145c9c0545186d23f4e854840099bb33741e986d10bb216641278251007e3f4c0564cdd99ba3352a27c3b3289b0f142ec4cdd99ba093c12892df0ede1da43d487f7273a0ea4110544b8ca24112a24c7ab0ffd511e96c80aaa88b007401881d0a8870fcc06d544184ca074aa1fc3af077a1762135c65504d550f630a86250abd50ee334810d052550e6181813106150d36153834ca86f054c66e54358a8e5052a19c64d0abd50c63708a94a85f1fdc3b492dea85b0dac85492b0a8574b7ca14d0a72739509e0a991caa4a3010492845eb853217aa9bcc3ed26f14b5e1ee92d6a55f0e7c957513f829244faa12c2b725994676020919ca8470f5c05b53d785364f5a9c3c045270d13761f484dca7870c649e1537d8c724df2960c3192581476624d91d8a02b40541b5542187e6062419780daa7530f549d4541f85f2411a9eac2fb27a94d2e025934aa6870f449a1530f85564c3a5afc65116bd2a6e1de85d694bf2a6452f870d15355076a0e83fc91170f4c4455409815a1dbc3ea94089fa73f4c110541da1520daaa0dc53b0bb150661538350a82f1b44a02541587320dac85492b4a8270e6495a5411895216e2277c48509dd1d3e3a78776a2e719542ac425384a6093c8b9506ba0d617daa07c39927e142261ab9088a81b147425c450980961422a04c24f049a0544a04540b892e488aa04c33905cd501e1ee839526b548662499218a80b12640ae84daa80700241c251ab80ba46aaa00d39d25cf429c9d7514580c6010c05a9145075e4b9a9ffc7f50ee61fdc7f5822b27fb497c3d853fba28e1fda260c4c107954ac61ef92b0a7f301448ed524d890a12ea357c75b10b61aba888c35f22213fee1ce8209249a3fea8ffc67d23fd495625d859924a94fde29d9364a50b00e494251df815a477c3b353f586b212141f287c2a7e713ec37b5285840a4a129f8c51708014fbe8ef87f4a67712e41ef8ff5267546261e79188a54b0f549525251a4a20daa9f6c22b07c60ff495f87f700123fac91a53eb809610c49a553e987c64a1a9f3c3ed01813f3e1158fcea49b49343f253e58726444a9f1c397222517fe1f885728bf317fc1de85f8a7c30f5c05d53df8896140a1b9c3730ab20f4c21c4dcd8d021aba3dcc7b91b994f7632b826c9093195c42453db854a2e5a446c0a3014a039444653d9864e08da9ebc63904bd4f56153865104d54d3631c934ca7a71a0444053d1865e1be29e7c67b0dc94f3619382d2a7970c9c2fe421f9ffa3f2c10f821b0756003409553c9904221329e3c4db0a76106c1b653c58d9213629e1c6850dc94ef61548655039609ba093c53b2395016e9de812680b3016402d87c0869b0c8c1a653c1855a41129dfc2ad0c9609aa9dec3a701814eee88785bc91171b442eb488991162224019505b85661c8c82d52dd865a4b729dcc6df08761402800c249200202ba9dbc6470ced053e24582bf029e1e3496353b5856a0a4a9d9c85725b61fd29d8c0c524c7498c12252b384564aca9d7c153015d4eb60228265041a0742959d2b310ad4eae121829d04894ea60af91c6a74f056c05d53a5835a3f829cfc03d0159433e1f180510412433a076c6cf0c61015607680f9024d014e0298054a0eb41d4117939ea74708ac9d0c7b1273f498c121539d8a3a0ffa9cdc049016d4e661e18600a58f1694963539780ae0e5403b80a0a72b08ac1214269855609a29c9c48b029d446688c84baa7230f0c019528ba5160fe20bac05902ea03025fdc70917f51a8e00a86a2a39b00e48e6510187ce44049ad538f8bc24e363d5883ca71714c42b95221873e0f8c02883fd00ef4a0403b50cf873e0ff494090ce9fff015c1cb92211ffd400e80180ae829f)) (q (ReplayFast.packedGroup 6 0x53ae24c815d09b153a61f0946ea49b144c92654e7861a076aa34c3e528d1537e1048ffea117051484594dea9cb151c4b054e3868606a2a69c361036600ca161c2c30f86534a93fc52724fd528e13282928f8700fc05694a30edd168e1c78f7c891b168c24687c2a9c312640a054df828a47daa69cee90732534a2b0c64d0ac1533e1f094cea9bb0a9c14954db8fee4ca2a69c2c310a2534aa6cc3dd29af00fc05690a72651534ea6982c2a9ab058c56c54d39dbe00fc935d26b25e953461f59468a99f166c2f054cd86a62a2a9fdc3df27f5532e33486650a0952f67d487f6a97708b42d281ad227152ae82f81d68b2715ac2c9546d890a4fee9fd92b0a6c34fec1fe526786ae451a920d3dd208a194426b50c186420d2a1d2c32104710b0e16183a521811e4e10281bc84bb06ac12e4765828e52ac3c987890ec943066c390c11dd145162cd83e70f853f6620f841d1fb144ee39e834e9fe70d5c2d0913a9ac70c9437c43a5858645141d28d629fcb1fdc8124fa9890a451a7c4c1470ecb0afca3143a5874a49043b28f89296a3ea405090251e7d3ea61d292410eca3ea47c4d4bb24cd1d9692083a50eca52d47c480a127e20ff4200852107aa3d041748f4702be3fca7c4d46d0ecb49041d28f890fca1d947f24f89a9763e227f9c6c91b493e269b0841b27e23fcc1fe8f8929320ba2a5dc7f70fba45ac75a4fe59d6a3f9476f5489836614e2a36cfa90749490692090c107493fce1ee8ff28b7b16842de5261845a523a920c3a5248249829afc44722b149869309267a04a02847c15261a8da3b7a920c3a524824ea417483fca4834ea476291078672441c3fe4da5892649821d2c3a51b4a52d4a5883fd07ba36726d2cda52152370a8f5c40523d6416243fc7f70fba21fa846c59b0b790e966c6924107fa1004812850d1b120ea49d48ff9211a0e94413800508363ff496a92a51b020afc6be5241a9623632899c6a902aa44ca91cc6ef0d3548ae19c9124a2d310140ed4ff380ae32527d4d2410fed358e1618df7218252e46b54c95a4ce0282443c20914210b0e8a282c3192a323c6ab88871f523562443c8871aad32561619145192a33ac443828f051608e46b14f258c0a296264ac2c3192a52e464547d9a42a025a161d1450fb23c941614fa9845a4052792d4bd1ac7037486e83af008602da161c2c31be11f6677482c3a28a52ec3ec82c2948b0a2491549e59ffa48d2447c0f50c561562443d4bd20752216077803290e7095412c81d68fb31f641ed94bd21b91f663ec80dd0086223c1fe87fd215607ec8bf90dc8fb3221402180dd00c6025c43983db07ba0f7c3ec923b1a7e035c90a4873a246018c06e8043012e11c4442920710e60fd43028a830a2e14747c091691f5521ce891806301ba010c04b847102360d8c91d90dd10e60d4c6b1488587e622147d48095240e27941d483dd110e3c9481287f7213e522475648878086037403194cd110d27961f990dd03d207ec11280dd249648e4021806306c60ff43fb87fd0fba42ac3a98ff3048e0d0c05b90b50526221c15483530a820d9c2cb8a4513ca4f6c4da937ca40f010c06e8d109f530fcc86e80dd249648e4021806306c6025c2388d1110e60d4c6b183dd1e4a147453f85491d593c96a5a8f3e9ac70ff43fb87dd1fe63ac42a0851d14fd21ce03194cb050608cc30288729a230f5405b42c3a976451416148958286481a161c2c300862252672c6eb1e49225680987f907fa40941ee82e9170e3e0a161c2c301ba010c87d888f875e02da161c2c31dbd221e06e83f32472492ca63487f8082463a161c2c30c0a010c06e8a6710fe221c10b8a8d0ad63bea443ca6700c6025c2388a830a2e3bda43fc0630086029406e889521660d8c1f99239249643744398353151621fc0f48211056e085c548857d151921fe1b183531516025c50e847510f3162c5484873a98e025ca658a1d08ea07d43a6ca910b0a2a32161d03b044a0fd491d80dd01ae010c03180a51a220b0c43c81fb10ae17ae3fe90ab04850b0e1fa88852076089491d80dd01ae010c031806f06c602940db94cb041a0254161817f1e160954317861b0c5a42cc6b1844d0ab2223c43f888710e6151421f85ea858705b40c780f70586000c75188570fee1e249b580b3016e050c1ea91f71f510b0e1b5836903f6215c3fe90ab048e0cd405980b702860f5475188570ffa42ac9d587f50fce1fdc3c4853d0c820f746728ce91dee3bc43a69463083a0b0c1754d1187ea48ec06e80d700c6492c68848858086037403180a526be22148594d1186c6533c8548eb490f3025c90a90b31a22080c43c54cf8086532ca6394cda16a4e6aa65c097242a095412c861b0c5a15640eb50a990ae42a48ce54c980020e12a62c56b290d1d36a62874d00c20e1aa63c20d04160a4aa5dd4bb1bed53162b785810e9a0cd41234227844e08a43a654c3901e210a8b4c56b07ba215c97887f5000245a2a60c09108f552fe2b58c22826b041c09a54bd844a4052a55c173295552ee6f794b9a962215a884c5a122a140562a085a12212001480a54b79076521aa5ac54100824bc41d49014a96726d49a651099ff2442491a54b1a21e3fe2a57c3270471521e2d29486a95b00b40e854ab828e4412a54c3430e2d45168a294a787320e3c69c54a593ba3f52a04c3f30306) (q (ReplayFast.packedGroup 6 0x133c06680cf03062e745be83cb0a42145c11685c70b5617147d740fd80ee31ea044c0a510cd01de03b820f011203f41b48ccb05060a0411b8ca5045632fc02180a304b2095480c81d100fe024ca50893121650da603b820f011203f41b4862c8c5f1dcc3fa93288c5b34046828cab071a017463143698086331207ec04306d10226107804301fa092c1418281046e01dc10780fd195e028c13b8a4b069218b4115862f16fa243419c80891a320e345bf462f947a0ce48548d188c5b0a0413b80fd00ee083c6578a4b06920f5c31686290c3618bca8e8cad071a0ce402180a3016e2e6c48a808894970a0c1408237041e010c05182852846292c0c58ca504562434594808902e22dfc1c68cf2995f0a0c140828518aa32bc11b822b2aea32dc525818b165132de14082770692345419c8b7c98ab010c125c0dd284503f6107804300ee03f46998d210b420f741258caf06d3018c06e90b5016d092e0d6822b2aea01748ab40fd835a092c1ab804105864c8462a8d43196e01741c681e504561dd43bb87731fd61f7400987e90fea45441b4836b08124cac9f885a90b4e19043f780fd29854c86a5a9495071a08ac6584cff84565252631c22b257d083e65c807718c64c8410786db1a09083e03b8cb918c6080403b8277050632e4107902918cf0e8c5a14c63a052318c7f78c6699bf0ce448a4cd1850209dc12b825506020c243638350998b18b430d825904aa55fa65cc049050609dc12c8255042a074203bc28304ee096412a958307a2012c03b939b03a201fc10a4aa385060a0413b82852a91292e0ac925a81933f2488440778192560c027804b170e32fc5258cdf18ba3344100803907ba0e5403b92869497032428481592b060a0c140828500c6062c11b8cb9194a05c41158b288db708249cb40c9998a4034525833919fe0a0413b83492b06039c06486290c3609dc142825704aa14245c58b2b0db6133c5ce811f032e2a8a525ccff2a0929065208a4b05be2972ab9d09f1fa95416140827706920d7405186290c36095c12a900d0a122e2c04495052ae533fe14082770692561cac48c652afa33fc01c8201272e3462ac4d58300c634649598cacab0f55f4ac183392b0e56240318d05256632aaac4c3392afa0a0c13b820f18c608245a05587aafa0a0c13b821104062d02abec04b2af9561629d83a11f6d55fe2ac81d8996b0f7497a939d2afe32d2ac1c0a306ba012c85954e184ae096ca705581a28e1dd2abfc38d218a32ba92dc281050a095c12d813924b6517aabec25904aa15540ec557584ae096c0b6817102f233c4aba8d2ea05340a463383951a4140a61cd9028aaf71bac2938744aaf30d648a35409893e5022abbc0632aa955d624f8140aae30574ab85573aaaa4d2c03180e48113020404490b2aae31264a2f546182be1b44a304fc79f8e475288ec14922394bae00592eaaab70554aad5429a8524a7aab7c6550c61157687480ae842f085c9c5855d03a91e861dd84da837f1e840df556d87164faa8b6d16d27c5549e0799526a4830aac920444f8a0e113c285556b8306036aab4c04d219527561de8523088e2752939c49f030649caab3c0f323b112fe34e84beaa670f4ca9955658da24862a05c4952815558e218860ea7c7015c9f15561a4324764076555f807a02c43b789dd0a8647523c3ceed0d3a1e1aaaec49f030604ea7ffc039040a3ffaa7ec6a129f9556e35484bea2070afc0a39102a333194413848378b360f9c2f08835106e3fac3f491992469556680c8ed2aaaf46f4a8c41bd8a7606f29b1c5a10a864d8c1fc555586ba011c85955538a863cfaaa8c52107fd4e3e02383a12aa147ce2d2938f23e5444e97a92772225554690a80988b270e4c2c9554f921e06e448f552d82c254b2aa6c03d1d55443e88791d4aa970e641c78f3caa9333ac67382928b470e642d1554787320e3c76c554587320e3c7bd524b87e6492aaa1c36107620f0c2eb94330ba950d60209434aa834fd43fa93f097af2f5c5a4858517b150e6185943902c554fe334847aaa7b131c2ec54058da20f4ca02553b82d651d44f6520b87a6482aa02d40508c654caa17c5290d8a1d1296bd42f25ad51d60a99474aa73054c77755378202063aa9ac32905a554ce36894ea81db1afc0764fad8a3a3eb2a98c1451d3554be0a98ee4a5b34b64a96c56305b15166a2c8ebea5b32b4c09f8ad710460b94571501ba5b202b2613d01b17a104a66138c230b0a2d72092c125025200341d58220aa57054c7785529a4b604faa93c42b083153ee0e991ad29f53a360b88e8d26d554961778140a58b0f74962552388921062a90c52b1751547e1d383a9062954766588cb30c61546e1e284da9fa73f4c1b555198da20f4c2ec55178da24d72a8ac3250bf9544e1f9818301a954460a88d80aa1f054c6c4550d82a63ac2a6ec25529b9542e2939158aa130afc96a800d0249541e36f87a50e0e1c24542550589a21b6aa81c4a507955406350908ca9ff008c00d8098a9fb166c2dc44b7890a12daa7dc2f5027d53e67f5821ca9ef198c3328746a6370f8ca375093807e424c01f931a90bf217c05654f5a34e05029fec0ad0ede1d9c3d4877327f94b4696883fca3170afc10fc14b043e462aa79c4d320df10cc83754ef82a653baa78c14502e6526aa77c6a10f0d53b632e865f0bbd) (ReplayFast.packedGroup 6 0xf4c24986c524fa136420d81432111538e1ab92109fe302941fa8ff0a5471b1426b52758a3a49d49434fc79f8e02ba0e0c3b5254506ee0e080050375368610182091b41031e0638fc90435313e30a8c4e836b14cc0da54e18c561894252479380721e4a29bc031036a18ac31285372a052dbea708b6f0afa2dcaa70c58b0b0a31127fdc05100763fea880c5a5220147a61ae924723d14fa61f18d3b27d1530e2d583f1236152de28e90f0a95f17f42fb81f50aed46be8d787f6a94349dc980510fa21e4dda655d0d7195552562199218a00f027c04d806724291ace11a8fba8d631a0435692f911011836358860d0d65314e2fa900698170954154829297930c8c0c94bc38e32418a598c3bb077a1a6a597cb2f17862cc42758bd4965f2f2459784e116712f2627184e5179130266058c0918a630329f7d3ef27e152160739018a8d7476c9469380a8d303749994fe3807208047f1545f82a63b02605c6df1815300e3838c02a8870d74aa1540f86b251a2a04c3992909493e1ac924e90e30fbc4384cb5856632d2658c64319614ffe1eb8cf0a7fb1254a935371807e5532937c5b524dd480e05392028583093c160487390e64dc29f3c69107954f1624f818318fd3efea0787f50ee60f8c0bc8fbea10b017437583f10bfa17dc1128565210945161ac9144a5d33fdc3b78769083627743fb92e8a72f00040028fcea6430e6475f52bf87c215ac42b94b70ff94ab60cc8244a4b70b0c06e90189a771fdc69d87f4a46f0f8c43fc39910fe4ca2902c0410732151c7e94fe58ed23f928b7c0370db544062b5822d2201457e8358236a2af0d0c76451338a9e45d2893c3ef246d44861c8946aa23f0f8c9788001257d446e13c8236a1ff18ac07a50ed8bee08ea86dc56b0b360f9c2f050cd8bde42ee19786f4a16b0064010809aa053008c00d809a981730246058c538e0e314a605c6ff1815314e3868c5298071bfc3828c029f5f0abc8604e0f973e2f843818be286db00fc8b7836c9c13383c76985431c11383e2a085471c1d3a3606e87909acb1b1489047fb8a1e121425c8ff50ff64e0a6b0c44d08f5357629d93429a8f0fc430085fb0dd6182a6a1c22b27f934fe0b592ca9a771e243b98e8c9a67029c9024d2fa75e0d0c4144d21aa26060ca04806b295e036268cc1830a0d341624d849d078a0fc43758603262e17542fb86c12491340687f8caa99e714749ce87f7102e427c8994cf18d8e4c5a676d3af0ede1db44ee8ff5229a0eaca774ce784564534a4890ea99a305348794cc582b2471a65fc063288514d60f885350aed32de0b89242996b1ce48334cb18532098a081ca9b0bf90406080810301a9297637f8a5c995f541c5444c95820e04bc8af405780ae0f741cd8c94995b0e3c8d54cab86ba0f3495c44f7a0120cb406a44f389ee13cc1e54ca98aaa01340ea4885808a075415494c721862212652c3d30d8a4c5a64fc0e7201931fe1f8911e98f7147ca714c73882a042407a47ab8a524f123c7c05127cd0c563c787ab062931a603b8d2698cb4ab4a034c63845642f262cd2b50fee51bc7f58b7f800a3f82525c3f1222d096612c82550092074251ec20120091e8e2d583d325710da61088096860b089485e40fd9fc208b4044c7a3048501de0448ce7011201dc1618369050a348493d807706d20c1404482c3050a3404a3e83c101fa02bc971814328be33c21b4c0fd06d21fdc3b490e318b90da607e808900ee0b0c51e840125ea0ff4866850d07be0da46348d3f204a42ec69d869d0926436a51ec857073e31a21b4c08900ee0b0c81492f51a410c1607e85a124d90a16052957680ef01dc1428305045631ca182c30506d21fdc3b480af25c6050c92d8ca886d30c1465880a1196a3162182c22b050b01dc0728283050208dc511420f87c64ffc1ff408986d21da43fb820f050a02249a983ff0a4208b46b24089850209dc1a883690ed21fdc3b790ab041e022412b825521d635941f08a3d0da20c0a142c3690ed21fdc42b80890d8e083c12b825506060ccc6a3912706d1083e07e820f011201dc12b82550b56292c363860316fe02941fa862d050a05b4ab8818306d21db43b487950fee4e046ae851d02a640940d28333060a04cc8d883991a5d2dfe03b8a4b16fb180c594c0e51469292e525828104ee0d4412b825501121b44182814319da03f405787690fee1db43ca876f2156083c03b8521068610041ff8249034a06a41c583e303f605b408980710c5a039404f8c58949703f41b487690fee28f41ee83e30eda1e5410780771a9234ec65885210686054c863862c947b0ffc9ce85211ac124c60a2918c850b0a0414283f50c5a17f4375818e921b1bec39f462d87ea18b47dd436986d203f2433c5770c0118b687680d8841f01dc63d8225041e43ac3d7876906d30224057814319a1083e044820f0da21b1c34e8077193e358428e8153275e1db43b48ff50fee12ec1d3939c841f03f4044825704aa083c05781430611083e044822504ae09543b790ab048a0ccc181408980ee022463f807701120da41078c6521c61da43fb80a11a31083e05280632aaa345401f80ad0ed21fdc107436985060a040728237223632b2107c0a500c6555468c945b1a29022603b828104ee0d2412b825506720b645c5808914522454072952d02d6538424c83d309a2))))) (q (q (q (ReplayFast.packedGroup 6 0x234a2bcd589003620cc5b8826902c2209446283232b0e231c45b857915e5231e15593dd003620cc5b8826902c2417c412806d118a09ac56c847109ae0dbc61b48c587162c5482e83d8904b0aac10888250116020c04a81cb03862314446858911b62364019488d91a2223401948c5918a231c019406d906609a40b0801b00da2c54469caf3267a4cd22bcc08501d215e245bc8b71a3a2c4a45bc8b7158e15f456448b78b0a162c587406d906609a40b0905f27ba381c5b8801b2b120a2c6259555055609ac70b905d00da22dc46980850746462430248d38556195413581cf27ba095434294d307820f0c22f9528916f236446988b680db0aac135826910662dc4ac483232b0e312c0368f0d190247f2786c3b9273101b6042806d07ea03a406c4e178556195413581cf20be20cc134816100364f741bb83d92092461498b834e9c0f20cc134816100360aac7038c3704d5381e976905f189611c439f834e986f072c82e8af4983f27d431b89fe9643018c0694b079402280c37f89fe956718dc31e8b2084db21949e14269960e0f541368c490c9619541348045156602dc0488fb5183e16242c58b42983f2d342c68bb096db0a8c5cb4ac1962a2bca1eccac107b12c5658a858d23652c56589858f158d2c1e155883302ca09a4822811f0092185c3258655160e02cc9a38a74960f012404880b29577024453a4833ab120c8caaa93dd10660ed41e2813d02822d7c1368019069e195413491f502d62acc8d64833ab120c8c625955527ba20cc1d9814104da312430b864b0caa09a407991ad012a0d3c55d8a0f26812bf65158a370b1228ca55dc73d157341ec3d04833a7ba20cc5af826d1892185c325865504d2011455c89e902d62acc0228a75012202da55cc833189209a41368655008a192c1a7873d08e214a40b592ed15674d1c05b4a758aee2d6a4f4c49909a520ce419913b14ea0aacac48323208a1954325801b18962c1c4f4934715fa29f42728ab31576162455c4afd96462bf42c48b1493d327dc4f484e514052c1e53a95552b120c8c09e81390556411432a864b27ba03cc251828b04aa09a45c284992596006c5838c1f15e72db45794c1f94fa307c7b783991f29307e28e8ee6960f0aac10a808f13d929f65858b070b162b1253ad5552b120c8c155811f0556411432a80952ae920ceac395552b120c8c09e83bb0556411432a864b0c2e417c62585fd069e1cfc238883280375624191958718965554155814314ea0d3c39e873b003604f482283bb078a185c32a84710bfa20ce2ba87a19066307a00dca75069e1cd439e81432b0e312c9ee8b710f42028c53e83c3076a02ec00a801b2afd29f69ee8c4b2b0e29d41a7873d0e6a1e8439d958906462dc42948a7d18630f5c2eb4a7d8556050c28480a31e2609a402482c3017602cc1d880e7011e01f434283af14f91e860a187b92a361e842fe8c308f430ebc3d04c319862051c82981511c0d30c68298f0d028a385a615cc2b096212cc6184c2b985612d461b4f55836618c2789cf5502aa051c7894f559eaa05247834a7da5da1a8c04880db01cd29d6ac483231896555482f82ab208a192c134811f008a18649ee8a75012211dc53e885c96c3145c1074a7d828649049658a0f01761ee253ac2690556047c0228143248229d49658a0f016a1ee253ac2690556047c022814301664f7453782ab208a18640a19241089a281c76181511c7529be0a18a6f14e929e65b084b516d5283e1d783b30a0d281e53c8a7d141e13845034a7d89c6139453e558985560d22ac3c2ab06420d228f8c23723e208e2abfc2ab006609a4022811eaaef0c8c0c741f3864207cca6e4b7185562dc2abac139235a09a2a18c1b103a938fe71e8e3b286238faab8c7392081546e1da951a8c0f181c75f4afb89d64d3a53cca8914f213ac5044af18cc6199439f4aef95de2bec2578af0962f192c8224af986ba1562094caf90252160c2c78b7295eb2c6c58b8aca959b0c8c56649fb8b0a27ea560cac10b06163c5644ac19582161457a552988321a6c31850b186ba17242ac4c81877e0f243004c4b8cca0c94a6e4579810a01b4858857896330c8433381f529b92be60948c4b0b0e2dda566cc9103150f6657c8acd0b0e2c621b7c5cb06de0f62419c8332a52308a624c2ab023d311e4b9811e988b024408f4b759902273a5b6cac10b162be25adcb6d16b52dc6822861901e92db65b6857f0b1a16245ba4b6d96da160c2c38b7096db2db42c78c46983f307c6228583189154a62c48c4a9f6b2f645a4858f1755347658c858115993246a9481389903162c4824b6f96de3ed46244c2d896a12cc4c64a6f896a12cc5374b05896a12cc6164b01960232440aa8c809603054c0a88d1c957b0c7c1664ab5956a2adc58084eb16192ade27284e316092ad655b8ab509c22af2aaac2ab063e411430a82ccaa9b29d44fb84af13e929d65008a7509622a1a56dcadd15c612bc56d4685a3fa09aa18ec68510ca08b418e55498726215c93b932aaa8716cc1e5552d8586039aa50c69d21194f9602e839329424f928efc03f23bd3f967f292dea10f00ec84390e2aa4f3fac8a3822d002248d2a89c04301ba02da9dac3f500c6035c04c809b09ee04049da550587c61f6c80987730fce1fe4921932b09c60feaa81c53300651a4634886f2a9df) (ReplayFast.packedGroup 6 0xebc19183250a151f5e1cd8fd2811721747b8408380360be404582ab023e023404187d71be6022c00d82f905f628b2412c1491bcd108621084b509623062210cc110966303a046c0430165022e00d82f90116020c04682fb084220945068ef0904b11cc9a3808b25da1cf4305408d8556047c0438c47268e1f5c21080830116006c17c882510d241041a88323064a02345ad8fb50a6a0754704408d81760ebc1d9808d141d21a617c82fb068a149c506886908ee19a4a6e94311f6a150442ec5431e6d2096155811f010e4d1c210808b003620941a2885d10d3198c325886929b9217600d83450556047c043934708424bb45ad873d0cce11dca6e943104de186442e4825a082209253ccc3f096230ca18cd3c91b99048e18c812294df1bfc5a8485180da309433d8b988faf1084041808b00360be415587d714de4d1c6238a791582214446c4a79815229dc769485190a215045ec858f169129de16180e4945b28e44f684b5145929d61918321164129be3eb842115f92936340826925f201b23ebc2ab023e192c331842100360aac13780450fae023ca1894dd14670d1482047d78556192c1378663003609544629041068a531a210c4750556311400d82d505f60bb4238845f05f207bc2108c4b04db28bc51c8a27146229345058a3b10b61384136442180360bec17c847103de117c17682d505560a1c1a886fd146628bc51c8a27145a282c33084050c76093c34088610d5e1f5c29e8420949f01bc08f4a0d95b6293c5068bd2949f12d42598bb89443293c51084b3095e2b0a527cb6516d612c45674a4d8e161c045f34a2194f22b12506c4b1177d282e51c8a27146e18d46e643c987924e42315c3c7078200ca162c06301b5020e00d82c505f2022c17682ab01060064016847308e214a404a8a03027a03d430c862b04de07543058ab894070c8c1a840958932125407a4083858a116c00d8c4905f60be416284671406025450583b10105282e00d82fb058a119c17c8c49012a280c26d83c10107198c30f8613051e0aac238826f010629d204ac2c5012a0c94155872906a121a6a18826e812b006c162808b05560254325826710d128260218b8690d311c429483510c160a1c10892ec812b006c17d82f9058a119c624951b05da0aac12a8869012a09ba501c3b71405025631283610c56011443980950106280e1e384da90d33a3ca9442c585560b1408f48258c164bb2162c01b05f20bec26b930f008a0b14170c20b28610b1600d82f905f6135c9878045085611b423582e1078e0f0424c80f501060b12170c01b05f20bec26b82ab08d611b4215843108aa312c987808b05da095426c83af076e0ec428082e1027e04f401691ad0646064c442934720160b0c6988d2b1a46145c54042e1876e011407a8095058b1a8ca698a74812b0ec41db8083808a020c8e1408b80360be417d944f0116545c1e9846709b1022e00d82f91892037c162808b0129037e02193e081170954155801b05f60bb417c808b1896513ca1f85d3027e04f40108323287653742808613032609bc8d6835105c2180c11c409580360be404a80df13d9048e43486e481bf025400d8c490122023c17d85d305f255c4560409584aa0aac00d82fb287e513c0458c4b18920b1406f85d32ae20254047809116b62c64358409580360bec0458c4b058a0954155943f289e025406fc323287614040c7409580360bec17682f90116312c62482c50ba655c406f8a0329ba0d14a3d8825012a117c0918a071c09280e3348a071926357c0a68cfc8d63039403e80da858b006c17d85d30e7a022c625944f287e1ac400d82fb0ba60aac162482580360bec41285d293f331cc07a841108ed231602286a301351ac6191808da13214aa045c08b0556023408f808728624c3c00d82fb0ba60aac143808d06a20be408f808727c2022ca1880910e720b14a8b81c915822314358952f073223660a98ece918f0f7c43f48c59be623146f646b182a654348df8ece83df29bcaa6412383de048c35889f8811b3124045808d261e06c402281d4811b006c17d85d305560a1c046860306a11ac677a814d1bf5048e35888c7024627dc3858a00918f294c3858a4e8d6328243858a0c83df27fc52881231415023600d82f9050e0aac147825521860bec2e99571058a022c419943f0b6a0bb416a835121361bf4463900916320234a1881ef04de186431980f502421ac453788d30c1a2a3c54b8585143d234e430885b109e1f2446992c1153228845b68a7691a729445098b6d14991ac650089ef14060c64358408d811a2d6a463c01b05f6174cab888c7011a2bf2463c01b05f6174c155828705f2022c16295712136545c147825521864dbc1769431013609bc22f86170ae6231c016823b03f1231e5668c9101be281c45b8a6f118d23461db83c90bb107be143828f03dd231e71d81451e5d231661585471bd120ce1d883c30bb107be05281ef201107261e7837c80d701ac06a40dfa87e283ca2685068117037c04581c9042507ae208843881bf006c17d85d3287e07a40f582e105f24f8406f8c49012a2096ab88afc8d0b29a45328a628af304f463942e1a012023c62442c58e7a0d4200dc2ab00360a1c1a44269862e0b12036c2e11b99006e1558b17106609a40b08b7100360aac412806d076e0ec446285790d0a)) (q (ReplayFast.packedGroup 6 0x35c9c581cf0396095403583bb027a0c744f589fb13fd064e00d81a9068a0aac17d82ed05f2020c081806d08421f3c01081cf038e072c32a8255013627e407981930c4a15342bc80e5019a483496586051219064e4fc80f30c62128c0c9909b0d36170c86b860483272f7c5a5858f175d0216079863109461ba40c9813c80430aac00d87cf0106073c0e5842103520d14036810305f20bb417d82550042021403e806321863244333831d07b114161ae83610abd108604182ab2056006c17c804301760ec4046807d170e142405180830caa47f40f582ab00360be402180bb076a0bb4046807d0106028c1d891fd038e0ecc048808f170e4f8406e850903520d1403681030a760bec1998477087619a46398415027a05b40c984ff0d3615e458c85050d62288421083d90b1e161c5828a788d63212442886b122c23a22428d1611cf11ac61c686b09093458473f46b187ba51743fb87f50fba1f9ca64836a8a0b3b4caa284211f2e3a54aa48f82835301b408180830caa006c17c82ed055609543e781cf0352024403e8505014602ec1d883b306a247f419186b1027a31cc23b45798caa095492487c88a0b06a403e82ab023e15e400d87cf00da020c32a82f905da0bec12a835105160c8c192850512461ac620886b101e914160e781c702720f243158825076e13620d4c5790556006c3e7885100da040c04182f905da0bec16a83331092218c447828706460c9419081a9004204e441284d708aa2094253826c835321240e78113013611ac1d0845f20ba135c46c8505104a04f41dd83c50c0207bc0d486091c7d223e155886300360be43e788490af2020c0e7885100da14ec17682fb04aa0c7464890b5071611ac1d084d711b207bc6f9803f06d6404c3fc8e5326023b9218ec82509ae11ac803831d18f915e600d82f913da0aac00d87cf0af2020c0e781c700da195417c82fb00fa223c3158a03117647f2501c35f06ba0ec426c8438919b233c46691fc911f0bb432a82f904aa104407a83510d630a2c191948b027a10e425191308af30aac00d87cf0106073c036810305f20bb435880a3011a02ec048807d07620ecc1a8847723fa0c8c2bc46b18556006c3e7806d0206020c17c888f023e024423b8351064622ec35843c9839e071c32a82550791248e0368103012211dc04190230d610f268fe83c90c561f02358c07d01ca1ac465f83b9089a10548fe488f80360be44f6486394ea0d423e7c083055640aa3e4c25529ba430c0fc47c18d364442036c083277a01b218ec145197509a6a8d888a83bb0a2c1a840b396362b2c2c78af680db02cc233810300360be417682fb055601b408f8ad1157e2b545718ae106a20c9457286ff063a212c491411f86420d42036c10300360bec0368b4f17ca163c2388bb280db040c447806d17be047c22d8bc6823f040c00d82ab01660bb45ca868121360b545018be7166e09a43e6880d15f501b6447801b05da0aac0368b93167e047c84d8b98823f006c23382fb05aa1bfc33d8a3280db223c31e84b500360bb416a82ab0d0201b45a5909b16a21bfc5168c2510b61f24432811e80db1a04127865b0c7a12d400d82d50546293418b82690f9a1f3c431806d0dfe163c55a8c4b08b607743e080ff08e22e9a55ac47117692936059846700360bec16a82ab156e293455a4ab781660aac81f4ab594062ce2526c6810dfe28ce5268c24911f119c081801b05da0bec16a8b45177a2e441518681156e2f0437f8ab5111e28cc3e64ab788ce006c1768b91049e040c5de865b01660b541558c4b08b6280c0ee8bb7165a0c5c13480ff29192ad6233801b05da2e440818bbd0c6a0bec0368a4d90c228ce4278922945b2cfc5268b24911f052496040b3911e02cc39e801b08ce0bec5dd84b517c1248e15184710ce218dc31a858f1821223e39e801b05f22b7a428d3bd0105047e96093c30242137cabb40b38e521cf400d86fd08ce0be417682fb05aa14a40598adf177620940908b9317c22f8c08f92f92581047e31e885081670aac293847100361cf404193bd124640ac0e7811f0caa0be417691c90a1202cc05d912300fa0ec41d98bc923fa04f44474123864a1bda081c08308ea006c17c82ab20564ef40e7811f145a01f454081032392142405d9123075e0ed48208655196a198c1a294dd209243b480f41038556006c041902b08ea11b42398461023e28b403e8a810caa32d481182f905f6135c17682d50206410437e8a3315fe2c2458f8b1d15d22c0c33d8fc109c2048a519c82514662362540c3250e460d420d4c1a915022ad465681531db52ad60a98e529503054c77941a9a59e1d9c3b687730f2a06a40d1816d156e141472a8edd1f623be2081c01b01060aac81593bd08ea11b42398461023e28b403e82f905f6135c32a8cb50cc60bb412a80e514ee153454d947720820d1439194dd0a02040c066920d027a200c4128ab51bea4b3c3b487f726523b9a081d01f0ae616ac08148d991b237b2519c1cf0cc609541ae837723da47f482083b501e61c8c34d9130904b51ec4128df2945b073c9de866304aa28cc80340878d263fb2041c08308da021a170c04505c1021e043808308d62bf2424c0490165021e0419347261e0aac08f808728621a8c42491ad29a62aea506c5a119cd10862108aee90d35024982485d8766) (ReplayFast.packedGroup 6 0x15542e485f3008a21a41f983bb0d761b140e680490032173c32681290cc64e1420c845909aa30540a1812709fe38bca5f8e4489ff13fc71494bf1c8113fe27f85151c6d049e022864d024e1bd43118dbb1ec621647b646f59ece36dc42c8f5e8c4713fc28a8f6a847b08f42f9c0450aaa0e8a11ec36f0b9e08f43448665039a15342e3864d0b9217cc9c2423d8d1215342e385cf0c9a08f437886eb06de1bd211ec5c70b9e07342a6864d0b92188c0948719205e09e411e46238cca007400b86230bfe021c1e545f38d1217cc5e190630df62cb409445f38092007400b8b490d8e1b1438c81290be60f2c25081690f7202ca5a4c6890dea0a1c13c8577205e04a2466c2870aee41aa37ad2bb003a005c33286f5010e4ada346c6690d1a233259cca73079e0de259bc3612a052cb614386ed0ae92c960fb857696470fb4242914890cb215c7a093831e7d09ce270886520424f3c139930896430abc84d4b1f85f61ccc15390c0963b0c848854b198c8e156249bc9390e1a24da155c70d0e0e2dea04fc20d008a027c81482ab03a12b4ea2f8ad31c292c5e24f83f31a310366191832101b1200620286211002109a58ac72f0f1d2c4e194813105a5073e2d081ce85ef04c419482f6961f0abc1a44b0d8c8e32d2361c3a10d852c2e98e80ae960b19243c74b038cc209d4407844495ff47bc06d4afd938e240c2c589ba95f711445ad4af38bee07d42fe4aef879e15542ea4adb87423862569c1551bd52b461e78376959f14d42bb836100652b361f18d3b07fd2b2619c8151200108761158d430b420014000821d1f921ec2563c22b02f2499253dc2df15a529e653d8a7888ff11e484e847e958b16ac1e983f525e644447478ff0958700f4560c3e320352afe61c8c3b0e1a2ffa55dc27905a52ae65438a850e1a295a55bc39d25ed1b3ea3f86cf085603b255ac22b20092acea05944e951f3104621870d180910be747842f21ae4b0a53dca7b17461bfc5d04a7b8e0e1c0c5f24a7997d22e943868be684d31b441344a73a48e530a529c2a7055e075a528c00112452936510883294930e3c8df4a3388e60272516c6b50d824442510c6bd0d9a444250fc3ab0b71073e0e782429433057ca8b4a1787ba0e549434a1387aa02ea505c817075a4aa425d4a0180024a3a4ffc50f090a4a2a4fdc49f027527d6287848526750c662cd83e30462217c0028001063248d24f7c59b24d9248e1c991128f971f2c9e9490da4864a3442b48d984124882469ce8f23e923362099384917722ec5918709161522ee38387111619149629294ee911f3edc899934a90e308ac80a48638f36452a428cff1092e125491190c887f344a41fc48498ad608b48f948378ad608b441b48138a76040a044c0892749016611788271062277402c881307ee1ff443882450e124dda420c5a11081208628d8400901355cc3fb47f396fe02b23e7d2dd01a91f2635e863089970fc43019116816b012405a44c18996130236ac32f0d124aec11e86d70f461b523d5c63715f62024338478f8566419a3c1c32510dd1d36196915a84bf18fc172825e8d630bfc82546af899214aa1a6c2f906991a0632593c0855b192c156826e821f043c98a462181f60462221c0fb080a110c81e811885ef0bdc929461f8d22418c2eb45c3a3920f542aa9189252613442ec457988363572296c15f26dd13fe2ee86fd0dc2418c6148c4d0b06161c628867716f113be1c8935a89d316941f387f289af20944fe44219f9a1e3a1ecc46908c61d22189c51309dd0316413881321b501661f0859b104e204ca76883107ee1dcc11788711fd2031412293ab06264bac27480590d064dca1e3d0ab29010dce7ea90a10f610dbe03b8cd6863b01dc69b43199f924c8a136c077191907bea52876e839f1ebc0e3cfeb22a1064e0749008826f0d0c4174103a4e23f52068c2c3050a349a064c03728dd021652482d714a5020e11580c903c901b627f8331021a1bdc313844c80d715448f44067950a2a1c37f8a888037006c624402180ce026a00dc06d0206020c00d82f905da0bec0d484210f9e0084042806b076e0f1c3d58783214502160e586fd0caa0b5401783b107821eac501813f104a233446488db11ba230445c8ab316da12bc18c406b8042006c3e78083039e071c0e5842100da040c32a82f905da0bec16a803300d6187c31080f5010a11ac1b994eb18fa338c333815307b1021633484770122199433481ef04d901ae00d82d505f60bb417c8083020601b40d4834508421f3c01081c7039e00cc0e586fd0caa09540c9846b01220e8422f806b03de034418e812106de196c09b8a1f142e28645098635080a093c3408dcd010a1aba1b7c1210dfa03440f78a9714a229cc53d824f0d0218f433084050d5e3094042c52d010a234a09bc1ef0dfa19542c2813715262a3c9c58603209104de15186350ce221344108a0a81a307bc2bc406b80360be417d806d05561f3c04181c7039e0084019819308be02440d4834529ba0b5417681030842072c32a825501ae4e2c3e4806b01a204dc93980f5063a105c280872715e904de23584d70742024437e957701e604dc0f7836f0af327d44f58a01183e27fc4f78dcd27922db21b7c8d9058646f41e5836f0e9a2872035c01b05f60bb417c8083020601b40d4834508421f3c0c9809129ba))) (q (q (ReplayFast.packedGroup 6 0x742526c36104f60abc2bb8bbc82d305a46f649218c9e10e22bdc3610af5240e75f82bf1e2123de47b89df0e1226da47bc70f0e0626e2400c9db0e06275a27fc22d09fd19b634d93851499186e47b89290c3619b45dd83611002162c4818921163f17a42b949038b920dbc3e18b7b0e0e241c60f8903163e3c343044b1f855e00c400e8b1f03b24b3260fc3610cce15dc5108c0f84f6403a5bdc361139641ec485490786c22dec4b348018b920dbc3e183611376199c2b985770bd2288413d828713860d2c38389648cdb0d845dd861b11ee241c33685730aee17a43e18a790cdf0a1c84b466d8f860d744e389c90cde19b42c7870b12fe26ac23883a308c6115c456806f132220044cf490791ee186c5dd87c3120e271c5d989c912061bfc157909b1395241e1b089070ae524e61b089bb20f62402483c36120f617a448389090dfe242a47bc61b0f860d84607857320f615dc2bd85e9208609ec143902f12720d444b888f712ca25d42c6870112b611bc4b149398f86307c611823f1271308e3e1870f0e0626e44e1846f0b1a2ed260fc9090e06242a607cbbb1241186e5dd8361138a41ec2bb827b050e186c5ba8c0f06a225a2608c3c30762175a482c5811209303e4e783330f860d741af866b0e0e2b4c4de89d30cca1a24a218c6927093016332868922212f664b6857d12c92eee5dd8bd9106641b4602425f852a097a602c9290afa247a5f4cb21055e047c3004be792ee15fc4c74be5928a263c455899d053220025eccbbb123e16044794bbb8aca2eec5e08bb8978f12bc4674bbba76e159443e8bc31776245a5e1c35d01260e8a49bc213042a09fc9c2492f926e24ba5dbcbb712112f061b0835d006200742ed8bbf8c8e157a5dec9cf138a1614482461b87860ec481790670c8e174213bc2770c36419a5d9cbb313912eee494858312412ee649489210b0a23ca5dbc8f70e1a241a5d9c9c70e1a259a5d3c9c91733275c2c28908930b256c4c2870d130d2bde4e989cf0e0e25a2569c9d1139e1c344b448d5935e274438589ce8f8723545698e2f15ee0d747b1803f1a9635243e18f91149a14ec056876b20260dac1cc8f7e8f8723545698e2f06ba1f0c7b14b9587d2087246acad311aa37ea5c9c7891fd6542246ac35d1dae235476481511dda0f7485c48d595a637ec1ae8ed71dda4b5c1c6803f07ba01dc1e083b106c20d7c96890b90836050c77a8cef11a92e46157811e96a32d4447581a111c92dfe02e91de96f741ec47b4b7187323d8a569cad31dd92db62c0897e921b05c44864b6b922a0b6c4954b65922a0b5c4874b51832e06544b14b4992220b7c4954ad395a60d7476b4ad3924e2b4c3054b2d8cce0a2c1478665217d2b4e5698af7869e337c7644ad380ee00745c3942327c205646778a4d0a763b8c1ee838d28ba507401d8ef51b223a9c06e8d3b1cb527f628e8acc91ab03b426d4859a14a0e223f2c56b11a9016e00680091f961dcc02d462987e6029424e954280d70f3c03545ff81f60a9482786708be709f484a45c784624c1a288d0130ff24b12060c3e500ba05e406091e1220913e601d839b2859016e0b8805a84b7096c079938489ab09ec8229386847b1f6c0b589fc839b3eb47728eed0a223b9a0b4d07d1d9d049e2f98127039a01242e4823d0fca05a413b8283205e04a682e812882d305a435e85c9039a08f42e384d500324e142ff812908ca47620b4c5c900920734093823d0b8e1f9426a8045003a005c00c854d0aaa173c32686d70c521a2c34784f929ea21a43dc816915ed1f96363872d02d602cc3edcad30deb05440aa8df28b8f171c37a46fb95e641742fb45c78b9214ec2aa8035009201142e386fb073e1f5e0748a668df7360c1cc86fa8b8f08f42868127008a00d42aa853b0b8e37446da83df07324c9a2e3c1270aaa3b3c11e850d006a14ec3eb423d8dea01142aa80770fca4c0c11e87db006a14ec2e38d830df70dac80987f92562362a2e3c6f500ee1f9411e87db0aaa17242e3839f1da2143c60a44d58cce13522e3c39f00ee08f401a853b06d6404c3fc92b101423b7211ec23d0b8e17242ff86fa8fcb1bd401a85550a761f941cf88591daa0dac80987f910ae3b8242cd2af282a3b2a3f2c6f5008a00d42aa853b1b1e50546c147db8dea049c02280350aaa17243ed853b26064e2c3f28f85282a3d723f2cc230ad63bca3edc6f500ee049c11e8045006a15342aa85c70b9214ec42c85650bfe4c0c2bb8af307ea3b3c1b587db0fce1f94a038eda90b317dc1ed9303283a3b3a3f2cd7b1b7e54146e846f5824e08f402280350aaa171c2e4853b0fca1bd442c85f70bf20f6c1fa822510d23a247b28dc906d6423c82a48598fca049c02280350aaa14ec2b28d4d1eca37242ff839d06d63e543ed87e71eee0f949ad46f58fca049c02280350aaa14ec7b28dc91f323ddc43486f48fcb15547668045009200d429d8d871be20e741b587e521d24a7a37dc3f10bed1bd68b6836a8bff199c00e80170a9a171c2e785ff07961a2c346c49b2709131624e9384824f049c2f98045009215542e484c48c47161c5ed44ff845639ea262c86901c3038453341278be6007400b85c70b9e049c1e584c106de13142a6864d0d1a3a3c3318476824f17242f986bb039a15341fa938b06de049c83784d58cc604a2093c3f52716) (ReplayFast.packedGroup 6 0x1f0631a85fe8f6f1f3c80447558b463d841c98f6a861f0c3c0388970862301c418889de8e1f138c4d3466f86c20d745df4473892a11ca336c3250cd9016e0a2805a80eb00ec03a42738e0209ca14cc29904c113a61ac84e88b8755f42e140878cca021a32ec3d70bb119261cb91008b0f00fc1b545838c8a2c52038c69d00e115ee12a888489f70b5496c44f587d24212246c3b31a0911ce31389d488b30e84699444587c2554216fc3eb0919079e1b0907a80e30c4449681e700e20b7c5908365963e2ee218dc2c30306501429542df83ce0c4403889d3064a29341a841e389f614aa038c1e308de01c214bd54f11e501c60f1846503ce0c4430d82df06ca2ed44768999129a4edc821845908e6242c4e589a7116a0a5c03842df83ce09d61598a8083c7078c0f382b306222a044e941e383ce0c443e183c107620ee40f1827513722ed4234845d09a6266428084af0a323bba13ac2b32135078e0f383110f1e0e2c5e082b30c36192484d88ec83c307840f1893483cf0c44187897503ce25a45e08b1f12ca259c2bf830f03ce1f0c13a896307820ec44ad846912ba134c25785211dc909d60f3830f08ca25742c3861a83cf0c3c4b687c3062225d4337893d0c7e2b4c14d870b12c6079c4d8894f05be09d432e898484eb115c295895f094e118c4ae826120b220143dd41e7861e1f0c4b6870b12c619bc49e829b0c7e0934188897509be13d427d895f11ca03fc0f3894f05be09d44c2844510860c6a222c30f12da0a6c3aa880a8637118c4ae4275861e25b4126829b03ce253c07f865b0f8609d4408937b0af6160c483427581fe186c1c7844483cf03fc187896d0cb61f0c569831112ea0d841af869513b20cac86685e9125e2ecc18d81e704ea203c2be884312ca194c4ae466fa0820c3c3e18ad3062225d43378655163e2f645d9466f8cca09548888ad312da2c7c5d98bd906ba50f40e58585176d197658f87b686230c4432e87c30dfe24a2336c3c307820a2c18f87c08cbb0c3c4b8865d0cde19b232ec65d13920c445cc466d861e25c43e183110dbe30a41b783c307820d7c15782110c160d441a7828b063e19b232ec30f12e20d8433785768887162c4e0436584aa226a038c07106fe110a188c6df0f860f041d883b906ca0c44237846908ba26dc26989a50a02138428f8eee86232f041b28311130d0d965e0836f0e1e1b7c3e1870106ca26a444d8473178225142378465131e22ac14c897d0c3611644ce865d12720dfc1ce84428cbb0d7400e802503f640ca1b2c67b0f861c0432e861b0c760d9423a846f08d222a422e9041131a266c400894286cb1f0c380870f06ca20644518b051319228e23283610b1a23ec83d857f132120664bd846512ed0d9633d87c30e02197430d8365103225ea44dc66307860f0432591110d360bb434048198c360d9431d847320821164451893f12f22006202824d0a8e14f49858cb08e1f1b7c187861b0f86311c232895d0b0f2f04237896506ca256a187c61b0f860ccc18786df0e06311c400846f08ca2f044c3899706ca2702187c30f0b0e275c3e183330e1e261440c858f176d15ee56981e303c22ecc2bd892e9033275c3e1898506c241ec3dbc58317651c3e187858713ae1f0c1998ad313be2c7c5d98585176e2f0c44d458797820c3c4e0861b0b0e26dc237898706ca11944cb4587861e0c444c38475034222ca188c9c10c360e2c1b289970c9219dc5bd430f8f861c3c626830f062223dc40c90cd0c2a19dc4774311861e313430d84651782161c237857b11da116419785ef219a2e3437c86150cf21a5426f84730cee1edc4738311120223ec4c888a5131623e44a9490186ca24044dd88ab133a255c47cc29d03c603ec1bf824f16051ede47c897712fa228c4bc895112fe0a740f1863d01f61984202824f061a4ce22c3cbc10c363124519430f989a186c3db830f08ca24cc2c3846f178223b22c3c61b171a11bc5e08587130623e44be85e916d9161e62485e913120d944808587137526265f389909267186c9db846f11da312c30a867691db26244e1836513310c3e3e1870f0c360d8447b893300da0c3c4cd866111da4edc820867720f626a44a186491356093414a898d03ce0d944bd8475115203ec9ab48ed8f86206447788f68f6f31343e1870f11da23dc40c893311d61edc477c8ef178226a2477c8ff163e16044d547b7861e1f0c387861b06c24edc820867720f626a44a186491356093414a898d0cbe079c1b2897b08ea1edc45448ed91da23ba3dbcc2101f21eda5e0d3b7178123be62688ef08e606544574a3388de260a476cc4d08de245c47693b71066182a476c46f003a0094519835d10d1239e476836511cd31363e1870d1251312e19893f2989326f41b28992988f23dc4ba89710e02258a615cc2b12d109de13b8c049033274438789ae8e131c2440c480190021c3438389de988b0dbc8884c4186ba332a61dc36f20dd30de1b0835d22e52c661b0835d163130ce4d78711139d276e2c588fe8e131c244dc870713651c26388870913b530ae4e98709135d2be61b08af89853273c4e986ff13a1309638289ce98470f0c1dc8c1f864254525ddc321046d247e49488f30b16247a58fc361163d186e30d860b124d2dee48489870b1a27025bacb751379099e1b0835d006200741a9855904ce)) (q (ReplayFast.packedGroup 6 0x741408af903a90a06076827704e206e438782e3127e21f4457809305020e2c1b293bf052e230414a42e384ae1a3c49542959d8a3afc16193ed1ccd0a0613880ed037253dc1b0835f06de1ae20dcc1b901da24fc1c583c106c20d54018801d06be0ee41b782cf11d60a0417f81d50d8e1b2435c829721aa344c6868d0f1a1612149fd4281927e0d741d1893f059e23ac00e8031037203b41e083b904ee0a0428381d505ee09c414a894885031cac00e835f005600940178281089a0a3456782e286370bd447088ff0b1616044e342f59352276c4d942e3927e0a661678bb8850324fc43e8091037203b448a847a84e306e417e828104e21ccc1a7428183720bf443e893f01260abca96834f05020d22138c1b905fa21f40768277127e00c400e836f069e24d43978a2d2a5a09c41a482a703a20d945ba427190fa024c3878361050e308c2ba8bbc8337233c454819b12c506e6488893f07620d8400e81b906de0b3c2e480bb04e20a6436286c70c0628b42b98b01116d0a66138893f03720b3c00e80310b9207541b780ed04ee1f0c38493d5069e0a5c6608a2084e324fc0dc82cf0b920dbc331872b125628842c190410d1e25220dcc0ed04ee06e413887c30b0630aa138c66303bb0dbc51641b981da09dc38788e90f861b1c1b78935145903b649f846f127e09dc0dc81dd01da00bc00e905f076202ec32883c115ee1f0c138904504fe250c34786b7027e1ee446b4271837200bc0ee893f003a417c13b80ed15ee1f0c13883b1017609541c583c106c20d7c17a86c90d7204fc14c853b104a472c63e429990fa00c400e829884e3417c328825506c20d7c156827104de2bdc13f856081db00bc00e905f076202ec328825507820d84018835f0e6211bc4a287c311be0b3c0ea827104de0bd413f813f01da2092167cbc310f90a665e181d4852b0bfc8cc41dd83720774398872d127e0d741d18255127e21f4049890e83bb06e432884cf10fa0bfc49f8277078200c400e83b90f8614ac36c846f08ae142c1a68af70b922f0c0ea8270837324fc1ae83a3127e21f4049806f03ba11c413b846f08c6115c1b781b90e6a098e17e834e837306e449e894d052a252a0dcc2bb04c6213442990370eae06e214ac7070f861cc448741b9852a22d445888a1113e1c1c9be81b90f860c6c45542958f9e188448d426386c20d741678643052a1f3c14c8781206e098c0db9433052d0a5645a88b1052a2282167c995129e4d3214cc29912da22844af829b0c410a6655282990c4222d414a88b08533269c4d182958e0e4d320eec93f08e2077416785590d1e118c46488bf1186227432182e3052a0a643dd8757115e01bc3108457119522be1ae83a28ab30774457893f03ba1cc423787c3068641c448342cf86de24fc1ae83a3127e21f404981dd04ee24ac2ac87c315ee0b3c180904d1291253e4cc89950e0e25724a4c031003a075c46082971d51156613b873111de24ac49f835d0ab20a3c888864d07461cc449f887d01262dd22acc93f06ba0e8c1b085750e6224ac49f894910f90c6e326836106ba00c400e85590abe1b1c8dc42cf86360b3c3e1825706c20d7c16982d105161ae2167c27704ae24ac0ee8af70dfa0c6c49f83c1076200741dc95350176253c19382cf12ca288436890d90a55259637e860a929f095c495887d004a0ee406d82d301c60a2c04991110c9a247a4a4c09317790c6e18d83b1003a02ec1e0802f10fa29dc36391ce86370ec400e80bb078200bc43e813b127e039418d91ce9257198c322911083bb1cd41b7891112560774510492b8e6a0d3a488c87d076200744a448c196ca24422b0c6b90f850d961b0835d0ac10b8e17182d7118109de49f887d178609dc1b2893f10fa2f0c13b836f129e2dd2374cacf177909de322871904ed18fe1e083b90dd214021e4c66307860ec4018801d0056009401785d72372074438f82f30791097e31f825f25f61ab2451c8a31255254e0ac93e0927f551c48b428185160a04516466d850219b2499cc3706ba23c6018801d12a523ae326894491bf237c46d87071185077613f81dc91d324cc4e9470f927e1d1c3e144e589ca26e438788f089cb139447584e111d1139627284eb1335256e17780ba92af1214a5d48af92d2066c457494386c20d7c4a1495383a20d4a473c3c112a51a5633288e70d2a24424a9c653140525460d088b0929f1934602492f86de1c7c497830e929302ec53b490792da2f644b2858b120d25161b090b0928709543288630928309fca25492d8cc654fa344c6890c8a460a48cd34d0ce218dc4a047ab925224b448c88e312360a843d5493f986625a249cc6630cca1c22485c95f09c225d2470c8e1121524d613f828b069124ce61289ae925f191460249158c9e0d741af84d10871243e1b0835f177a2dd433388f70c9a40b247bc36111de15ca470c8f709ca2382480c28f050628b247fc9bf0b0a26ea47cc8ff0b0226a247bc4df09c2200447e48058c722012477c3c3003a00ac01283b9005e2bcc56785f691db25244e7899305364f5c4da8b9691cf0d841af82552add2396450896d0bfe257a451c91505ca243a44dc6630cca1d02442c9cf134217fc4574843939e27142be89bc90330d842bb481184fa4d22402c29b265e4d32400c35f021a1132152c2a50ce11f3e152829f12d9) (q (ReplayFast.packedGroup 6 0x345468b8a2c84cf066c43e8bc3126508ee33991108337245c1ae807103360e4c76541f98b3601642dd41d786060592089c0710226186a0cdc07106ba3b32089c6e711dd03b6620807190fa01c40768093127d03b6457893e817749dc1c340718176044caa3891700e211bc5ba407181da01c41878113113602ec1b087490e8a19cc09885770ae60a0c3739110826326f448289c4822701c40fc8131022606740d088c2822703b4038830f03ae1cdc09881f90226066a098c0ed07860f0403881d7125e0dbc331830f127e19cc888869b0e6e0ee422e8501076207e405d8b51026206342ec82c283f303b4038830f03ae1cdc49780bb0dfa24fc23a845d08d222cc45488b51156229c452863d095e09cc33d885b0a821aaa0ebc0bb10fa0d7449f82cf074602440fc80710176241c49f82cf03ae01c4076830f0e862c7c05d81a111f226aa0ebc93f10fa0d741d18091059e02ec0eb81f9916222ac2c5889e83af24fc07682cf0176075c484844313ad075e49f8463059e02ec0eb898f132a162c47d41d7925224fc16784570176075c47e858b1339075e49f835d074618f40768071061e01bc37e85fe81ef0ff450092d0817703b4038830f0dfa0d841ae80f70cde157c49f863301761d242388457074601bc44240bb81ee19bc49f836106ba157c32a86530c6650f41a980ed00e20c3c37e887d0c060e8c451806f012202ec0fc83030616461c3a1845711ca2c4c0768071061e1bf43d540bb86c20d7407b855f0ca619540768071061e0f041d891f503ae0c2c05d41d781ee24fc1c5853b0286472c0768071061e0d741a983a30a4e180c0eb8de91be250d46fc41d790fa0f041dc80dd04764d4c0eb83fd00821fd472492db1d5908ee7288ed923563baa0ebd41d07c20f741f18e8481ef03dc49f80ed10fa2f0c1e183b10bae24ca07bc93f01da01c418782cf1266180c9c58bb9127e0e2c0768071061e03dc1e083b123ea14ec1dc867315f2117423781d7125e180c2808803047609c48e48df3007e5074772423b81da01c41878673127e2be443e8bc30cea0f220ebc0ed00e20c3c33981b998222be207bc35d06c240742da865301da01c4187887d006200741af893f08d62f0c23184690e861d2458f81d10872129c07b869501da01c418786fd16d61834430884f037226cc4a8896c837303b4038830f0dfa18d415286710542228207bc0ed174d01c6076836106ba00c400e80f7047624fc16780710ca6157c0e8941f11cd01c614080310372099c038893f059e007407b8277283e075c11d83c10e4e0ee422885011d6603dc49f8277283e0b3c14b42818372099c0388739127e0b3c07b84510e4e08ec140427784ce01c40dc8739127e03dc228823b059e1c9c13b828189ca0c6c11d83c104ce01c40dc8727077224fc07b84510a020d842bb8573051a180c1618bc884ef08ec1e080ed0762136413b828106ba099c03881b9127e21f41d180dd04760f0439383b901ee11442808f811f2a4acc74942818476099c03881b90e7224fc1678031003a009401782f50966236c446858b117109de43e80ed07620f0c13b41b9927e0a040dc80f701da0f0c1d8836106ba175c80e428188d203da133c0f701da099c4eb8469127d099e07680f7127e0b3c484826708860d741af915284cf03dc1e0823b01da0ec426c941f127e0b3c484836106ba10cc2c589c1288a157a11dc0f708c624fa07bc0f70476099c393860a84cf099c07b8325003a00ac012802f20b60d2413d82af0dd1099e11d80f701da099c39480710c16274213ac1e90bf509c613a899711ba12c44db426781ee08ec13387230e4e1bf416a8271037109d66168bc7119109c61ae8c3706a606dc476426781da1f0c305827511a908ee49f82cf01ee09d4076823b0e4e2c7c0388ba6847703b460840f781da21f418880f70e761cf449f8bc303c323dc5de40f7927e21f41ae80f703bb02441d140f786ba0e8c07683c1125a0b3c1b783c301ee0784888869b05da03b443e83c3076200c400e81dd03a229dc28285d883c303b41e083b109a609c407b866d06de0f0c49a8349222209f434d823b01770ec400e80bb03c108ee1e0835f07720594098823a81ef21f407683b104e20f0c00e80f70caa0a9c13382f9017609de2ec8a7684cf0f041af83b906920a24191823b8a0e358207bc0ed062209c439f82cf06ba196407b88f101da196430a82cf0dfa180c9c58abd125208ec4a3858511e908ee0768b4911e64d3442a875904064f5a0fccebf1d5242a475e41e18fb605ac45e40f781da0f0413883110e7e196423d861310fa0b3c1b7835f07720d1c07b8a7701ca180c9c581e1019a141c522844c83c300c401283b901b607e4904880081ef0d1c1a280ed0cb211ec29d861310fa0b3c1b7838b0dfa0f040188025077203740ee826727fe154c9c5823b03f224a4149943b0cb603dc9ef88e3100623cc15181e104ee2464a0e885500824dec402893a84ef080c7a78f3d235639aa138c0ed062219cc07683110e7221f4159866307860f043368349182229dc0ee869b188907761d8801d12b506e61b0884320f62dd2076c031003a09dc076827103721f0c3848c2b127243bc5e082e306de41040eb82971182182c5108ea8837309c407681b929ee0774076827704e206e4387893f10fa22bc04986450062) (ReplayFast.packedGroup 6 0x544a321c51d26c918fe28e820e8c770d647d4463586b20f7428e94bd07fd071e11581c70ee918ce11b85f88c53018c3db46219cda0b0c79d41cf9a5a18847b993a5045a1ea40e787fd03f64ad41c591228c4340ec27a822507164424a2483fc86f31aa402583d126960de420d853b1c06556a30dc6a921f1184e32f86610705183624391fa8bcb08b491a45d18b520eb22ddc01924b9151e0a1841b0716151a2bdc3f1078215822bac33922ad15ce5c88351064618b22b0c3f125e615667f6835e8a8f1a7493a4507942e4a0408945058fee3fac7b993a51e6d13d602180dd276913ce1cc918e89cb531c80342c985922cc226dc03d072649aa00ec01d0c51130600e84c08217007408544bf803a1d32087c01d021d12ce00e86d4896300747f8448f803a474a246c01d09e511d600e857a888700743d143cb803a47f21e4c01d28f90f0e00e90b28783007434543b9803a4ae21d8c01d18390e5600e9202871b00748f14369803a3f9a1b2c01d0bc90d8600e8fb886bf00741e54033803a00ca1aec3f300d50d569cf876f0f524e921a6c3a11539079e00e85d90d16079a1a2c6fd06760d3c3048b5686370a3400d93868623127ca9289fa861f4ad4186c7f705ef1da47f587f285eb08b42d2919a85e715942c0917f0bf507de42b87fd103e1fdc3ee838d0d4a146c19d81f70e2e162c2c2836b000202ea171c7fd10765312167c54728390b163dc8dfc855b1f841b3417d8a6a1802006c22b001904b61ea815b01e64742006c2bf091e05f48e287750f123fac006812c854b0cec5ce42a387324fb2150c7f70fea3fac3b98fe900123f8214fc60314150a762d5860309e90036006821a85330e2c20d89f4852f00741e88850852b00743c883f52476018c021919f01ae028c80c87a3031e09f40808368850300748cf83d71fe204cc99942778d320b42139c393106d09c61e892792685099e24c93fd08622e1435f84da84bf3edc231934284af1bac37d4255a4122bfa11dd34308360f5c28485d9028612fa0fbc8210676437a0f8c80907f907b600e91c9231215542e183d1014601342d594c30c52197424691750d6206cc0ec4089845a080404441e783aa074c0d986570c6107860f6905c83bb0e6441041b98e061c1c54b419ba12211120b4c0e5058a03a2098c01d03e207dc0194129803a21bc9f386f682270e547f140bb87ba02ec42b40ed90f22a2a062c647086a4dfa045c12925d901c610192ff0a82366a018c0c523a900be90a86c280572f345e58581168d0096172825e803b0074018835d07620f041e180710c36066c0768663004a18cc015836f059e11bc395871f22221a6c23484d3005e2c643378603042e022c0e8402f804a00bc4e08641132d00be012863d0c76263a015c0250c6603b4331819b00e2186c1ae8c69222200ac4de8af90d6a11a44e8863d132500ae01280ed033619042348992804b03b4038861b004a00ac397872b12d100ae012892701da066c038861b07820ec41ae83b908de1ce438f896312e211a422e84d312ba242c28084af1edd00960cd8025053a0a7c16780ed033611d444f4025804a03b4038861b0e56249a012c0ed0cc6066c038861b07860f041d8836106ba009412a864b222200ac237871f0d3611a4269802f1da6180c2b988330cde022e04582f3238e0b24138827702d21f947ae408b8d0203b2017c0ed03360b3c2da8b1901da00c400e81d5055900ae012825501da198c32591110cf20ccc0cd80710c360d841af846f08ba1d1431f811313b2066c076846908de1174015866106c215cc1e083b109a601c41ae802f1ee63d8469a8f75087a10fc28989ab12aa15bc2b494e6805f066c076846908de1174015866106c215cc1e083b109a611d4038835d138a15ac2b3856d1a3e3d7c7ae851312aa22a44c6830d01f645a2015c3610ae60f041d884d300e20d744d2898b1336267c2578f5d0ad63dca012c0ed03360094457806f08ba00aa012c0ed004a191c0dc4025833621f45e18025026100ae0cd80ed08de21f4038861b115e02441ae846907860f0438f83b109a60ee428082cf288a19bc5f285d9052e022c79a8f390a1e2472012c0ed0cc601c430d8361003a00ac012802f11ee2b3c2b982830dce08ea076c19b03ce07840ee80710c36095c3a0845706ba0a041d883c304ce1744076866727161b9c888863308e20e8c03786fd1109095e140826700e2186c1b086030ae5079e14081e103ba01c430d8749163e1d0a0f0c1dd04ce0a5413981e112ce079c12a8257128e0b5c4ac41e7852a07840f389ab04ce01c430d86c107820d741dc8a2d180a19a486a89cb133e138469841e7852a0784038861b0e6227120f0c26700e2186c480881883bb099c038861b03ba1ccc48081e103ce41745ba41e180e2186c0ee8733052a27120eec26700e2186c1e183b103ba1c9c2eb41dd833621f41ae81dd03c2099c14a819b00e2186c37e836106ba0e8c037846308a21cfc3018573138e272445687c1133d07861338295033601c430d83c307620d840f085d1059e180c2b98afc83c30a64038819b0c3621f404982a10e7a0782150c267052a01c430d83c107620d7439f84d30c063b3c766938b0a3a26aa133c19b059e099c48f429986ba0e8c0cd42958aca0a0614c819a84ef01c41ae8ed484e701c430d86c706ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dc1ea91c92032039c28386491da9141e65282cb0962141c2a9854d092a125c747828f126d1afe14e806f0412084c63345078aea0d3c5aa429d8a0e0a7402a90c51af9141e14e83dd0a0e1afc78b932905861fd44198e648d7f40646be80dd2566391a283c29d07ba141c35f8f1710fe3c0a35fc05507aa028c1ee86bf2a261f8472f46bf87ba01748d593ef0d7e110c78c887f1e091afe78a887f1e01170e3f28e98853b015414e86bf0992170a3a1d0c907aa028c680873519561a2e223868a8b8743146c644c9a752012c1ea91c9231215542e184c909a2458c3318665126a174c2d587430c111afe14e890d0d7e36343b0c64b1cad1afe02a86bf00ee43141ee8d7f18c2212414b8d8e8d7f43146b942cb8b5654f4258429d921a015414e93a901461afc387901901ba36041d18339057e2e3c1658b9a8d7f395c7258673291e395411684431cb10a761ee829d240e16de72490a91c99141e3e78d94853b360c43f8d7e80ab0a7402a85072b0a040a14ec50700aa044c74f8ef10d7e394c02e8cb727de46ac3b98eef1de61fd414e85b68d7f012c125450780ee015408985071d3e215c3fa8773196e0df6729804b07a2028c1ee835926c220dc08184830a760df421684350d43338c77983f521ae0d7a283c0550226141c03b83d10d424e6c073850900960f440518ce31b123bc432491890aaa3bcc216836b22ee12c425286bd0cb91a860b291c91de1141e0898eb10226141c6c48ef10c92473477990a527fe1fe42dbd3451de9141e08982199b42362476091cd0ec24db202ac11300aa3b3a0ddc8570a862022095c2190485044e095811300aa4acc0dd8e991c8e0f4406e939a8377215c3fb881707ba0d6424592690b3206ec1e88507228e0b06a898e568377122c72680dd203205ba095c11300aa0f741ac88570fee1fd484f87e702563a646be92af25a63a9421d85471d46451c2de81030d42120c242853b1d4e3a8412f91588257215c3fb8817022601541ee8359091649a42cc81bb0a0e1474a4f8149097618f442b87f9214a1fd43f387f70f120f741ac91470b4e363467486db04123194969800300f215bc202812b01f6045c1604507a39246242aa8143083645e432e41bb86b20f7442b87f709161ff485587891b061b6c957820900063b548a393931da63aec9ff94811dad044e02a8843022601540dd8e990c96391a0ddc3dd250e1fdc40b851d00aa527c20d93690916393462a85b682270f7494387f9214a044c0dd8e970a0e35f20ddc3dd250e1fe485287fd21561fdc3c488170a3a527c20d93430a7606ec6bf86db0412000c03c8249032a4daa33ec2031afd06ee1ee92870ffa1d4c85587f70f3606ea2dbc3dd06b205be8a38ed282273aac0898d8280ab01540b787f286d716ac39a83f10bb20d7c17f86cd09363d540ec416f87ba3a7c02b93291b121fd492d8773196e394a02ac05502de200202ac7f310860f7494387f70fba14741ac8055124600041b5853b0f22496c72386bf1cad01563f983dd250e210c3ff87990fea1f9c3b987f70f12205c28e83590f22496c7238ca7194616dc72b848b029249a4a4f91c90d7e12ec0b2853b0cfa4ffca0e8e5b0002000c63d80bb070a47dc02a85691fb11e463f983dd250e44843fa87e70fee1e2440b851d06b235f43c88c5b18be122c0a49269293e1afc25d841f083a14ec33e941d0b4e1fbc0008003101e0e149b591f7269d210e1ee92870fea20ce3b981e48fe720cc1ee87f290670f7494387f722421f748ce8e971afe4fa40218e4904960b0a40cd3ed1ca520062da82c327da391a3f9c87f1d611fae1d18a148fcb21fc74b47e190fe39723e7c87f1b251d3e0f281ad0e9d1f0e089875f0ec61e6c8558753037504960b882bf028e04923e0d3e30fd6164a3ddc51d0c3518e684f91470b7a12b456c429b8a3a098619c8baf173644ec5d441bb84064db40dd8597049218e414d8261068652ca038ca63142a082403847b781262da23d5c7fd21560f5c101936d2a2639c23aec171040a1d723d1c3a31b720d4c5ac46e98dd239623a6c54106ce427c3a6479187ba1e0494391211b191e0602b82c31af64fb46e94757a9624ca23a6c5a12822451a12bc3f104ad1d161b183a300ae0f746d7932906721ff4855922b175e2e6c9198dd48e6b0fc439a473f893a0d7a36ac6d50ff91cee1a7857514a916de72c8cb71d49167e1f9956a8b3b0b0c9d48ebb0672449476a4253844a18b20f9c51d07ba0ffa032c02300ca07cc0e8416f87ba4a1c3fa87e70fee1f743c488170a3a0d640a48253091649a4a4f8635097616742cf85b706d600040018387070a4dac32f816f1fb11ce624f950a8e6b12742d9835e8a8f16ac8e48555153a46242a3865c8e5f035c9c7470f85863b4a384c2c31ee1186e30d85792ab51ba61eb8e472456331472546d98586387a31bc637109a418421346d5a15648aa365cdab24523c1a30dc6a9143e186a35fc8172392050c934848b0b3212ec34e865c8d73363c9158d8083170a44145818b21b11aae052844305851a969dc85de838f071c0f246958f123fac092468f8b564652345c3d50926148ca4c921922b23f5a14ac0dd052919ce28b87648cdf0f54051866d89260fcc1af466794ea2c3a32dc6cb2929196635093bb273919560b6945286f316841bc464b87a2) (ReplayFast.packedGroup 6 0x143c24292b105ce1ff43fa8dd921561fc4031820306ba180ca408e2286bb0fd412182250caa3eea1a2c34506fa011c0dd807704ba01541d0829b15a210b42658de319363904052835c899706ec14d853b07264ad43fe87530406164a1bec25d00aa0f7485488491c410d1614f81bb068a011c1c992b10ffa1d4c287825d00aa0e8414d8ad10a764e2c6fc83a1072615ac49185931826013c0fd84670d850d161c9829f25621fdc28782e7090a097402a924f1c410b9e288919c853f097414f82c180aa35a214fc25d00aa215c3fb87dd233a37b48628df285370f3c4f941bb8376015412e8df6816b02d4710428190ae1fd43f387fd10760e4c1ee856b0b36248c8e085df09ce4baa12ed16f0502136c12e8d7f09b64314758428187ba5002139c60326a109761c983dd04b9098629492a284bb4dc4a37422786621aca0fbc03d28dd07ce29d8972839f1ad43a040fb8a3a054ca2340b5a18a35ba04ac5ab099501c601e851b158101561c98055012a056c038808d8086284a038c0fb011a015404a815b07aa01c48e480b501ce215c3fe90ab0b3901c607d808d00aa02540ad849907aa01c410981cf1aca18220e7c3a304ba2d72038c0fb011a01c410983a3215d023602a809502b602340248a12811b03ec9598055012a023474685b6811b03ec02a809509320f541ee808d096201c442b92830a0d0236959808c81f7015404a815b0a1102366b992831c91015602a839301f602340e792b303e60f5ca898e5283e71c2474a41cf80aa0e4c07d808d039e0d3477841218672045e0f281138456498a02ac39300aa02340e780490226045c4a987451d9d045e089839301f602343c08f708227073c046839300aa03ec03b8ef12032039c8c4842d086a15541e88cc501463624671864922ee09c477986a10cba180c25186d681f716d407d82c3011a206207dc08d1d9e4fb4046807706f902361c9808d03e6073c02483dd06b2044c09080fb24b6147494387f70ffa1fd4855877303ca395c8e483d712a6050c72586e9091e39540fb8485053e396a07dc08d03e603ec0e792b31c9a0374aac408d83e603ec1ee83590726215c08987f70fba1d341c9811707ba0484037835919e6089c0ac808d01ba3932113ce710d9616844ff8ec283e703ec0e7804907ba07cc28e839307f60e8c08992b3044e09cc161912112a609846c0427380921c3c4a983a307260a6c75d41f381f60e4c089811703e61fdc1d1839307ba0d6467982e702b218e208bc39327d903ee07d81170726073c089812107260f7428e83fb0ffa42ac1e882730582151ca8986e884e70e4c421411781f60f440e783930226331408b422781ce406472b411787260f7494387fd2156089c95781171d8a151c76342279b1a151c35c411787260f74883928681f7073c07d88570fee205c84f87bb07a20e4c0898cc507264fb4a898e4a81f7215c3fb8817213e1eec1e881cf0726044c662812110ae1fe485287f50fce1fdc7f5909f07260f746c08cc719864b4c36d8209000a01e491a80fb022e16f496a822704521f2a0e7c393039d0866242850f22324e0a0e7c095256609cc2a58e53068a037410c83dd00ee073c3848281245242a428293f11edd073e2da82c3039d0d1610c8095256609cc2a58e53042636840dd870907ae0e8c8548b5d1b6a47347ff90a5068a1fe424786031f5a100210cd2b304e6394c325804b012a09cc2a581bb1de2254c10c454b9d6209ce13992b3012a0f742a58551250e170c3fb87dd233a010c76989530f55170e1ee851d26c515462a583dd250e1fdc3fc87dd214a46748e68d828a9715442e1862107ae152a2e1c551012a16d47249229058618d479c455187ba4a1c283cd7f22423aaa139c50704e60f4495985510ec2544c04a804b12a60f7494387fd2156080c9b68e4a8aa3141c139809507ba4a1c3fe87f9215642948e68d8d0096254c101936d1b01141e95982730a0e0f442a5d5131c91141e1ee92870ffa20ec283854b298a369a2a5d2af1d6d141e1ee8095250e1fdc40b851d00ee0f447248eb5198212c42d584a10946488c11d427387ba14749b192b30b6a141c2a586050aa209cc06e83a114cd09ce1398e6e8aa309cc6d3454b8a960f74ac286428a97025428383dd1aea168432c95411b524f146d1450790ae1fe485287f71fd60f741ac8c6504121b6c03c865f0ad232f40028115022e4d840819235044e1224243853f05d50d167b980571ba90a762d88538828f16847e14095828e025402a881321910976104867c828f0f7404a83fd0fea1dcc3fe90ab0fee1f447f5909f00aa0a740a383450129051e9d48049196e0b9c19c936d028e09721a2c8011d310b9e2da8ebb0586392a12ec1fb1faa0afc29d92d504ba0b9a14ec29d2506015c755429d812a16d403883dd07fa1fd43b9805507aa170c65b95130b6d01c61a983a3042601c4a968d9b04061e8a04ac055053a141c04a8209219214ec3e084c91d463bec2648ceb27523b1486980770e8619cc77b40958a0e0a7402a90c90a7602543e18eb4812b0154283829d00de432429d804b00ee2e1c2a8854b201a039c04a83451d523ffc763434580de084c1048077068a1f0c6608eb91d1e558a04ac04b07aa0a5c2588291051e4c4c04a81b5019618aa283c29d0d7e015c769806f0746082402b80552752)) (q (ReplayFast.packedGroup 6 0x100206cd45b0ffa20ec00b805507ba03620d7c6d10ba5069e00b829e81f30f4ca0b405f80ae148c02f80550726015c249801707ba215c3fe87f510761f9c07c8dd91bc6294497840f98b6a0f741f980f90586388207cc56b0b361a948e040d9a98a37e202fc0550726137c00b8057094e01dc1ee80d91bb2378ca0989230fea017c3f391c1000250749688545084903662918493014a1b641f983d30cb643541af91bd08e610ac93e4017802e01741c9805501b24fbc6fa40d9802e0e4c1f880570926148c9d9401780ae005c0dd805501b23784081853b0a8255a46ec40d980ae03e40dd804d01b214ec86540d990ae1fdc84f80171faa036207cc055002e0b0c6f64017a566005a030c443004e0fc424985ab07a654642a695610a461144266906e802f0e4c1ee83fd0fee1e2402a81bb00ae005c2d583d300ee37d403084b1092e125424c80f91f1231f46f58119a70a546207cc0551bcd018602a8dd6802f0f4c24984430962009c00f80170052039444886031bca1484291888880af4acc02a8dd7034e018402a92af1bf20d641ee80550376018450b87f700ae0e4c037851d0fea1f9c9ad80f91bea3ea46fb40f981d203e429586030a2103e653083a3231215542348a7f0afa2a1202bc05500de03a406b805707260f7450b87f50fce4b4c21d87f70f1214740dd81b704121b6c00180f90c164f1493f816d26d6379a07cca67150628742378215055e0aa45488a59148e0d0c402405787ea0f741c98a170fea1f9c9ad8565014a01dc0dd80550b56015c63e91b12312155424e84b480c30b0402a8dd700c2069a077c6a70a7e16e2030c3dd07264a1c3fe883b00aa53146fc839307ba4a1c3ff87990ffa42ac28e805505020d641ee80550376018428e8393250e1fdc3fe90ab0ffe1e6410387f50fce184c41d94c506260b9c40b80f9075a169c0778c79023103be03b814318fa37ac412818313f618b401680ef275a483208cc3450a3a503425d863d023210746f641198c221d6c3c2885b02321ab207cc05518f201540dd835907ba0e4c94387fd1076531418983450916121c1d5835907ba0e4c94387f705ce1fd43f386130ffe1e643fe881f21561f747f5851d09be01546f68de7083e060c9e2862d1bf608941a1824703fe0e0463d81a5023203e43bf82eb0f7e06bc18b8222870312b425594a90b160d9a08cc34318f6069407c8118868b0d346fb42eb8fea1f9c30987f71fd61844175937b1016088c2209402840f081c19f8247044a18b40b68183104a0692189d2870fee427c28e85b51ff216849348659062618147108e450742149c60a43139bce4f146fd406180aa01846fa4281a7120ce412ec16d04a7094c122406187264fc402a87f700c237cc1ee863a80c301540308df2834f01546f9406180aa01846fb40d980aa37da030c3590fee4b941ee805503760b9c3fa87f10fce1ff440f90ab0fba1ffc1408517072603640dd834d0b4e16643cc850500c214142d38517072601541ee831301760e1432f856f087e10f46f6841f034e32741a182490b02161412e8366862714142d38517072601541ee80011bda51447e98313068609242c0858b04ba0e0a189c05519423274283406183760d343cc8517072601541ee86fd0c06018463a8c7101ca37645418a67083e141c2378471070a2a442ff89e680c3180c3cc839300ee0f741fa87e325e6018405d85650bee17ec119921500c60fd424285170dbe13c40b680d50c06152c2a38721068a161455640618c060fd497987e30a2e0e4c03b805507ba00040308fd307020c4c3308c790a0d0e0603183f502da036c06a8225046648541c08aa9154e0d14237858b15590e060ca824480c3180c1fa92f30fc61bf40dd834d090a145c1c9805507ba3214641806109e24e2436f8e110df609ca030c05f00c2018c1fa84850bba145c03b816d02f6151c06d87c7046621b490a86e3155e420c2fa83811555152e03183f50c06121428b8a83182a0244554854709e22cec36f80cd24b1151e0b6819521ea036a06ccc571ace03a41fa80d70a22180c2958d7114c20d0c1d1824914ae15540fd85f301b253740e945119506299c27583a28503145c1c98401072601541ee83590a220a04a368e3c8a231ff441d805507ba1444a628e3c8a2301543ff87990fea1f9c3fe90ab0fee1f7428b839303760f741ac82e724224b9464b8c991ade390c2d3834d1c42141428380bb070a15bc21f843d034e107e2a2841f06cd141e28b800100c2017ca28841f083a069e30887850f8e04640bd8335034d1416103833f049113ae54e84632311139e1e986030d1d136e869804d265a522494844b78a1e12da265c1e1164a1b0a02bc0571bd912d61fd9174891316bc39f43fb8b5a52221bec5a52925097638a871709d612d4a4d413182622b3a0ddc25d00aa06ec6f443459542024c55341bba50606ea173c4890ba106ee0dd805504ba35a214fc0551bf106ee959829f037609741c9805507ba0d1417384cb008e0f3c03b83a115a2106c28e83fb0fee205c26d84b106fa485a26dcc771bbe2ce407288828997011c1d08ad1083627d46eb837d894e01dc1fa882518fa1162173c34506fa0a7c0dd825d072601541ee851d250e0b9c3fe8e1d2156080ca408e230c06149c60a87b715050df60dd85ab053e09741c9805507ba) (ReplayFast.packedGroup 6 0x86c75f834f01ea29e4323906704f6446a10dc04301be254c77682830aa6086c53c904120ce4e1c88d4283a87a107210dc2f906424e1c11b40b78c0601f413580b703af15d408b40f59f363e8428980c0816f010c06f86030da6254c07a943d016e2c34323904120ce2aec0eb40b78a5614ec02e83e9000a1ec4115877b21561d4c77680b7050503d602189530c0614ac06f86d30a7601741f480050f6208ac3ba877b1fd642ac3a98eed050607ec07a85db161a41040d581d7057a086a141c2470b2e0ccc38687111806310a07ac00504563bb405bcfd10eee1fa426e858517de2fd43808bf280fb0f5c02180b701be050c301826b06de028c2d5800507e2123c39a835f093602fc9c2853b000a03d430082251fa21dec3bb87530fd24cac21d807d0cd6165c1018eae81eb14d482e8531164a00cc14680f480fb454c3698005044a3f443bd90ab0ea63bb4141847d023601f407a8b37248a18aa141c53b01263abc10182470556165a05fccfb1a9e356c989851f0686089405f426b8c06010c1eb80a30b5600142f685e906ca1a4c1358283087e02dc34986f7050e09e4108828907ae028c2d5842300860f5c05185ab0bb240bc5ad8081012211044a984a122ca3582220c4a50a6e105c019443f87ae010c05b80a307ae0d9427e849b0b56123430185e90d2600141358283087e513c490847908ee0474817443f8bde0014049843d9d5e080c1158b3c850719941b783d70146472480c865d29121ac40e98423012641b4047847f0902103488a426b81460f5c1b286930c060dbc02186d3016e107c14189b10dee048c20e827912a609ac5c58ebe850716ac301842306ca1b4c349848f0de2126c27e843d087e2c3482082d306060a0a21fd15308ed10f6369809122a611ec586904105a62e2c1818ebe88471234295441f8d2619949c285530936103c20986f70a5609e483394c108ed1076a7084a50c32157a205ccf1237107962b284dd0fda1df40f243dd9c1a0eb6101805d07d24e8a089c1130f610eae8af85fa871305bc437405f80be081a1c3c603014604cc5ce83f10a550e063019520868b029c913835e862f144c3b2405f80be001477443138686147c5ff42c1a9063fba14fc40f082611da141c603069e0a7a099cba3173628a436985cd0782412c04981d2816b08340e284be80bf099c002805f058202d4099828285d708241018d9e85c70f0436b428387ea16ac97983d70962142480685d502ca489c141958320ba032c2fd413387ae12c40998603000a361c10480051d5e47343b190ab0aea092205ac0b503d90b0602f83d70b560fd4052800527fe0b0497985d5257a1bec0b783c10dee335c53942c186de0f5ca89805f03da084c02593e127fe12c40528005020608241cb8b430582172417e934304be2d042358b4703422a7a160d44f169e0dc45a282c1168e12bc77242c18b5614ac2378a73091a2d345378d5a820700146c3405f87ae12c4002805f05820b8c1eb84b10b560fd4052901901ba175495e8cb90aa60f0408186d68583017c1eb84b1000a0b04171c13301770e8c43480ba82670fd487d946902660592160c60320320d3c06e83a310d20a7e2ba8b9a80bf0f5c0029513074621a402f80ba853b2ec42be8bac8177084c5a182091b663fbc6cf405f87ae4ffc25884830b56001405d805e84cf00146f8422987ea02942f78129066205a2110c4b1003a1a32103c0051ca107b61e8850907ea0294026957d0aaa46242d5916715de46c432e840f0c060f0436b86b1198a074c0ec84a5036207b413f82148377204483481b30a7215c460581d882df0a1c82e906a817702ec772410387ae16ac8e48603262e1ad49ff92f30baa4e142508164817747240a1806f10d20014766803b071202ec3af853b102e1e1c32e40bb8076439c1c440b5869a192c71a405f800a361c0028df124b63b3200bc5ab15dd001600b916f072649ec00240578aaa06ba002c01700ae02bc0029511002d015e00b805f015a00041ee92f50fea1f9c1c2843b000a318462e814300ae005c0dd81452a1e35f41e6826680bf02bc00b405780ae005c8b78d83000b215c05a816f002e017c3fb8769015a000400287f50fce3fac84f814502a2054c1ee8359218a50dc6708393017615a41c2810326c105be05a8207002e05440a2839300be0f7400b946f00024bd43fa87e7070a0e1c3fb8feb213e00146668cc90b6a0d642b4816f0207168408185bd044248d4205853f0cfe08a48fd4207a972017a0d3d01f242902d61c981a680bf4afc02f90c500be02d400b83932a56069e00b83dd161503660d9829c816b0d340dd40a191762baa02fc0571da6015c02f807707264acc00b81bb07ba028475d81511615028676a85ab2a32154c2a683d3199e393474784b080bf015c1c9801725ea1fdc3b493af1d9d015ea6c8017834e4f9400b40558d6e47d200bc0a101b2015400b85b500ae017c1e681bb218a10c407482068143005c02a80d90b6a015c02f83cd06c6129c0dd81b7218a10c47d280b501d20b74302838b014229c429d82090ffa108c50e90ab0ea6201c0e5936d0b2e1d649eb8a4681b3017c06c8057079a005c0dd8055218a10c40749189040f0b74302856b27162a3206cc0570376005c02a91a11c85017e02f805501b2387402a80171c42145c1ee839305c6))) (q (q (ReplayFast.packedGroup 6 0x2de00283ad1d5d01f603e805f017a02dc80c834d01cd02de02f826700fa462454e80bd000a0d34275846901c602dc1e7800519e2468c51b8a311b9e1c4408b40b79d7e055c8c6407d80be01f4133800523763b3203ec00500fa0e3c766407d80fa00147668fef1d5d01f603e805f016e00141eb92bd0b5617542a980a30a9a35342bd8f952392050c02e91db02f21de43ca949b01fe3e6a05bd01900be02f4073805f000a02dc07fd3ff02423afa05bc05f03ae0f5c2d585d5257a472402f80bd000a0bf417f938720ba0eac1f8852b06263bb203ed01900be02f4073860300be01741f4800500fa0e3c7b683430225017e07f838b00be2a7412e405f81fe04e42da805f000a0e3c79a939f0ece1fc43b790ab040602dc73b886900c60fd47b285ab048604dc11285fd01b6025436f816d1ece0f94242851309e104e600285b500be02dc07f838f1eca39dc1fa8d2710d24ebc3b68ff50ece018c0a9876f21561e540f28f6d02f63afc3f880a90b5605ac09c81e71621079628f810283b7011c1d0829b15a210b40f240ff81fe076c12ec25d0b6a017c135c0052346361a12ec0b70b6a017c002804707420a6c568853b085a0f1c0f2c3cf0b560fd4258828525e61bec3499247244e12920edc0ff0b6a017c00291a304ba076c7a491bf1ec9076e00285b500be03fc0f28ebf03b63cd40ffc2031591076e00281da83cb00142da805f01fe079420e8063016e16ac36381ff1e6a0fd410181ad1f8a4e7c3b790ab05e61d9c3f88753007a001441782430b2a0ccc112866b14961d247b3850d07ca12141ae41ff800a16d402f80ff03b746fc75740ff816e16ac57780b70b6a017c2d5800501fe3d94744803f015a468c3b7876b1b9242ac80980450b0e14ec0ed82731d7e05440f3c33907ea02a456482450b1608942fe816b15da1c8c58d41db8a7600141fa85ab1f360d0ca40824503f608942fd81338a6a075207fc0051ca203fc0994139800a3afc2d592f30df61b7c7d986eb0dce3d9c1f28485062e144c2788f1102da096c09c417b82a6349469486fd0b564bcc2da82d504e61bec37586e71ece4e14926917127ea100c31e85a723fd03fe00285b500be02dc2d583f50792079c054826b275e1dbc3b690ab0f2a03fc75f833905020914289822514963d9a07fd3af0ede42ac282876d1fea1d9c3f880051a4a34a42d592f30d8e09cc5d78a3517c21bec04986df0dd61b9c5a58f67270a07fc1f284850a2645c49fa84ed09e2100c31e85a70b5203fc0bd81da84d702dc2da805f000a1d4429d82731d7e055c054816b15bd079e2da805f000a04cc77683f50a3e018c0d2c153275e1dbc3b690ab0f2a040e1a182452402069205bc0b70b6a017c1c781e7072e180c002813702060a6c29d89611d5d04de1c780051eda3cd4101813683cf02dc1c586030b6a017c0548005153a3d9473b8f6d04d6147c0a98343275e08943b682830c5902de2da805f016e0aac0f3800505d6180c00291a31b9e367c09bc03d026d079e2da805f000a39441b780050376468c63741bb879e0fd405285550b5617641e09189085a01348ba81bb03cd0aae15580b6878f258473542ab874216d402f80a90556039451542ab800a0f3c25883f5053617241d0860306de02a451582ab091e116411480f4855702a4a3d94d484bb36cc8df8d9e816f02dc099c5b500be02a407483a3145502de1e386030b6a017c00281e5016e39441fa80a50c0616ac2ec869d04ba0d3c2ba813284bb0b84002860300c60fd415584b1014a01141b780a90b560974123843b01b64c4c300843f095509762d585d90d9a0fd405283c1000a180c03182ab09620dbc24d825d197e4c4c220425d86de00141129031291210f46ad863083cb0794054841d1ea23d2479a92df02a6147c1a1876f0eda42ac3ca825d034902de1d783c70c0616d402f80a9000a02dc72884730c0616ac235852b00c60b8402283b7075e0dbc21d900901b64c4421f84ab0c020cc423f86f70c4e185421c44ab8a6a15dc098810b21fd11fe170836f00da0cc405f9215247e074a21fc17f03020b8421f8f0a84d709ac7b6446b8152001423584739d7e0d3c2ba81511bb911ae1d7836f087632fc98884418312061c1709209087f531ca20443b800a0894818843d08763db221ec26b087700fc211c0ad0ede42ac3a982430b1616042c88bdc816f108c05b43c78a76180c2da805f000a0f1a211c0630555107673b91bf1cd50f1e05b806307ea0aae3a88f651eda147c1358153275e0d0c112876d01b60a0e3ca90c684d734bc7b2424787ea17bc114900883cb46fc9cf82031eda0f1c3b740f584fe198c6ad9313023e29e205bce89284e39da03ec07d016e03d40f2421b800a3d4419d811683cb180c0eb40f58c06010c1eb85ab00ba0fa4002942312a64f842ec852b05fe1af407a87b10eee1fa4995843b017e074c21e40f58a56028c02e83e9000a08942f8835f094a104c05f81d31d5e080c9d040bf8126023c23f40b780fa09ac301804307ae028c2d58735016e08ac7e8877b0eee42ac3f484dd07ae17641a786d70aea191412385850b02301a05bc3d70b56028c1f8835f091e180c1b7800527c2050c05f836b1d5e02dc0f28600816f080c02e83e9044a4e8203ec26b0c060f5c05185ab017a001436980df028601f405b85f106be) (ReplayFast.packedGroup 6 0x2ce2135c20304ce04ae0b983df029244749ce87f70ffa1a54855812a84cf431471341c984ce01c400981c9030618b411285ab06d20f3c85e8e18839301c4009807707ea16ac0e490bd273e08943b493110fee4e0422c8f5e8393080c060807707ea02942d58c8b1c3238a471383cf008e46c41a2938303921fdc3fe841b102e42ac25b94810d3a4bf4717421b8a3a4812103c3d30b561b4412e41e58a42145c7c641219a7a27f467a4071802601c479e8e7d040608ac09081e5290209047bf833927fe3afa0f2c1ad04061ebc3d6879b1fd61dcc7ef939703ca3d6a090c0131e7a080c55a8e2480e3004c038821b1cd2080c0908ddb00864ffc14a93e1170e3a1c73081431cfe1484a40848b04ce1ebc73a881722564da2090c1ad040e04847e2421b843609ac705804327fe0a545c38f471dfa3cfc2908acc84d70f8ca0094d71e7e4314799421b8436028c1eb820307c606b4135939527460a6c3d7800110c5086e1408c6304350a060d683e3053614ec101939527461ebc000915480e3004c2d580711cd23cc4115833907c64ec4a47828102f23bf41eb83691e8101c600980711c9d0a060728a230f6a28a2038c3e300260a040728def007a02b43b5876920261fdc2799551050601c46528f6285074314a9d428181460f5c140826b87c60a0c221887f04d50a0e1f182830556123c133851d159a3c3a155c26704d70f8c1358f5e85034314021828102ca4f82140c3d707c616ac1b48280852b010c4a9428390fe3d72140cedd04d7080c563426787323fba12ec03f07c60e64a0d941c84b300fc1cc931a84871dac80984f280e316ac73a8f331eba01c401e90bd1ec6089456086031496143c7af421b9bb6386491b8e0a840f39d41cc925083cf41742fc41e5837a0a6a0c8c20327061ff4855939483170f7c1f18e8082af0f3c2d5834514e6063a09cc047074210b45684125857e2cfa08bd0c301e200ca063c3c1209503061e98499096102ee3ba87891dce3e2474e40618162017e01e8eae802700142d5801300c2028c8e483d70092050c02f93a7170e0ee46528ebf022e02ec67d8f271e5a040c28c80c11cc502ee0098061022e017c0248b87194a0d3c00285750b56028c1eb83b9274e02ec0634117809240640518259197201fc1e140bb85220a2c6aa818f0175031e00980612392017c0248b87194a0d3c00285750b56028c1eb83b9274e045c063810389624dd416540c79d16063405dc1731655018603082668027017c00283d3002602ec24c84b11ca102ee0028eaf0b560f4c0308013018e099c05183b9000a3944258849701763afc1688125027208046a88d551e4e0a5c15f8213020502ee5c3804b017504e600280c700c2004c1338e51024a080409c8cfb19ee0a5c109886918cd04e600280c700c2004c1338e511d7e049401c8f8910b21e2a092c3d30962125c1688ebf18de31b46cc8297057e084c175810390d203d61d18b52818f004c1e98061000a16ac06380a300860ee45c382951cd63a2c8628ebf1cc639dc0d68f890f3a3f7a063c0051c1a0b048628e1a802702f41e98061000a03d4247801304260bac063815b01ce44dc0ed40c7800a0bac7068e331ada00e41cb9378802712641e98005218a099c021815b12a6359475f821b000a004c0208ecc802701741ac810324861dd40d6822b0026031c075929a820701741ac816d0dba03ac3a740f5817a0f4c00285ab01ea084c17581030772028c07188768207001407a82eb042602f40c680e7140a05e40ab40f587a6018400285ab01ea0ee405183dc81eb018400280f51e4e38cc0218139170e1dd475f87891fd6049207ac06101ea282400283dc81eb001475f8005075a003477f406184d6017c0308005218a3b3204cc17302f2398a030c061015203d4072805f000a16ac04c8ebf02a20ce49928b7f0ede42ac1c791cb0a76139c1a7873b1d22520428c858b14ae11bc52d4099aa3214ec98c803f000a081c8eb8e9c80c302a407a80e504d6017c524800503ce0f4c03093250ece1dcc04c80051d7e054405480e500be040c09c8e8a82070f4c2d583b902c221d2030c3d300c2026624781e480c300fc0308e8b23ae3c9a030c6d10b560f4c1b7804507e20ee42498191003e062c030809881eb09ac02f8a49000a079c1e980a900c60fd425886ab0792126412180f51d7e181c967876f0ece1db48558fcb0f2a040c1e984b1092e139c301854d0aa62b12081c25d1e5a1464081425da8c653c43d940f587a612c424b8495015216ac3689519194a175c9c2824701e9090e135805f07a612c424b8499092a2924002803f03ce0f243558cdd094e16ac6aa8d531e4e02b41c79385028a4bdc3b7876709ce54648e590ab0f521f547e587e70aea3e8475f85450a7a52047d382bf0b021a7ca8f91eb0705079e002954b03ce46ec73541e7800a342466e803f07a6129c25886ab09323d2c77f83e5266e051484587672112472c0038fcb0fce503c2a2853d070a518c34391ea83cb46ec74541918926148c90c811b08aa140c0c8850083b721a43f541d799b6335c318417b8e6a15820abc3e9000a372c7938f4b00720e5c3ae413980ba00148ed8cb71e4d04de24282ac824314ec14d40b7879e16ac8b385d50bb2180c171407d8c06076a02fc05f000a3b9202fc07d016e017a07fc0e72845)) (q (ReplayFast.packedGroup 6 0xd41c084ad093912d675f8e131d8607247a9402594d6290c5368a550cf61c0c01244ad8b560a7c32e80e887030e2c54e8868853f00d4009853b0aaa0e8c4348381095a12d41eb90190a560a7c07381cd09621e0c257429f806a12d429583d7257a028c009853b0aaa12b41c08869074612fc33283650d260a7c9c244bf976a12bc6018bfa89771e0c1b244b78962469c23f427784ee29aa25ac0e9006a155443483a3093909961328302895f306c60c86ff182d12b67bf8f871b8e3d8c27c8f8c88ff0fd44d8869905a60a1c11a8866887b322c6918d391a7a10f46a0443f86062e2c21f4381806a155443483a308fe07341c0447f8b5630c401a85530f1e41042aa88690a76004c2d58a9b0df626c4235847e895711348a9847a894b3afc7098f571d863d4c01f93212859127629581cd14c111fe181843e88e7043c226446ba0821e3c5c5443f9d7e384c7ab8ec31ea610f601f942c887717cc83482af1f7a2fa220ecc1f03ed104ea3c83d706d64722176c2730b56074c8d6904120be0bb417c865d289e04fc4128a7c8623060c188440f8b564bcc2e986cd0f91100e24d84c487bb22440bd43c7855e51021e0c163060d0eb607187a52a0e32bc3888a98870b2c2458d871115d90e0e820867703a50b961728a3686cf41a440882151f7a07a430042ef82c60bbca7a42e3811e0b8a16bcb9b17120b5c5c741cf81e6096c37381ce86bb0b6475f4345803252b218bd069055e03d2189cae515c21c1456e430594b22a443838a9485e72a4c548870d14b10b96514870d1471031e2e680c703a50b8e049848085b72bb457482d715cd0ab6209840f08f506e652f81b914ba296a14ccbd317a21c345ce4297893a48e213bca690dfe29b213aca8f180630fc3818c00847714ac0748a30839f073c8cb8740840b3afc76183df0ff62c2c70a40ed81da28720fbcaf3046e17f2042ca41010a0b6c1728a3e81eb204410a8fbd04e902568e583671c6248bc719407d95c629ec56a4071987a30e43838bfe806b00d403e406b80d60b4c0358279063e40ac185406b86120c1c153902a806b004c7568095014601ac2218071002616ac07a8b872a3200d402582130a7621a41d182ad28e250746d840f580e2004c6c280710026025403582130146110c07a818b040a0e7c43f82e3193e004c7a983a303ee2d743018f6281eb01c4009809500d6084c03b83d7018212c413b823b07be08141cf887f053203d414b86731a3503d607a8f52853301ac0608077012a004c67a82971e1d08ee04a83d7096201ac060827700e2084c051844300ee004c7618f1f1a82082414b839f01eb0afc07a406b802601ac75641918d320b32095c3390a2e4382035c0710026361404a812b03220fc49ff8071002616ac14c839f00d63e1c101852105e501ae28e83d701460d7c24d8077204a1fdc40b823b19a601aa179c34321c10a6643482f31f0e0a647ae42f3a04a1fdc3ee916b1d95064603880131b0a004c0c88eda853314849024191812a04ac9ff80710a5614741098205168d04ae0958077012a0f5c051807100260a646df8d7718d606442478d97246e36c40258b3907164fa20c8c01300e235dc0c88dc085c7062c74082c1841201449d1412b812a0f5c258812b091e09dc0098071053236b46cb82bf0426080c59f429985e6004c10083051db504ae160809507ea01c400985ab025636fc6e08c6b1b5a0b8c03b83d7053104ae009831302560c5c78e86731f010c5e0958201060904ae7ab8ec31e12080409543138582004c03b809507ae0fd42d5820105e60ce41828d3d1f020d1428b8fb707164382182c33920710bce0098ebc85330d140aa934305323eda171c6731b2d0b060098071058251c443f8db0858301c4109886907460ab61008b4285573ecc9e582cc850716ac30187e3202d016e02d8fce812b025403e4281944a289c16b8a28812b004c7568071012a004c6c241f7867614548704095802637bc0fb809500e2004c109828101c6081443b8443219e3a02140c013014a110c76e409580e202546bf80950502004c79f4281812a0a040098e0a850302540098281219e39a2140c09500260a041418f408503025400982811e660f3c0528d0700ee16ac5398369073e004c04a8efd19a21da43fb83cf0b5620842ea86031e8d0a0e1ef942885030e6c7f241f7873e0f7c0fb414d829a122c4154095812a004c76d421b873e07da04ac21b00e20254135c51d273e090e85390f0812b004c9cf876f2156080c04a94811b8d086e0098dee812b4e7c3b487f7270637041828094834b06b48bd407180e201f60098ed880e301c462a801300e201f470581a51e6602941cc8fe51e7e110c7a081c987be535a0d2d0c500ee069477e83f50b5602948d88d071e7e053405787690fee219424d81bd80d60a6a0d2c3f51a0e01dc22c407d80e2315403e41578a3a069203ec15700fa0104121939e82af01f4038801302ae1aac10d8e2682af231c714407d80e2072403e801304d64e7c3b790ab00c6527403b83f5014a004c2d590bd04065204112862d262202540c38f6302ae0a6a03ec01300e20724135807d273e1da43fb876f0f3e42ac01e820329024e047c68f81037a139a03ed39f0ed21fdc3b790ab094e080ca4093811f1a01f47af426b80ee02946458e191bfe011c1358e2915b6) (q (ReplayFast.packedGroup 6 0x6c07080a5070216ac103817a81c300d42d580e105db0e8c1e785550bb10ab64f089f7034227c2070c035070216ac07080250cba038c5154025806a52142e580350aa615341c0801b036e004c2da80e3004909d60ed822994c6074c820858b14d10096012808711060d92070d2bd07ae00d41c080e083cf534c9074169850e0c9419081e6813f0e8c3eb401b8036180c01a85ab194a174c98b8a9b076e0f5c0e892f302de1b9c9c28229022e05a404f8723069209ec156409f82d200d400d86030ba64c5c1db85ab15364bcc0b781d10dce4e14114811707ae154ca3b8ca5013e0f6413a84d5055b41740944275822e1a0422e8345083109769c382ac82d300d400d86030ba64c5c1db85ab15364bcc0b781d10dce4e141148117008a0f5c0b487230e520d1c861825b012e0394088802d082a104423d4111a5e605bc08b80452186025c1e58131270e17ec14980cd0892044212dc31b2429045e022820d038a045ca634169806a006c30185ab15364bcc2e9931703a21b9c9c2816f07ae51dc652809f07b2025422b845d0e91025620c825b0129027e01a8229008a006c30185ab15364bcc2e9931703a21b9c9c2816f07ae51dc04f80e500c6027412e874908ce116c08e816884bb039401a9385057211b423081698832046c12d920d031e05a204fc0450136027c86142298b5600d400d860315de0e8c1c09317040f0f5c3eb41298fb605ac57a4103a42a19d4977409585a60f02011c3a301c1006e01a80130206011400d809527524e9c103801b006a025408193a9069e008c286945904ba0cec13a4023803600d404a81030b5619749d480a307a64af42a9854d23920d3c09484c306ca29e4237802282530f4c95e825d0251081e7bf8f8d1d9219cc791409580360f4c01a80130b56176429d854d0aaa154c04a84b11d1e322c69194a70ea1025600d83d3002616ac01a85d90aaa12dc04a80e5257a2c341a78207095608a2103c0350aa615542a68013092e125410340958b56004c00d83d3006a17642aa84b70aa6153495e810301ca025213acba30e162e82103ce8f2a3a322c69182071a7109761e985ab0bb2154c2a686631d1e134c2348022812b02540dc86651d1e225c1b241ebaa3a322c691825d1a7104a644c82750cca3a3c1b2401b820600d400985ab0036028c1eb865d2a2614ac95e853b0aaa07340f58129161a12ec5e98bd50dfe2f420f5c1cd1efe3d8c7c68e87053e3f4c000946a8253006c0818035203207342d5865d0aa60f5c95e852b014604a413a841f06c904a6833827903d617b409442999ea63afc7098f57097e3f92033cc8b1a4634e469e8d41294e00fc211942c8037040c0338063003600d414c834f078e047c1a883231f750a66009801b0b5617641e78067020610fc0e6852b006a018c2e982ed0bde3eec19886f70c2a0e0c14c42ed887e073429581eb97aa2e743818bd280cf006c2d585d9079e50fc2e98103006a004c0728067136217a40f5852b039a0d3c5f482ec83d70964820852b039a2ae421f4067802616ac2ec83cf287e00d417088d1008a0c0c0f5817d2082019a181c0130b5617641e7852b039a10fc52b8a890e062a1a132c1d3118a41041c581b908fd09665c583031ea63afc70982591ce505f62d581d920e605f20f5c5ab235a1a8c0988bbb0c0102d6019841503d611f200dc01b006a040c0228265014a0fd403180d7201213dc06a846b0cca485405a809688d7040c00d80350aa61554009809500cf14ac0e68067087d099600d8035020611ac33282650f060c940d482ad257a12ae43d836483530114146827b04164e1c0d4913c84cb004c01a853b0aaa154c4d882650b5612ac17284b68957004c01a85550b960bcc21f446b8026006c01a85530aaa040c2d581d1096e0254114ca3714721bfc51d4095808a4edc83385db023a46da00dc01b136200d42a985550a9a14ec0818045002616ac13280e507ea018c29581cd087e08a44668abf0dee0d441a78fdb0be6189c10682a7089a0274184838b028611ec20d80951eb63d743fd8f5e8453172c114443f853e11fa156d05d0b560ebc2e583aa84cb4104833878f08d6099425f843e803712bc081801b012200d42aa838b03a2004c07284b10a560ab423f8a790be612aa04ac36d012a38a44fa8e26896f3dfc7178f6304ba3a1a257c0350aa61e3c82080130a76155400d838b087a07442a685ab087e12dc072401b83a200d42aa8103002616ac01192bd01ca0fd429581cd095e0a7c00d827503c22fa2257c4af08ff3dfc7c38e2f1fca3d8a00dc10300c600d4022809d03a212c400980230aa615542a685ab053e127453c91a702360d3c00d816308fe0c2225fd3211ea5105620a8472893b529c691429f96e23dfa0e8c5ab075e172c37d40238aa6011482093b720ce047404e802303a1040e01a829f23420e041d1810307a616ac24e85d883933dfc7178f6303923e32081c3d3006a004c80c93a923920d3c07384b10206130c3318665097e352a24ec0350aa6153414f91a107460f4c1c081b7002616d424e80e3110600943328e8f06ca299a012c0e304ee41043c78024893b154c2a6853b07a612c47478c8b18d6421c691429f8b560a7c24e83a3079e1762266ce290a2a3892262c0350702174c2f4868484ef09dc256cf7f1c5e371c8678e86893b) (ReplayFast.packedGroup 6 0x327a038c6bb0da2250426d4067806a00ac0e6834d047500ae01a802500260c7400d807103a6173403380a323920bfc01583f50596031a015c013006a0c7400d802500e2074c8208067009246b435180a30262472417f90190b9a039c05084c7099e0d940159459018207947bf40c186762e843828ba4814300d40128013063a006c03881d300ce47245af86a3009202741c5869d01460bfc29581cd018e17c41c38b47047e2e02033c035004a004c18e801b00e2074c82086a3235a17342d581b9014a0fd4258824704ca0114a6981310c02089403380c7039212d406082cb09822ac41898c8b029633d2033c1d32082194418e951905fe10fc29581cd0142209403391a684cb0e041d180e904e906e601a80250026074c82085ab045201140ea85350372546412ec52b039a039451841b9839206e425a422987020e8c0718229142901c60128013063a006c01a85ab04b2097413280a507ea09cc13b81c905062bcc2fb85770c2e189436b80c10982058403883852a621332141d2bb06620cbc316427784b2546435e92a703a610fc29586b129f620941c24273806a41040e942658b5600d4012825904ba004c18e801b004603940768045208240bc8f282b9012d097600b803484b30f5c2ea4221808a16ac8c085d5235a1a8c1db82e102620eaa012c5ab00260c7400d85c90b9e00d42a68553004a05ec052832501ca0f72103c2d7096907ae2e485ab257602541df86fa819b348ca53843c812b045c9c2402580260c7400d85c90b9e007c01a8095004a03348e484cf03d63dfc0f28bce83d72f3ca2c833b173d03362e48b28812b172436880258a5607345e7401f8b560fd425883890df5006e2d5801b07e2007c01286030dd6307c37d827303ee149c14140258b56009404a85d8804b00d404a8025003e006c06680630442527413f8350819b02540f5801a812b009400f801b006a033404a81d180c65274094c34f078e0d4204ac035019a0ecc00f801b012a0d3c1e383510646217422b8846812b00d400d83f1003e009402280cd0ba6025400983d707a60f3c1a780e5087e0f1c462835121360c7c191817d05f22c1c9658824812b01141f885ab0cc641043c780950c32185430b840f10e60386590817c819b0f4c1eb83b7006a0094022801f00360fc42d5854d0aa607442e586650de21bbc9c28117283209741a2806302620d3c1a885fb06220ac41698097061203341774025806a0e0400d85ab004a03842ec80a5088600d4009853b0aaa0c0a04acc0f0f1e416c15986172182219a012c01f00360fc42d58095004a007c00d80350252172c0e986a3054e52741a84129879e0e8c1eb8111863600d2012c01f00360fc42d58025012b10ec2d58316804b0f3c1d183d7006a0e040098095004a038c0e99041098a09da04ac3cf07ae00d4011c3810045007e00d801f0c0655ea00fc01b0222081c0528443006a02542d5801f0cba004c1a6843f025217641d982590cc6199453c425984160834031949d07e2531c12a9209089617bc28541298b56007c2ec8013040e006c08880350b56007c32e80a508860d3421f8063293a0fc41d981d3208204a4332931121b203341324129808a018c05291ad02620d34094829903730cec5eb933f168104a61709215235a018c220944122ba0a4a088c5ab003e176410381290222024c00985ab003e197400d83f107660f3c1e9843f05ca410422e846f04b2140428194391f6504462d5801f0bb20f4c01a8a9d040e04a4105820d002616ac00f865d0036039421f811103721994176c6f1242a430c8ee4111806a2a741038129041616ac00f865d008a006c1f880130cc6410412c81d927b214d4a7f81110c0104a600f82070536007c2d585d90b56006c1f88035003e081c0228b2d002619741e982e10d46039404b826502231bc490a40958ba6007e103801b006a004c00f82f307b2018ca4e80a5008a0fc42d592f30df61bbc9c2811705da025406b87d8812b0294031949d07e216ac97986fb0dde4e1408b84470a9a154c20183250886024408883cb08224a5404a8cbf0bea04a2088c0a5068a0aec08842f380360bcc2e581eb8782415c0f542f3840e006c1f880350b564bcc37d816f0dde4e141a3803500360fc42d592f30df61bbc9c2854d0aa60c942aa801f00264af41e982ed087e039417942eda08211a41a291d8803f006c01a8013003e0bb41ecc5cb0442198c3328a791a950bb600d801f040e018ca4e80a5088600d42a9854d008a0fc42d592f30df60c9420186ef270a045c04e921504f606c48dc8033088e104404a401f806a155400d80130b560bb42e583c1096e07ac00f93b7039625ac3de82588783123c01a85530a9a0fc400985ab0146110c1af87350936100ca8e8383824234e200fc2ed0b9600d4103804503d6007c072809a83d700d42a985550a9a006c1f880130b560d7c39a849b03d6100a176c0350aa61534103801b07e216ac97986fb02de1bbc9c2832505da0d1e08b83b725790c962d580a307ae05ea176c01b07e216ac0b792f3006a081c02280e5200d081e01a85ab05da006c07080a5088600d41c080130b562a74103865d087e03a41a18a5486370e043eb4207806a2a7400d80e1014a110c1c080130a76081c2e58303844231ac6918d391a7a352c01d851b1fa5081e01a85530a9a))))) (q (q (q (ReplayFast.packedGroup 6 0xd42aa854d0d6a1b0436386c5003e019405283f50fc612c403192f31046469c9c284b502ce105c1e582d880cb2df400b40238b9e049c30185ab0e3211a422e86750df60eec20c802d0815007e2d580170c0600d4009831d0036049c2aa86c70746008c1fa80290e321bea00bc013063a006c01a8017003e098c8e4401f802600d400f8555002e0c7400d829b0aaa013482f81d303b20abc07f881120d247e2015c3a30055007e009831d0036007c368834f002d00a6045827b036246e200fc01700260c7400d80350052029400f806503a200d4009831d003600a4052801f00ca005c1fa85830b560e8c015843b00cd007e01a8013063a006c00b802907ea029400f807100ce0abc2b9407187ea16ac60f812880cf074c17d80c680570c5c976401f8b92173c00f4029802e004c18e801b006a00ac1f88071008a00a4043820b00ce028417d80e081433ebc832861d209605f2043c029008a08842e681b880530fc42d585c902d21bec03286ef005241449d6835080e3004c01583f1063a006c00b8583006a16ac1c083a301c629a4441806514c6162c50a82af20222044834831706ce1b3435e8fbd0b9a0ec4a44808680cb16ac2a685530b92173c0bd402b802e0d3c0728013063a006c01a80170056011403280710d7a0bf417d82f1024607640be802d07b60eec09f80be80cf0abc2d5806723020bec60f834a80e3019401a8013063a006c00b81d305f60d3a032c013006a0c7400d8017005614ec2e48169019a019415781eb0d7a0d2a032c013063a006c2e4801702d24aec29d80cd006a00ac022825b01ca06a404b905d00ca17e2015c583063a0e041d180e314d20094531858b03b60abc40890691f7a2992012c3a30b92299a00bc035002e0124012802b0146110c009831d00360f5c1f8848923921ac40e9848f0142544c07f8070814300ac00b83d70b560fc40518443006a012401291c9091e2cb4038c41302c9005e015802500e2005c14d80a5088600d454e838b079e123c009831d09d606eca658c6b1a7a322c67a816d0412053200bc071006a46842d5803500e200ac1e783f1165a004c54e804d004a0c7400d80170372028404980c110f602da060c03500e22a74009831d00360094015804d079e0fc424780170372028404985ab165a0b1483c81c8816f01341e783f106d602da050c03500e2462454e846900260c7400d864f005600942d584ad09d6415c1d694c3010e17a4a444071805601c482b844280e300ac1f8802500260c7400d80350b5602840228071014a018c060949d026607342e6848f003a12c424d814b249607dca63414b85a6082c106831d012607dc0f686cd0ca2052c25f816705b107de6918d391a7a529c7f28c8a83db0954318903129110736105820d00c6527406080a5008a0fc42d592f3298e482412a924b01261e8429a85f5021e4a9c285413387e204442e680c703a646b424782ff0262209445b411182662dba038c0a1006a004c18e801b004a00ac02281110b9a06e40388093091e415c16281c9070632ca0e4c5cd091e0722038c1cd00260c7400d8035004a00ac0508045022217340dc906d0b56039452a8a6900e210fa0e6c013063a006c01a80250056028402281110b9a123c82b80e5058a004c24e848f063a00d40e4c36b104a27b20dcc3f10b56074c0ea8651165a00a40d984890ab1044601a80a10372082c009831d0036009401583f1022216ac97980450baa019c1db81c30392024c21f83050de21bbc23a86b109ad07260e480e514cd072601a80a10372082c1068013063a006c012802b07e204442d592f307160a7c07282ed060906e601a802504420282088c5ab205e41b413c94410d1207da050c02b07e20094009831d003600d42d583810746028405280c102221734244835f09360994408906901fe052c31880e9291215c48188c0b259240220a5c61720f60a745d540ff84fe0a3c10a40c1a08241b40e940a187460e040718a55095a008c2e6822900e241b4534407191061c443838a61091a29b2015c025006a16ac01580c107ae40648e4804900e22a748b1809303da03fa038c0350182406401283d72392004c18e801b005641b403884d10596133c17180e680e300d406091c90286004c18e801b005641b434e852b029602841c083a320d24aec0e680708143004c18e801b0d3a00d406090192392050c012814b0a5600ac8368093039a02845d484bf06762ff42c48c00814300d406081cd203200ac0498013063a006c8e480250a56012483686cd0d7a0bfc0ec81b301422ea20a5cf7f1f1a08647c340c1806a0304015802500260c7400d814b069a0fd401a8013063a006c2d5906903764aec13f836682970a6c836906909d64aec1d684ac8183004c18e801b005641b4012814b03720724009831d003602942d583f5098203020dcc01302960c7400d86d1039212d419d80e5145103061e985ab0baa00d4009831d00361b4425a82a501820cec33285ed0bd2244ca448ab08297004c18e801b005641b412e81c90a5607341418c26817f02fc4f640b580fe024c05a40bfa0ee37bc992876929b63b62050c08f0126127431880bf081a1202038cc1717f21c1c5da4067a30216ac0ec8535075500ae0128013063a006c01a85ab03a600ac0268ca9005214d4038806723920bfc05b834d07ea) (ReplayFast.packedGroup 6 0x4754413883121d20184088d3f51c4903d607a8d78820f0fb42428b230012002c2d0810681ff3d2407f8f76820f08ac89c410386b20f948a040ff81063a2207bce5101eb0fb410e402d805a0192076c3e30672168411581130e260024a7c87ae81c73b9c0028edc81c31504a6640df8486438a065c5490082032c90d824d04a206fa065c54903f102d611794ce813f0ce4420883107ee4432040c6e10101024e09c92230535020637e80808123024477380b5013e1484065809301223b0c066c6d526ed032e04880131df1027e04886fd002614ac77c85210dfa0d0c5ff80bf013d02d60488013016a3e7c71980c1868602e611682f721f902d60488013019602d476186d5088902d60098091019602d436880b9088a1fdc3b487dd018237d2065c0051f1502e60488ed0816f00ec1cd941c816b02446fa8091002602d4768803f2a72066a05acf751c823eac01f929d0ed21fdc0ee409582b612641e980df017240d407386dd0302033c1ca40938da2518405a86630dfa09fc145866506a23022048c091016e024c1e98094816f024437e852b0026024c37085190101024e0098eea81231bf40098077016e0d0c06386e1012214ac049888b016a1a4413f828b06a23032063c00500263b8205fc11f06421dc205bc3df016e4e043fe883b017e0316370837c81830f4c01f92cf0286174ca3b93c6817f4e043fb8769000a004c9928e2c816f004c0028ed51c320c349c040918a2a1bf404840b59116057c9508268812330f404886f9230e358c3799063067a0cdc1988bf70cf22afc59d8173032a22040028aa90f9a1184236880d186a21146174081987a358c8318081157d024e116809327a202d204ac6e10dfa004c04a408b845a022a05acc0d181e08b41d28bf081434e94705409f845a2fb204ac61f17c5024e5f88d6317d5022e2d2808b2749024661e8d6317fd023e21090e281174e342f140878322158c053835e81031be437982790c2a419a038c52726bd019e24a812c80cb006420a4055892e0152026c3d31ac900d62d9829680570f4c32d402987420312012c54d07f5008e33091ea803f0e6488f401b8026351a00bc18b1ef20fb473e401380260c7401a85ab0036005c301801f0e3a0094026855500460fd42fb834d0a6a0c5ca5540258046005c009831d0036007c38e86c70c0600d42d583f50fc61bec2fb8535004a01145298348804b005c009831d0036007c38e85ab0c060fd437d85830055008e00980170c060c7400d801f004616ac38e91810839008e0098035063a006c00b86030d8e007c38e802302d21b041a4807104f618ca011d4850049007e00f80290536005c301806719ca00a400b86030b5601941fa92f3006a008c1058013063a1f8c90a94c700c6029400d86c7003e096403380450d821b1425a8081012603540bf810b020e4a9c3dc8167038613ea040c0a5276a1e8429a80b480cf00d4011802904160114009831d0036005c36086c50c0616ac331872d0e320d3403280a507ea1f8c03192590bee531c90a81310a6a03c4087810b087211e404991f080cb004c18e801b002e1b142d58603003e096436380e5047900a601185ab006a005c301801f04b2004c18e801b0d6a1b1c362838120d200a403283f501ea0aac15480672312106c27587470dd605ac3ed82db0409019e2d580170c0600d400f82590702027a032c013063a006c00b86030b56007c12c86c70d8a038c11e4029a0d2204438c82b712de3ef40f485f88047007c0118029006a005c3018045022100a600b85ab0c06007c12c802301d203b2011c013063a006c00b8035003e1b1c34081d2803f004c18e801b002e1b1c36286030d3a00d42d58257003e028c80c91c90286008c0f08029010e019ca42807f00ca0d82033d1c92032028c30185ab07ea17ec03280cb06c101962a68603039e0592014c023006a007c8e481430b56005c301825700260c7400d86c70d8a1a7433180651d863afc10c8f568047007c2d580170c06004c18e801b0b9e00d409385550d8e1b1401183f52a261bec1d186890051008e01a801f2392050c80c80a30b56005c301825700260c7400d81270a9a1ad436086c70d8a1a74a42802300520204043938502ca019c25081cf0dda1d1c22b846303cd019e01a8013063a006c00b86b50d3a1b142d5860304ae007c80c91c90286021c9c286c70d82049c0519485004600a40408071012215541c5854d0a7613540b280670942073c1ed8823046e0f2c0a085f9057605b438d943b08f6106c0458f771eba03dc73f408ba4ea3de409b8f5a810f34e46a082191a7901c62a684d50aed008e01a8013063a006c00b86b50cc64e1401185ab002e180c009831d00361c6437d83bb006a472409386c70d8a01c4143905d0bf20cb41938681068a05040b240718cc6040c3409386803f16ac00b860304ae004c18e801b006a155435a86c7003e072c03880a507ea1f8c9798823012a0e041d1820680e3007c0f08035039616ac00b860304ae004c18e801b0aaa14ec35a86c70d8a033425280250416019c1df80950dda17e419380e50501019e2d583aa804b15541c080e30049019635a938503c2072c0e285ab0c06095c093872d0e321bec2fc83bf03d225bc04a83270502023c03f809306c210542088478803f16ac00b860304ae004c18e801b0b9e)) (q (ReplayFast.packedGroup 6 0x2de08380c9234202da064c03b07c2001470c88690191009601281c8820f031c0da80130076001403b81c30092041c10b8025039647240a1803b07c20014047855502963b72083c1b503860124009803b000a01dc10b8025020e072e69e8f5d0aaa46240e4d17504e245dc30486b50cb9041e80c80e7007601240098217004a47240a183e107ae028c002807707e614742448ecb0aaa4624083825f090643548ba41bb953a0e2c62c41b58026001477081b503762a741c58005061e37ba0ddc013000a02dc7c28f4504d638b205bc3e1000a02dc0dd41bf811239a20ddc0891c1506d601d80051c3206d479980131ec20f841c080c8836b004c00280891ec103f60d680fc81eb082407a419d8bd64dda05bc39f18b100ee05b803b033a00146e1940927d900ee01d88d9033b02dc161818a803f08bc00f40b7800a361406381b5033a0f8405b853b073600ec968841b143206ea0cec1b5002602ec0df83d7000a0f8405b853b038633140ce8eda838700140448eac833b001428e8e9b029206720dfc013017606ee002839b256a1ff4855922b1d7906d60da817c8373194c2af41b5836a438c3b487f700760e6ca74800500264fc47c58525268a3e4a0dac1b5000a004c1cd8fe51f0906d61cd830e83630d5c8d794128353004c089419d86ae4cc43fb881709164954934419b835a45f49924197800a370a0a3d09f028d06561ea80a307721cd429185b120de4a920c8d2851d5906360028eda810f0b3434b808683170014727417d800a37ba0bdce8502d3004c74141678a3a52dc3fb8817213e186a0b2c3e119e505061958140829b004c76940d18bb21b1c08f409780c6199c06880968297143c2428106827f0114a63809682731e9c9d2413787323162093c6e10115047e30580130c1103fe29d836c81c320a405740bb800a3b82050c7f71fd60282059c0051c15026e0028f8481330014716408d845e0fbc2d282f710be1dd40974021a9421362006c08d001a0084047c0051d9502360108ecd001b0b0c0468e5701c63efc006408d801a038c03fc3df0ead003677482c31ca201fca96811f0042038c07f808d2752012475f9231001a02ec9fc408d81c601fc1618179024e023c04d407f823e0084071808d00fe0b0c02280b280ff0b0c03f408d85860d4c2a080e1011a056c0c68099166500360068d9882670dcc413800913c9049e7fd8d6c823f049c08f8112825f00047f441279dd2047e01081271d9e047c07193830fee12141ef8925228d04b61078e74824f047c161812702530a8c7294127823e038c9c187f707be121493340ffaa5a0bac109835301fd047e010811f1d99048e1c78870823f0b0c071811f1d1205e41158b35170641fc196923c823f0b0c0718e5107da12147f94117800a3862070ca7701c103fe2a08a1a804303fc0108113800a3b7a088d2e7270503fe071802101fe145c1ef81110a2e2f3a088d3f704bd041e7db934308360e2c1fc40ff8042038c07f8107218a4e043fb80050a2e0f7c713848507424d948a3853b130226b44b9858908ca2732083c021000a03fc07183df2802431476d4103800a099a07fc02101c603fc0028e2f000a03a444983df0a2e4e0454187f70a523ea471340ff8042001407480e307be03fc6e381e5006e406a07fc00507be145ca00901b150600dc2948dbe81ef150c92b40f584262842010c0211dd1026e07a8d6c80ff03dc6f8402180fe00841e8836301c603fc9f590c9086214ec04d90d30a9e4ea475f83391b0e08242e0869d19ae3bb466d88d28137084c175809b020e4a940818aa1033a06840cb8acb16ae2c9c0af87d28207117c5b384e109c62de459383312a6d03fe01080e3020603fa083c21305d6026c5b441038206118c7728513179d040e9a1853b1dca12140818ed881372d8c22b847108de2d9c550809b16ed03fe03f802100960f440718fb7269614ec20d842d01fe041c28985a106f23f5475f8827105a33149fa8ff5293e3c6a083cf771b920e5c5d740ff8146084c175855b16ba14cc298847316e62d9c1bf8ed881a329d4885407f81c60084806936907423edc068854f00fe2d2c5d7858f0c462f7c23684ca80ff03741d08fb7085a012c051807f03c207141b08509175e2f6c2398c95178a2cd41bf81791cf9034606e90c501fe041c72840b3a74e02640c68b3480cb07bc9d740218042019204dc4050c6e4f6a032c0e914690086010841b218a038c7728df100c312140a985131fed00861d0804701c625cc1bb83af076e0ed403080e500ca05bc97980210bf64b841e1809b1fba082c9c74021a0ba07840104065a18a0442030c3a1008e0ddc1da83b7075e25cc86280e301a2018c03085570a9e04440b792f30df63b9405985fb0466485404e820d06c2071408b80650c6211f437390668167417409881e118a60a3413d862d031e044c07986310dce38e483381530165044629d8ee51dd6166c08f811123a9018603180d10742011c1bb83b5076e0ebc4b98c4f00c205bc97986fb0dee048c31685fb0a6a4174098912f021609ec0328135031e11dc089872920560c041ae412380c608cc90a81b5013a00cca12806508f9044e0988c53025e18b2030c9730a7643140898eeb0b3647540308111904e54bc088411f8b36475441388310aba0442089cf491c6227bc7cc40618b36) (q (ReplayFast.packedGroup 6 0x1c4a1a801f004a01c40598043170e001404280951df902161f181710c5e449a03bcac3273e1dbc3b390ab0ee601da03fc681010901e600f80130b460b3a00fc0051dbe007c849807080ef08bc9569126803f007c038807f05860a8c72a40718016023a00fc01f00e20b0c094839929624092038c02500e2011403b801f001600147ae8e191a46147403c806307e648ec06e90dd249618a409f811d08e22a0c906860480f30014005812c80e301c41cc8005296a3ab2038c00b004a01dc00f8035009e1474038838b07263ccc6918543221e3d8427a812c80e314740058401000a1fdc0a38f3280b3002c4fe80051e1d013e002800b1eb9007e03b801f07e2016405183d5077216c4027815f0926148c86a86ce809f01c41618077009e001405183d5077216c42cc87351ce632cc19c906f032a4864730869d2205013e03b80a307aa0ee42d8849307e21cd429190d520de486434e822b0b7a013c413407181460f541dc85b1004a01c40af9469000a01dc0058d23025a1434367407181460f541dc8005004a010c0058f53067203b473a80dd2076025c2f38a5880b300d416180051bb6520c9f64021808237a200fc071003e0084161800500b24ea47ac80ed1d09016600f8021058600840028f4519fe3a12010c00b000a3d8200fc05900f20b0c00293a907aa124c291801f1ce648ac93087af1cc2427c0ad802080f3001402c93a9004a010c0058f53067201e473a80dd012e3c9203cc00b000a3d4c19c8d1f045e02640fc857f24dd016602c8a090049016603c82c3000a124c2918e4f019608bc00283e107aa3cc4681833900b24ec484681710d3a3bf40ad84d881330f8411780b5107a20ec1fb877d0ffa0914893819907fd01e62cd800b000a3d4c79982031f8652449b64071801602640028e190586007c6ed404f8ee63ff492f93228073002c0028f52806b045c005c09b009e04440058013006a01e477b403581420014027800b07e201e401c802500ee004c023851d1a8a3a0c0a98063016e02ec3b787670eda1da43d48fcb1fea1fdc1d083ff074e503485b841b0d3a25cc1bb83b302ae3e449e280711e4244c4a8f82bd006902ee05093af009d02de012800b002600e4050800500f23a0c031804f0a3a0fc40238f43007a4e7c0ab876f0ece1db47c8879f1f963fd437583a10a4e4f14790949f083625cc1bb853b141e080c0b6912c814300140058079004a01dc00980a100c652747158d4501ba1cba050c079007205a40054079813601e4027c005009e3b6a04dc02502fa192c0c58039807206a4005403987c6087404d80a10c7e0f440518005004a01dc00580bb0e6a00e466293a9024202da05dc025000a431405d40a1804a18fc081409b800a026c31f80050142013c05dcb611f010286012800501420f44051807700161cd40278d3d016f0e8444740a1800a0f8c01c8cf31d7900e6012800507c64314aa9803881370f8c0058013004a02840814093805219da027d0c50049002e01290c5009e026c027800b017600140128093016e389c06e901901be3cfa049cd3d079e009414280a50a2e3e041f9809281770014012800b0c96013c7c194671c4e03f405c822d18b2067c801858d1f8d024e2448092809f02ec002804f07c203dca00851d019a384a07bc0250c96002a050ce1319e638aa027c005009e0f84a00404f8016009402380a1009e092c07b8024809f0f84012851d020e0f4406e9137273605647a18efd26ee122c02741078a3a38ac07ed3770ffa20ec1f0822d290e4d942c0819c8143002c0db80250c96147405093768017063400580ba81ef0d34705400b801603dc07d80050a3a033473940fb87c20a849ce40f783160f849ce87f50ee603dc0be812f01f503de00289fd004a0a5474d40ef8126116435e82c880171474002800b1d0a083c7c7400b800a3b7c1f080050a3a4ddc2cd87f7102e427c00583d10c3618fc7398fc31cd23314730848b2a4d002e1f08005001650046ed400b863227f41f0851d07fe1fd43b987fd10761fdc7f5909f000a32246438e2b0b36059411885c701de533c99181770ace002400592eb04460b9c30640df840603f205bc30d26ed01e69d787690fee14741ff83a70752009402393af02a64ba2012c025000a361201dc605001900e611581331fa9009601290e30ed64294104839f107e037c0d08078804b05f401d80051d960e7c05b90c90a7600942da803927520ba40f84039804a16d405b90c9189e084c1cf82090096001407b82e907fa4e9c01c8efd05a2049479840f780962e1c05bc0b7000a3b6c002839f07a20094812851d02ce1fdc40b909f1faa14ec9a1841b1d7a527c6628e9a8193126c03840398ff242943fb879b041200e407b40b7800a0644012404faa4e1fda012c04f032e0014027801328e601dc01d8db11b8a31ac05b80c90aaa462454e838b256a08b42d287fd107617842b280248193013c6ce804f0406004c07e8dc4816f004c0278dc5007636c4a398d6b016e06ec6ce40b7809e35ac00983551b89013e089800500263b840278107000a02dc864804b09922e1c104821320ea4d9c0df956d000a19bc0448f3102563d0205bc03b000a0224799804927524e9c7a992611e1d013e08380130076001405b8f611c5a46841cf90cf1e8a05ec10d8a3d19f20f6c112804f0325) (ReplayFast.packedGroup 6 0x1c0bb803100f1001e8c4810502ae0bdc0034031845a00c2020d0c5008e4da44b983a10a762b44084813f12c20102084c53b021205640328034821303ec29d8960820b054c7e340e7832a03ea049c3b3075e4264507402980520a3413e800500c6046c10886c2805300141428063014a462401486050742046c361810508f211f404986fd0a4e0032014c00501ce061c014810e820b04140848291051209f4023837b06c24bba087c3a10236112c23e402984fa00a4225927f20cd039e08d80e7231209f4023800500c602944b983a100521b0c83381c50dfa043c006873708f1039e0a483b3000a0a140528291051209f402389730742046c073847d25de07142394149808e453a097c0fb0247051405b403d868605a2010c03f0041000e94e8003007a02848fb804e800f20d40df4005800e001204fc09f020502062ee84df0a320202078c3c50b5a16bc2e294f281cf03c4a9140e58ad606d206fc1b12459030e7ff8038817b48ac0be408581be0212003c007011e041c2b583e90462169490e8fb0816300ac8de40a78932183a04cc1c3018d003e845800f29a102368c9808481070fcc690405da326028202dc10701be00e2028c171006a01e4245835907ce52ea00dc48b09d1005e116814f0006462a008c03707d612148da80ad00224642003c01b00ba001c00b8099011a4b8c028876f0ece1ea43b9805a80bb001c00d8013014e24c405a400780ba005c00d8007011a438c3b7876721561dcc24f822b261a43ac0b68c7f00e1017600d805d0026029c5518083026d029e5ca801a8107006c0038123029202c200bc08f002e006c02ec1532319006e05e801b0246327c03c80bd0036048c64f801b02ea0fa4160401b811e048c1d0808301da0dbc0098123028e4d2c21a842d0146001c1e887351f6e0fc48ba90d70a620d7c00d8483044a01741f480c32af21dd2041c05d07d20d640538013025e020a053c0070246029c18e807900ee0f4407340a781ca029c003812307a21cd41d0934b085a0da42d88435033d03960038083017a0394136800b002605dc24f81230742011c50685a1038e05a401a873918fe112c0c284e4816305f40a8849f014e0fc409183cd0a4610c490c873521aa559c1c68b850c9a00041ba80b107161d9c96d808e8293127c291815d21a104be0dd817681cf0e8402380a706d20ddc39a922481070dbc0818013000e0fc409183cd0a46124c218921921aa03ec05181db29324d0c39a85b11fae19340648630800f038c003808301fa00dc8d493f88107001c09190c5032a038c04781792101005e09190c50205001e07380070026051c071810303ca0d64047400781fa039c091801726d2106c041810301c6001c90f809f829202da003c00700ba44fc04c40838026051c041812307a233140be809f02460f44662817d025e05e40ee4083811e020c01c401780f20d6400b812d01ce04fc242801303ce05da073c123218a03ec02580e683d3106c55b4017817a0fa400b41e7a28e05e43ba924300f1048e009812283cb12141f6958127f1039e05e80e71a21048e08981470246023a0eec33922c1076e05183d50771075e053849906bd072619c8a28837705c42d081c880cf0f5424c835f0b6206ec03390d683a3150c3c941cf903648b20e6c1450141072e0a49026839349a43ba928883874e9402741bf87ce5312016c4a126a9009e013802c837710dc21741b587ce0bd20d8c81b29f9017e1f388488003000402f41a9800251920cfc00103ad067600087de832f00044814195800254ba0c9c0010f6506460008fa2831b000467d418b8002355a0bec0011d7d05ee0008e3682ef000471a4175800235b20b8c0011c0105a60008e3882cf00046ad4165800235620adc0011aa905660008f4c82af00047bd414b80023e720a3c0011dd104fe0008e30826f00047cb413380023e6a097c0011f2904b60008e32825700047d0412980023da2092c0011eb504860008f66822f00047b6411380023b32088c00119b1041e0008eea8207000477240fd8002361a07dc0011be103de0008eec81db000466d40cd80023352065c0011ed5031e0008f9e8177000478840b780023a7205ac0011e5102ce0008f2a8143000477f409b80023cb204cc0011e35025e0008f7c812b00047bc408f80023b62046c0011b7902160008f3c80f300047124077800234e2038c0011efd01660008f34809f00047a5404380023d42020c0011e9100e60008eae806b0004706402580023d3a00fc0011c35002e0008c8e800b3944000c00500020f8409b8070800305f4012801f18aa00040c540098c1e047a000c001000b031c00f4001800a0f8ca0987f50ee605d43fe881f10761fdc7f583990b4a08c40d885c729da178c2f0932302e205e40bb86830ada159c004800104465054968824f0a8a15f420387c50c2221ac24887c70dca147425483410e2d00160468035000a03ec0274005807201040028025008a002c50493a71ea6523c7874041817a007c009800b09fd00e601c800507c6007c009800b1e8a3d840208078807300e4042800507c6002c03b8f3328563cfa01cc039286a02cc0128043010a00141f1801f1e7e27f49ce8efd0ffa254c855922b1e6100e60428035045e0094021800507c6007c0058f5d273a01643fe895321561c4c01c4085811a)))) (q (q (ReplayFast.packedGroup 6 0xf41618113218a009c081800701ce03ec20d802902ca062c017806102ce056c2938183299500a607d802701fa001401e82c302264314081800701ce106c00b817d00824ebc030876f107600c407183c900c6167c5228028806314ec0188fc7037e055a020c0fd002e05f4002803d0586044c86280270206001c07383a1083606041638041075e0eec1f990e5027a14ec018860500761bf406f86af0102052a020c0fd000a060407d803d004e0b0c08990c50206001c21683a10792106c03180db275e0184197876f13ba0104872853b226200c425191d5089e052a020c0fd000a018c0c080db065e009c1618113218a040c00383b3089e052c676803a807b03f41a6801f01fa0d3408980fb000e106c00b817d007a048c02094a72111010607e801702fa00f40918007086610ac1a68113000a0f2420d80ff2aad00f6003842b069a00141e4849902ba54cc0268523023e02440d7888b02ce484a017c1cf2a01009e07e800500260b0c08980270c9603ea013c0fd000a004c16181130742011c0548007218a065420d8063002e05f40818147015e33b43b787670eda03dc03090ab1f961e547fa80e3278a058c05b9297091612f434e90ad004e44d40d182bd06660c1a013c00502da0664129401781fa01040028007002e00f401c802f004e0e2c54e8113290600e419c80b90026009c1c58a9d0ea9009e0038027005e001c20d8043002605ec072807880870544844403d8586009a017c005000e496c013c4310225005e0208039002e0b5401386f5005d007e00f8102804f001492d8054802f001406e80fb05aa001406e816b0dea010401c80070672009c3b790ab007a2b5c8238017270e001416a83390dea2b5c1a786fd069a003401d87270e660fd4122807d044a187455e403d800a037437a80270ede42ac19c82d502d6010401c8045000e106c002806315ae411c021803d03a60e2c1b89089022500f61f980630086027458e803d2215010e1f981fb055e09040218348802f044c1618013002d0166052866c808303f402081b7000a431408982c30026016a020c0410205010e112803c808303f4002804101ba07fc07d404181fa0104002804300ab192c089404386c6007a020c6f505aa00be0b589ec803f0014089801f008200bc021803f01f9010e2ee835724b648a4401803912ae038a017c0410226129c07380fb005e4b3a020c0410225007e089801f0083001408380130585007e253809f022600fc07e80050586315407d85dd01fa007c20d9547211100fe324808e807b062406d403385aa02ec0cb821e8057053411680ca800f001400f80130586001c089401f820e00ac00f8041000e00142d2803f022e0d5c161932505ee1d9c3d780330256534404d80f9017900ce0028063014a00f4022801f005600fc0038117264a1dbc3d48fe1035600cc963804105860f4c0b383c907e6124c1af804302fa064c07980b080870014003811705860f4cab2403f8182007a01ec02b003e001c016c02d01965394012402d8b4a08b406080430336045a015c01f0082001c002802b005a0b0c06580b906724c7c0be402d8082029c015400fa64a1dbc3d4800f274a0732015c01f000e001401582c30252032c05d92e3045a05143b79003007a27743d481fb008a47542f2853b03560752015c0410a52007c00383d324fa183c1308055028600ac016803d80b2464c065402d801e0694012400fa59e1dbc3d48767007e169402e800f038500ae0208495078a00141e4802b2a324e143348291051619940ad818f165d00ae0168160803f01040168007000a09b400f800b02f60b0c1e9805f006a00ac307927d00aa0f1424c8495025a05c49c2878d2a3205f2015c02d00820014003801f05860f4c0b4802b023e02449059359243100ae016817b02d2001401e822d000e007c1618041023e001407c834f07a6001c052809117d60fcc29192190056060c25990f680bf00b40d6800700bd01960b483eb024d017e00f813902f50106020802d01f501060838103275e00be3b7883b037e023a00bc1070206010400b8103008a001403180a500be00cc0d58fe10f521dbc017405f81d6053c05b4017806a005c050404185aa040c00280630082017c1f981830b3e127c69f83271f66021c3cb8b170a16024c22b816b0b76557202fc22d05aa04b4a3a833901c10106116833902aa0104070801e8083538c3b3802fa75e03ea016c005005a3154161402d800e00bc01680cb00b2017c092402f800e001400982c3022500b6003800524b6044a003c0050c9607cc0034029a98e0b84a5181d2800f01048c490c5000e04fc09b8fd5106243a4013c195015d001e1d08005000e0fd4020918900524314142804700c60ddc1bd83b50aae153c01392f3295e05bc01794c71f761b0c08e802d20ce01b40f18476805b1bf412b800c804f011c1bb83b507660dec002800707ea01048c48029050a018c052811f00ca04140178fbb0c020784098905d0d860a1c084802708c21caca85802c8213149c22d8731005b04d40c7869b0059009e23b89f9278a009a017c28500c608d411994c7005d041603182270e3e1c942f485ef298e069c240402d805a44c2032c18b00ca002a003c0412312431400281030c9625cc29d8007006305ec0328190800f001486280410c9625cc29d81032312) (ReplayFast.packedGroup 6 0x2400080370031002e10489ea8013002424c800701f616d40008037001e002c0be8015002e00ac0194017800e03ec00780010006047c0f48260802b000c2188261023d002e0008009092a125c001836f00d6004c08c800a801f001c0048495092e000c1b7806b001e044c00a81190045005600394550011003e00484c706de2aca004c001000e03ec00484310836003c02681430036044a007c00306de01ac1e9800701f60114004843107b6003c009801509b2050c879801f0242045c06586e1002d007e001800701f60dbc03583d3008a002420d801509b2050c879876b20261dbc41d803707b6003c0099143012a025c0628070802b0054007801320c6007c5178a3114761384071401f800e01b2004c009000500560018009001e10ac226804f05120a340868051000e01ba007c00306de0f4c02c84930a4600940354003800603dc0098107000208b400580030026005436883d3003e00845c1800f066642ec707402381f6008c0474003802a0b5400185292a6604bc3688af107a651dc2eb85d323ea00c42d785ad0a76106c089906f06da09b200ac039126a00fc003803507a614a400a842b08660dbc8de85d6807300fc01a817d0672001c000806d0072004ca178529230e01fc3a4403f82fa0ce4003800100da0d3c52c4039800e004c1e9802d025e05846d2834f13e100d636280f7000205f419d8007006a01b452c40358d8a0d3a00ec839011d00160a3803f00e6016c0898001000a4a1401c4005800a038c01a8103003a023a01ac00104120dbc07690d3275205f403383390492067405b87af02e62e4a00ec3e506b216849fa84852282205429d8509112a4d0a002c36f01da0f440258065003a0324002809f016e223c5c29131020611448ba803524fe06cc06c817d008601a40248571294501ce07b8073000200e410094810f5e1e6c0e8407381ee016c089803f000203b41b785a1041252043d7909f0f12453408190d32752019c002817d016e3e24071403f800200fc083406f800201b603780e880cf011c033406b876a03c2024c04903b101468f88050804b010486a400580d64d0c02583cd003a004c291868b0009008e2538001006e0d6402d839119ba4694009802507ce01b43b3876b0fce429480984ef25a601d48a185870a5e0454320802280db438c0004023884a0b7c011401588521b14a2b4005802a001202cc0590009003e82b800f0009019e82b806680d7415c680401d803a0012034d057021501969e2800480c70404002405f8c5a001202ed20d0009016e161800480af3c2c002405581ae0012028c0d30009013e0348004808f0fd40024045a0ae0d7a021c189000901061f98004806b122c01a403d85220a2c0c740358d52168415f8315106220742df8579097900c621883cd23e900be002806902fe0352016c083000900a603780f4804f121c1ad803700e61d2c0d08409255500865cf80bf1705007e02b809080370e7484440178ede20ec1be401587e602942498431195601ec326932c800f004c0838003007e005a001c00507ae001c0be8c55002a4d0c001842d086a16bc2d6819e803301dca6f8164802b03f400a8013020d00562aa80c30109001e003801e801f0fcc2444007800e16bc0be93a9287a5462005c0390112041a003c00507ae028c00f817d170e14b49d4815f0da2006400583bb077a50fc003806a8017007c0be8b87002a006400283d70da2057c9d494610016075ca4b9533253216b416381b90b5a05f436885d300360c2c32b800f04dd006e39e8351001f09fc837400b82fa1b44005935d001e0c241838657054e09ba007d3cd05a60ca406d400b82fa1b44035400786be033c09d400381a21752000c0fd000a000462a82c300a9000601380fd000a018c003801702fa000c00083f30306127c2cf800b001e044c161801b04721e5c0fa8021089e00a4a99927322a6114c57d4029893e118c29385bb0281008624f818307e6189c206927323ce142a00dc49f03060fcc0319421089d003e1f980630d86113ca1087968017119c22a92728003002c00d80fd000a003c16180010225003e00580030036009c07e80070836005c0be800f02260084056876f0eda1ea47fa809922e2040c24c815d009a00b2007c00b003603f4000d0c50206039c000802701fa001c20d80ab00c21dbc3d480988017000c00d802701fa005c0be817b001609b401a812d07d6003c089802901de1b7c045402981fa001c096800f0226009c862810301ce05ec20d8177005e00ea007c02702f60fac00d8035000a000c00b817d06ae0b0c00789570205003e24c815d009a0192001c01b0006040c01480fb001e009c083400f81fa431400781128053000c08180fd000a431408982c307a6001c05283f30a46016424984890b5a435461d40038036009c001805102f5000e0e5801b01fa001c20d80290352000c01884b88007205440e8fcb21d2000a018c0270a26031c8c9804e8053072c00d802701fa001c20d8029022642242d18007083642241c7808c805303f400283f30396006c01380a5000e0a14216800101561d9c014818d016602840de955f016900a607e8007085a001414283f3004e029424580ed020e023c8a281bd028d006e013810701fa001407d803d0586044c862810300524ebc87480b70036023a014c0fd000a)) (q (ReplayFast.packedGroup 3 0x6e08880cd00024a7c3b590a50ede42ac3b38335067e212c42687bf00a641840fe81df004e109a00cc00513da005600180e68017000c00083330a4e00544128163055a00440054017801201b2006c009000201b4006401180c60ad4527400f81c600440834009800e0012001c001000600140368009001b1bf408f8a34801300240008003000a01b2004c001001e044c21883cd0012000c07b80170a5200341b7802921a60b742a7801913d200c474786690cca056c01e8a0680331b2439981c902f9005e02c8523243207043648161002b0194016400f8006016a004c0050007000c0048529023d002600380fb0026) (q (ReplayFast.packedGroup 2 0x40998005000e05a494f876b214a0072002c00d01ee00340028041008e00ea002c001000a0054008888700010016001800d000a00640b1802f00160dbc33186750076015402e805700bd00564f180030206001407d800b001a000494f876d1fea001400a805b067e04540718061249a18f400d8671146d) (ReplayFast.packedGroup 1 0xa0004001883e800b002407d40038002005c0028007001a000c020800a8007001400380fb0006040c0028013001e0002006c003001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32752 : (runProg 6 (evenMask 217) (s32752,get4 s32752 0) p32752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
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
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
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
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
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
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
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
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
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
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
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
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h22 h24 h38 h52 h56 h74 h80 h85 h86 h88 h99 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have good : Claims4 f s32752 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3708,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1001 24),(R Z4766 u8 8),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z5735,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨Z2858,(R Z6924 u104 104),Z2858,Z2858⟩⟩,⟨⟨Z174,(R Z4006 u8 8),Z174,Z174⟩,⟨(R u91 Z1383 91),(R Z4884 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2275 108),Z6060,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z3112 57),(R Z7140 u99 99),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4292,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1547 u86 86),Z5165,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2429,Z6362,Z2429,Z2429⟩,⟨Z3267,Z7315,Z3267,Z3267⟩⟩,⟨⟨Z764,(R Z4575 u56 56),Z764,Z764⟩,⟨Z1785,(R (R Z5424 u22 22) u86 86),Z1785,Z1785⟩,⟨(R u52 Z2651 52),(R (R Z6753 u10 10) u74 74),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3433,(R Z7782 u99 99),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R Z4798 u8 8),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R Z2138 u44 44),Z5776,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2937 121),Z6999,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z193,Z4080,Z193,Z193⟩,⟨(R u27 Z1401 27),(R Z4948 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2320 101),Z6099,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3172,(R (R Z7183 u10 10) u74 74),Z3172,Z3172⟩⟩,⟨⟨Z618,(R (R Z4352 u22 22) u86 86),Z618,Z618⟩,⟨(R u91 Z1584 91),Z5190,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u16 Z2455 16),(R Z6534 u99 99),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3296,(R Z7367 u99 99),Z3296,Z3296⟩⟩,⟨⟨(R u16 Z796 16),(R Z4636 u56 56),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u108 Z1859 108),(R (R Z5461 u22 22) u86 86),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6800,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3496,(R Z7811 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3835,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),(R Z4827 u8 8),(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨(R Z2193 u44 44),Z5851,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2954 57),Z7029,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4144,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u21 Z1461 21),Z5078,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2358,(R (R Z6180 u10 10) u74 74),Z2358,Z2358⟩,⟨Z3195,(R (R Z7242 u10 10) u74 74),Z3195,Z3195⟩⟩,⟨⟨Z670,Z4436,Z670,Z670⟩,⟨(R u16 Z1625 16),(R (R Z5316 u22 22) u86 86),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u52 Z2553 52),(R Z6584 u99 99),(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3312,(R Z7534 u99 99),Z3312,Z3312⟩⟩,⟨⟨(R Z909 u22 22),Z4688,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u101 Z1898 101),(R (R Z5480 u22 22) u86 86),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z6851 u99 99),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3876,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1330 u10 10),(R Z4861 u8 8),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u108 Z2259 108),(R (R Z5964 u10 10) u74 74),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7059 u99 99),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4192,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1510,(R (R Z5099 u22 22) u86 86),Z1510,Z1510⟩,⟨Z2388,(R (R Z6211 u10 10) u74 74),Z2388,Z2388⟩,⟨Z3219,(R (R (R Z7263 u10 10) u74 74) u99 99),Z3219,Z3219⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4526,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5383,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2592,Z6670,Z2592,Z2592⟩,⟨Z3353,(R Z7739 u99 99),Z3353,Z3353⟩⟩,⟨⟨(R u27 Z941 27),(R Z4733 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1961 37),(R (R (R Z5504 u22 22) u56 56) u86 86),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2829 u56 56),Z6898,(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3716,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u52 (R u24 Z1008 24) 52),(R Z4777 u8 8),(R u52 (R u24 Z1008 24) 52),(R u52 (R u24 Z1008 24) 52)⟩,⟨(R u57 Z2074 57),(R Z5747 u56 56),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z6949,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z180,(R Z4022 u8 8),Z180,Z180⟩,⟨(R u91 Z1388 91),(R Z4888 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2284 37),(R Z6067 u99 99),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z3132 121),(R Z7146 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4308,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1551 u86 86),(R Z5174 u56 56),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2433,(R Z6371 u104 104),Z2433,Z2433⟩,⟨Z3274,(R Z7344 u99 99),Z3274,Z3274⟩⟩,⟨⟨Z770,Z4588,Z770,Z770⟩,⟨Z1789,(R (R Z5433 u22 22) u86 86),Z1789,Z1789⟩,⟨(R u52 Z2661 52),(R (R Z6758 u10 10) u74 74),(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3443,(R Z7788 u99 99),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3811,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 (R u21 Z1150 21) 24),(R (R (R Z4802 u8 8) u22 22) u86 86),(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R (R Z2143 u10 10) u44 44),(R Z5785 u56 56),(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u121 Z2941 121),(R Z7004 u99 99),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z247,Z4096,Z247,Z247⟩,⟨(R u91 Z1422 91),(R Z5038 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2335,Z6106,Z2335,Z2335⟩,⟨Z3178,(R (R Z7204 u10 10) u74 74),Z3178,Z3178⟩⟩,⟨⟨(R Z642 u5 5),(R (R Z4360 u22 22) u86 86),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1591 91),(R (R Z5208 u22 22) u86 86),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u108 Z2473 108),(R Z6539 u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3300,(R Z7374 u104 104),Z3300,Z3300⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4652,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u37 Z1880 37),(R (R Z5466 u22 22) u86 86),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6805,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3524,Z7834,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R Z4836 u8 8),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨(R u108 Z2200 108),(R Z5857 u56 56),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z2975 121),(R (R Z7039 u10 10) u74 74),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z331,Z4156,Z331,Z331⟩,⟨Z1483,Z5083,Z1483,Z1483⟩,⟨Z2368,(R (R Z6193 u10 10) u74 74),Z2368,Z2368⟩,⟨Z3200,(R (R Z7247 u10 10) u74 74),Z3200,Z3200⟩⟩,⟨⟨(R u16 Z675 16),(R Z4456 u56 56),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5321 u22 22) u86 86),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2560,(R Z6598 u99 99),Z2560,Z2560⟩,⟨Z3316,(R Z7540 u104 104),Z3316,Z3316⟩⟩,⟨⟨Z923,Z4704,Z923,Z923⟩,⟨(R u101 Z1903 101),(R (R Z5487 u22 22) u86 86),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2790,(R Z6857 u104 104),Z2790,Z2790⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3882,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1354 u74 74),(R Z4865 u8 8),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u108 Z2263 108),(R Z5994 u99 99),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7086 u99 99),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4224,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R Z1524 u22 22),(R Z5134 u56 56),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2398,(R (R Z6223 u10 10) u74 74),Z2398,Z2398⟩,⟨Z3240,(R (R (R Z7269 u10 10) u74 74) u104 104),Z3240,Z3240⟩⟩,⟨⟨(R Z722 u74 74),(R Z4540 u56 56),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R Z1734 u38 38),(R Z5399 u56 56),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u52 Z2597 52),(R (R Z6714 u10 10) u74 74),(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3373,(R Z7745 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u91 Z967 91),(R Z4751 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1971 37),(R (R Z5508 u22 22) u86 86),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2837,(R (R Z6903 u10 10) u74 74),Z2837,Z2837⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3724,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1037 u88 88) u116 116),(R (R (R Z4784 u8 8) u22 22) u86 86),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u121 Z2100 121),Z5759,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2929 57),Z6982,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z185,(R (R Z4034 u8 8) u56 56),Z185,Z185⟩,⟨(R u91 Z1392 91),(R (R Z4898 u8 8) u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2299,Z6080,Z2299,Z2299⟩,⟨(R u121 Z3142 121),(R Z7151 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z560,(R (R Z4324 u22 22) u86 86),Z560,Z560⟩,⟨(R u27 Z1559 27),(R Z5179 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2438,Z6390,Z2438,Z2438⟩,⟨Z3283,(R Z7354 u104 104),Z3283,Z3283⟩⟩,⟨⟨(R Z774 u80 80),Z4604,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1822,(R (R Z5445 u22 22) u86 86),Z1822,Z1822⟩,⟨(R (R u52 Z2668 52) u56 56),(R (R Z6763 u10 10) u74 74),(R (R u52 Z2668 52) u56 56),(R (R u52 Z2668 52) u56 56)⟩,⟨Z3469,(R Z7795 u99 99),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3817,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 Z1164 21),(R (R (R Z4806 u8 8) u22 22) u86 86),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u108 Z2154 108),Z5805,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2945 121),(R Z7010 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z4112,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u91 Z1426 91),(R (R Z5058 u22 22) u86 86),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2342,(R Z6134 u99 99),Z2342,Z2342⟩,⟨Z3182,(R (R Z7209 u10 10) u74 74),Z3182,Z3182⟩⟩,⟨⟨Z647,Z4384,Z647,Z647⟩,⟨(R u91 Z1598 91),(R (R Z5215 u22 22) u86 86),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2516 121),Z6552,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3304,(R Z7513 u99 99),Z3304,Z3304⟩⟩,⟨⟨(R u65 Z859 65),Z4662,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1890 101),(R (R Z5470 u22 22) u86 86),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 Z2738 101),(R Z6839 u99 99),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3861,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4846 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2251 108),(R Z5870 u56 56),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2979 121),(R (R (R Z7045 u10 10) u74 74) u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z346,Z4168,Z346,Z346⟩,⟨(R Z1498 u85 85),(R (R Z5088 u22 22) u86 86),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2374,(R (R (R Z6198 u10 10) u74 74) u99 99),Z2374,Z2374⟩,⟨Z3204,(R (R Z7252 u10 10) u74 74),Z3204,Z3204⟩⟩,⟨⟨(R u16 Z685 16),Z4476,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z5326 u22 22) u86 86),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2584,(R Z6610 u104 104),Z2584,Z2584⟩,⟨Z3322,(R Z7545 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R Z930 u86 86),(R Z4716 u56 56),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u101 Z1938 101),(R (R Z5491 u22 22) u86 86),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2800,Z6869,Z2800,Z2800⟩,Z3599⟩⟩,⟨⟨⟨Z161,Z3891,Z161,Z161⟩,⟨(R Z1358 u74 74),(R (R Z4872 u8 8) u56 56),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 Z2267 108),Z6029,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R Z3075 u44 44),Z7118,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u65 Z447 65),Z4252,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1530,Z5150,Z1530,Z1530⟩,⟨Z2406,Z6254,Z2406,Z2406⟩,⟨Z3257,(R (R Z7280 u10 10) u74 74),Z3257,Z3257⟩⟩,⟨⟨(R u16 Z726 16),Z4548,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1752,Z5405,Z1752,Z1752⟩,⟨Z2633,Z6730,Z2633,Z2633⟩,⟨Z3380,Z7756,Z3380,Z3380⟩⟩,⟨⟨(R u91 Z977 91),(R Z4757 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1998 101),(R Z5583 u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2842,(R (R (R Z6909 u10 10) u74 74) u104 104),Z2842,Z2842⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3746,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1057 21),(R Z4791 u8 8),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z2112,Z5772,Z2112,Z2112⟩,⟨(R u121 Z2933 121),(R Z6992 u99 99),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z189,(R Z4042 u8 8),Z189,Z189⟩,⟨(R u27 Z1397 27),(R Z4902 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2311 101),Z6095,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3150 121),(R (R Z7178 u10 10) u74 74),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R (R Z4336 u22 22) u86 86),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u27 Z1566 27),Z5184,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u16 Z2445 16),(R Z6498 u99 99),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3291,Z7360,Z3291,Z3291⟩⟩,⟨⟨(R u16 Z787 16),Z4620,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u52 Z1830 52),(R (R Z5453 u22 22) u86 86),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2700,(R Z6771 u104 104),Z2700,Z2700⟩,⟨Z3475,(R Z7806 u104 104),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1196 u85 85) u88 88),(R (R (R Z4811 u8 8) u22 22) u86 86),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R Z2168 u74 74),(R Z5847 u56 56),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u57 Z2950 57),(R Z7015 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z297 u86 86),Z4128,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u91 Z1430 91),Z5067,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2351 u38 38),(R (R Z6170 u10 10) u74 74),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3188,(R (R Z7214 u10 10) u74 74),Z3188,Z3188⟩⟩,⟨⟨Z665,Z4416,Z665,Z665⟩,⟨(R u24 (R u16 Z1620 16) 24),(R (R Z5221 u22 22) u86 86),(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨Z2537,(R (R Z6572 u99 99) u104 104),Z2537,Z2537⟩,⟨Z3308,Z7526,Z3308,Z3308⟩⟩,⟨⟨Z898,Z4672,Z898,Z898⟩,⟨(R u101 Z1894 101),(R (R Z5474 u22 22) u86 86),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6845,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3868,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4855 u8 8) u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2255 108),Z5958,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z2998,(R (R Z7051 u10 10) u74 74),Z2998,Z2998⟩⟩,⟨⟨Z350,Z4178,Z350,Z350⟩,⟨Z1503,(R (R Z5092 u22 22) u86 86),Z1503,Z1503⟩,⟨Z2379,(R (R (R Z6203 u10 10) u74 74) u104 104),Z2379,Z2379⟩,⟨Z3208,(R (R (R (R Z7257 u10 10) u74 74) u99 99) u104 104),Z3208,Z3208⟩⟩,⟨⟨Z705,Z4496,Z705,Z705⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5376,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2588 u116 116),(R Z6624 u104 104),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3339,(R Z7703 u99 99),Z3339,Z3339⟩⟩,⟨⟨(R Z934 u86 86),Z4726,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R Z1957 u104 104),(R (R Z5496 u22 22) u86 86),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R Z2804 u86 86),Z6891,(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3620⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z3988 u8 8),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u91 Z1379 91),(R Z4876 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2271 108),(R (R Z6033 u10 10) u74 74),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3105,Z7131,Z3105,Z3105⟩⟩,⟨⟨(R u27 Z518 27),Z4276,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1538,Z5154,Z1538,Z1538⟩,⟨Z2417,(R Z6263 u104 104),Z2417,Z2417⟩,⟨Z3262,(R (R Z7285 u10 10) u74 74),Z3262,Z3262⟩⟩,⟨⟨(R u16 Z733 16),Z4560,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1761,(R Z5414 u56 56),Z1761,Z1761⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z6740 u104 104),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3386,(R (R Z7771 u99 99) u104 104),Z3386,Z3386⟩⟩,⟨⟨Z985,(R Z4762 u8 8),Z985,Z985⟩,⟨(R (R Z2032 u38 38) u56 56),Z5710,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨Z2854,(R (R Z6915 u10 10) u74 74),Z2854,Z2854⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u52 (R u24 Z1002 24) 52),(R Z4767 u8 8),(R u52 (R u24 Z1002 24) 52),(R u52 (R u24 Z1002 24) 52)⟩,⟨Z2064,Z5736,Z2064,Z2064⟩,⟨Z2887,Z6926,Z2887,Z2887⟩⟩,⟨⟨Z175,(R Z4010 u8 8),Z175,Z175⟩,⟨(R u91 Z1384 91),(R (R Z4885 u8 8) u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2276,Z6061,Z2276,Z2276⟩,⟨(R u57 Z3117 57),(R Z7142 u99 99),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4296,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1548 u86 86),(R Z5168 u56 56),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2430,(R Z6365 u99 99),Z2430,Z2430⟩,⟨Z3268,Z7317,Z3268,Z3268⟩⟩,⟨⟨Z765,(R Z4576 u56 56),Z765,Z765⟩,⟨Z1786,(R (R (R Z5427 u22 22) u56 56) u86 86),Z1786,Z1786⟩,⟨(R u52 Z2655 52),(R (R Z6754 u10 10) u74 74),(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3437,(R Z7784 u99 99),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R (R Z4799 u8 8) u22 22) u86 86),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R Z2139 u10 10) u44 44),(R Z5779 u56 56),(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,⟨(R u121 Z2938 121),Z7000,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4084,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u27 Z1403 27),(R (R Z4955 u22 22) u86 86),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2322 101),(R (R Z6101 u10 10) u74 74),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3173,(R (R Z7185 u10 10) u74 74),Z3173,Z3173⟩⟩,⟨⟨Z621,(R (R (R Z4354 u22 22) u56 56) u86 86),Z621,Z621⟩,⟨(R u91 Z1585 91),Z5191,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u108 Z2462 108),(R Z6536 u99 99),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3297,(R Z7369 u99 99),Z3297,Z3297⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4640,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R Z5462 u22 22) u86 86),(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R u37 Z2714 37),Z6801,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3517,(R Z7815 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3837,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R Z4828 u8 8),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨(R Z2194 u44 44),Z5852,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2956 57),Z7034,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4148,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u21 Z1467 21),Z5079,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2359,(R (R Z6189 u10 10) u74 74),Z2359,Z2359⟩,⟨Z3197,(R (R Z7243 u10 10) u74 74),Z3197,Z3197⟩⟩,⟨⟨Z671,Z4444,Z671,Z671⟩,⟨(R u24 (R u16 Z1626 16) 24),(R (R Z5317 u22 22) u86 86),(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨(R u52 Z2554 52),(R Z6590 u99 99),(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3313,(R Z7536 u99 99),Z3313,Z3313⟩⟩,⟨⟨Z911,Z4692,Z911,Z911⟩,⟨(R u101 Z1899 101),(R (R Z5481 u22 22) u86 86),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2780,(R Z6853 u99 99),Z2780,Z2780⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3879,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1331 u10 10),(R Z4862 u8 8),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u108 Z2260 108),Z5974,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7060 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4196 u22 22) u86 86),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1512,(R (R Z5100 u22 22) u86 86),Z1512,Z1512⟩,⟨Z2389,(R (R Z6212 u10 10) u74 74),Z2389,Z2389⟩,⟨Z3233,(R (R (R Z7264 u10 10) u74 74) u99 99),Z3233,Z3233⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4528,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1712,(R Z5386 u56 56),Z1712,Z1712⟩,⟨(R Z2593 u116 116),Z6678,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3357,(R Z7740 u99 99),Z3357,Z3357⟩⟩,⟨⟨(R u27 Z945 27),(R (R (R Z4736 u8 8) u22 22) u86 86),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1962 37),(R (R (R Z5505 u22 22) u56 56) u86 86),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2830 u56 56),Z6899,(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3718,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1018,(R Z4781 u8 8),Z1018,Z1018⟩,⟨(R u57 Z2076 57),(R Z5748 u56 56),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z6950 u99 99),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z181,(R Z4024 u8 8),Z181,Z181⟩,⟨(R u91 Z1389 91),(R (R Z4890 u8 8) u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2285 37),(R Z6068 u99 99),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3136 121),(R Z7147 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4312,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1552 u86 86),Z5175,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2434,(R Z6372 u104 104),Z2434,Z2434⟩,⟨Z3276,Z7347,Z3276,Z3276⟩⟩,⟨⟨(R Z771 u80 80),Z4592,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1818,(R (R Z5441 u22 22) u86 86),Z1818,Z1818⟩,⟨(R u52 Z2662 52),(R (R Z6759 u10 10) u74 74),(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3445,(R Z7789 u99 99),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3813,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 (R u21 Z1151 21) 24),(R (R (R Z4803 u8 8) u22 22) u86 86),(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u108 Z2144 108),Z5796,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2942 121),(R Z7006 u99 99),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4100,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1423 91),(R Z5047 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2336,Z6114,Z2336,Z2336⟩,⟨Z3179,(R (R Z7205 u10 10) u74 74),Z3179,Z3179⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z4364 u22 22) u86 86),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1592 91),(R (R Z5211 u22 22) u86 86),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6540 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3301,(R Z7375 u104 104),Z3301,Z3301⟩⟩,⟨⟨Z830,Z4656,Z830,Z830⟩,⟨(R u37 Z1885 37),(R (R Z5467 u22 22) u86 86),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2729 101),Z6829,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3525,Z7835,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1254,(R Z4838 u8 8),Z1254,Z1254⟩,⟨(R u108 Z2203 108),(R Z5863 u56 56),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2976 121),(R (R Z7042 u10 10) u74 74),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z332,Z4160,Z332,Z332⟩,⟨(R Z1494 u85 85),(R Z5084 u56 56),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2369,(R (R Z6194 u10 10) u74 74),Z2369,Z2369⟩,⟨Z3201,(R (R (R Z7248 u10 10) u74 74) u99 99),Z3201,Z3201⟩⟩,⟨⟨Z679,Z4460,Z679,Z679⟩,⟨(R Z1654 u88 88),(R (R (R Z5323 u22 22) u56 56) u86 86),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2573,(R Z6600 u99 99),Z2573,Z2573⟩,⟨Z3317,(R Z7541 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z924,Z4708,Z924,Z924⟩,⟨(R u101 Z1904 101),(R (R Z5488 u22 22) u86 86),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2791,(R Z6858 u104 104),Z2791,Z2791⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3883,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1355,(R Z4866 u8 8),Z1355,Z1355⟩,⟨(R u108 Z2264 108),(R Z5996 u99 99),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3052,(R Z7087 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z406,Z4228,Z406,Z406⟩,⟨(R Z1526 u22 22),Z5141,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2401,(R (R Z6224 u10 10) u74 74),Z2401,Z2401⟩,⟨Z3245,(R (R (R Z7270 u10 10) u74 74) u104 104),Z3245,Z3245⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z4542,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R Z1735 u38 38),Z5401,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2600 52),(R Z6722 u99 99),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3375,(R Z7746 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u91 Z970 91),(R Z4752 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1972 37),(R Z5538 u56 56),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2839,(R (R Z6906 u10 10) u74 74),Z2839,Z2839⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3737,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z1038 u88 88) u116 116),(R Z4787 u8 8),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u121 Z2102 121),Z5769,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2930 121),(R Z6983 u99 99),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z186,(R (R Z4035 u8 8) u56 56),Z186,Z186⟩,⟨(R u91 Z1393 91),(R (R Z4899 u8 8) u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2304 101),Z6084,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3143 121),Z7158,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z565,(R (R Z4326 u22 22) u86 86),Z565,Z565⟩,⟨(R u27 Z1560 27),Z5180,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u16 Z2439 16),Z6392,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨(R Z3288 u56 56),Z7356,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4608 u56 56),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u52 Z1824 52),(R (R (R Z5450 u22 22) u56 56) u86 86),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R (R u52 Z2670 52) u56 56),Z6765,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,⟨Z3470,(R Z7796 u99 99),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3818,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1193,(R (R (R Z4807 u8 8) u22 22) u86 86),Z1193,Z1193⟩,⟨(R u108 Z2155 108),Z5814,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2946,(R Z7011 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R Z294 u86 86),Z4116,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u91 Z1427 91),Z5063,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2345,(R Z6136 u99 99),Z2345,Z2345⟩,⟨Z3184,(R (R Z7210 u10 10) u74 74),Z3184,Z3184⟩⟩,⟨⟨Z648,Z4396,Z648,Z648⟩,⟨Z1606,(R (R Z5216 u22 22) u86 86),Z1606,Z1606⟩,⟨(R u121 Z2523 121),Z6558,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3305,(R Z7522 u99 99),Z3305,Z3305⟩⟩,⟨⟨(R u65 Z866 65),Z4664,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1891 101),(R (R Z5471 u22 22) u86 86),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2740 101),(R Z6840 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3863,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4847 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2252 108),(R Z5871 u56 56),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2980 121),(R (R Z7047 u10 10) u74 74),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z347,Z4170,Z347,Z347⟩,⟨(R Z1499 u85 85),(R (R Z5089 u22 22) u86 86),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2376,(R (R (R Z6200 u10 10) u74 74) u99 99),Z2376,Z2376⟩,⟨Z3205,(R (R Z7254 u10 10) u74 74),Z3205,Z3205⟩⟩,⟨⟨(R u16 Z686 16),Z4480,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5353,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2585,(R Z6611 u104 104),Z2585,Z2585⟩,⟨Z3326,(R Z7688 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R Z931 u86 86),(R Z4720 u56 56),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u101 Z1939 101),(R (R Z5492 u22 22) u86 86),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2801 u86 86),Z6871,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3602⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z3976 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u27 Z1372 27),(R Z4873 u8 8),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2268 108),Z6030,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u108 Z3090 108),(R Z7119 u99 99),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4256 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1532,Z5151,Z1532,Z1532⟩,⟨Z2411,(R Z6258 u99 99),Z2411,Z2411⟩,⟨Z3258,(R (R Z7281 u10 10) u74 74),Z3258,Z3258⟩⟩,⟨⟨(R u16 Z728 16),Z4550,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1755,(R Z5408 u56 56),Z1755,Z1755⟩,⟨(R (R Z2641 u99 99) u116 116),(R (R Z6731 u10 10) u74 74),(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,⟨Z3382,Z7757,Z3382,Z3382⟩⟩,⟨⟨(R u91 Z979 91),(R Z4758 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1999 101),Z5584,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2849,(R (R Z6911 u10 10) u74 74),Z2849,Z2849⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3747,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z4793 u8 8),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨Z2117,Z5773,Z2117,Z2117⟩,⟨(R u121 Z2934 121),(R Z6993 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z190,(R Z4044 u8 8),Z190,Z190⟩,⟨(R u27 Z1398 27),(R Z4903 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2313 101),Z6096,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3155,(R (R (R Z7179 u10 10) u74 74) u99 99),Z3155,Z3155⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4340 u22 22) u86 86),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1570 27),(R Z5187 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2449,(R Z6500 u99 99),Z2449,Z2449⟩,⟨Z3293,(R (R Z7362 u99 99) u104 104),Z3293,Z3293⟩⟩,⟨⟨(R u16 Z789 16),Z4624,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1831,(R (R Z5454 u22 22) u86 86),Z1831,Z1831⟩,⟨(R u37 Z2703 37),Z6796,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3489,(R Z7807 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3824,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1197 u85 85) u88 88),(R (R (R Z4812 u8 8) u22 22) u86 86),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2170,(R Z5848 u56 56),Z2170,Z2170⟩,⟨(R u57 Z2951 57),Z7022,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4130 u22 22) u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1446,Z5070,Z1446,Z1446⟩,⟨(R Z2353 u38 38),(R (R Z6172 u10 10) u74 74),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3192,(R (R Z7238 u10 10) u74 74),Z3192,Z3192⟩⟩,⟨⟨Z666,Z4424,Z666,Z666⟩,⟨(R u24 Z1621 24),(R Z5294 u56 56),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2541,(R Z6578 u99 99),Z2541,Z2541⟩,⟨Z3309,Z7528,Z3309,Z3309⟩⟩,⟨⟨(R Z905 u22 22),Z4676,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u101 Z1895 101),(R (R (R Z5477 u22 22) u56 56) u86 86),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z6847,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3873,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4856 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2256 108),(R (R Z5961 u10 10) u74 74),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7052 u10 10) u74 74),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z352,Z4180,Z352,Z352⟩,⟨Z1504,(R (R Z5093 u22 22) u86 86),Z1504,Z1504⟩,⟨Z2380,(R (R (R Z6204 u10 10) u74 74) u104 104),Z2380,Z2380⟩,⟨Z3209,(R (R (R Z7259 u10 10) u74 74) u99 99),Z3209,Z3209⟩⟩,⟨⟨Z706,Z4516,Z706,Z706⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5377,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2589 u116 116),(R Z6628 u104 104),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3341,(R (R Z7733 u99 99) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R Z935 u86 86),Z4728,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1958,(R (R (R Z5499 u22 22) u56 56) u86 86),Z1958,Z1958⟩,⟨(R Z2805 u86 86),(R Z6892 u99 99),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3632⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R (R Z3990 u8 8) u22 22) u86 86),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u91 Z1380 91),(R Z4880 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2272 108),(R (R Z6034 u10 10) u74 74),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z3106 57),Z7135,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4280,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1539,Z5155,Z1539,Z1539⟩,⟨Z2418,(R Z6264 u104 104),Z2418,Z2418⟩,⟨Z3263,(R (R Z7290 u10 10) u74 74),Z3263,Z3263⟩⟩,⟨⟨(R u16 Z734 16),Z4564,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1762,Z5417,Z1762,Z1762⟩,⟨(R Z2646 u99 99),Z6742,(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3388,(R (R Z7773 u99 99) u104 104),Z3388,Z3388⟩⟩,⟨⟨Z989,(R Z4763 u8 8),Z989,Z989⟩,⟨(R (R Z2033 u8 8) u38 38),Z5714,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2855,(R (R Z6916 u10 10) u74 74),Z2855,Z2855⟩,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3713,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u52 Z1005 52),(R Z4768 u8 8),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u57 Z2067 57),Z5737,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),Z6927,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z176,(R Z4012 u8 8),Z176,Z176⟩,⟨(R u91 Z1385 91),(R Z4886 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2278 37),Z6063,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3118 57),(R Z7143 u99 99),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4300 u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1549,Z5171,Z1549,Z1549⟩,⟨Z2431,(R Z6366 u99 99),Z2431,Z2431⟩,⟨Z3270,Z7318,Z3270,Z3270⟩⟩,⟨⟨Z766,Z4580,Z766,Z766⟩,⟨Z1787,(R (R Z5431 u22 22) u86 86),Z1787,Z1787⟩,⟨(R u52 Z2656 52),(R (R (R Z6755 u10 10) u74 74) u99 99),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3439,(R Z7785 u99 99),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3799,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1148,(R (R (R Z4800 u8 8) u22 22) u86 86),Z1148,Z1148⟩,⟨(R (R Z2140 u10 10) u44 44),Z5780,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u121 Z2939 121),(R (R Z7001 u99 99) u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4088,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1404 27),Z4988,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2325,(R (R Z6102 u10 10) u74 74),Z2325,Z2325⟩,⟨Z3174,(R (R Z7186 u10 10) u74 74),Z3174,Z3174⟩⟩,⟨⟨(R Z639 u5 5),(R (R (R Z4355 u22 22) u56 56) u86 86),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1586 91),(R (R Z5193 u22 22) u86 86),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2464,(R Z6537 u104 104),Z2464,Z2464⟩,⟨Z3298,(R Z7371 u104 104),Z3298,Z3298⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4644,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u37 Z1878 37),(R (R Z5463 u22 22) u86 86),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6803,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3519,(R Z7816 u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3840,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R Z4832 u8 8),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨(R Z2195 u44 44),(R Z5853 u56 56),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2973 121),Z7036,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4150,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1470,Z5081,Z1470,Z1470⟩,⟨Z2361,(R (R Z6190 u10 10) u74 74),Z2361,Z2361⟩,⟨Z3198,(R (R Z7245 u10 10) u74 74),Z3198,Z3198⟩⟩,⟨⟨(R u16 Z673 16),Z4448,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1636,(R (R Z5318 u22 22) u86 86),Z1636,Z1636⟩,⟨(R u52 Z2555 52),(R Z6592 u99 99),(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3314,(R Z7537 u99 99),Z3314,Z3314⟩⟩,⟨⟨Z913,(R Z4696 u56 56),Z913,Z913⟩,⟨(R u101 Z1901 101),(R (R (R Z5484 u22 22) u56 56) u86 86),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2781,(R Z6854 u99 99),Z2781,Z2781⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3880,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1344,(R Z4863 u8 8),Z1344,Z1344⟩,⟨(R u108 Z2261 108),Z5986,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7065,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4212,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1513,(R (R Z5101 u22 22) u86 86),Z1513,Z1513⟩,⟨Z2392,(R (R Z6221 u10 10) u74 74),Z2392,Z2392⟩,⟨Z3234,(R (R (R Z7266 u10 10) u74 74) u104 104),Z3234,Z3234⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4532,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1726,Z5388,Z1726,Z1726⟩,⟨Z2594,Z6710,Z2594,Z2594⟩,⟨Z3359,(R Z7742 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u27 Z947 27),(R Z4745 u8 8),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u37 Z1969 37),(R (R Z5506 u22 22) u86 86),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2834,Z6900,Z2834,Z2834⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3719,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1029,(R Z4782 u8 8),Z1029,Z1029⟩,⟨(R u121 Z2093 121),(R Z5749 u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2915 57),(R Z6951 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z182,(R Z4026 u8 8),Z182,Z182⟩,⟨(R u91 Z1390 91),(R (R Z4894 u8 8) u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2290 37),(R Z6070 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3137 121),(R Z7149 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4316 u22 22) u86 86),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1554 27),Z5177,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2435,Z6380,Z2435,Z2435⟩,⟨Z3277,Z7351,Z3277,Z3277⟩⟩,⟨⟨(R Z772 u80 80),Z4596,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1819,(R (R Z5443 u22 22) u86 86),Z1819,Z1819⟩,⟨(R u52 Z2663 52),(R (R Z6761 u10 10) u74 74),(R u52 Z2663 52),(R u52 Z2663 52)⟩,⟨Z3447,(R Z7790 u99 99),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3814,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 (R u21 Z1152 21) 24),(R (R (R Z4804 u8 8) u22 22) u86 86),(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u108 Z2145 108),Z5797,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2943 121),(R Z7007 u99 99),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z4104,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1424 91),(R Z5051 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2339,Z6126,Z2339,Z2339⟩,⟨Z3180,(R (R (R Z7206 u10 10) u74 74) u99 99),Z3180,Z3180⟩⟩,⟨⟨(R Z644 u5 5),(R (R Z4368 u22 22) u86 86),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1596 91),(R (R Z5213 u22 22) u86 86),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2488,Z6548,Z2488,Z2488⟩,⟨Z3302,(R Z7376 u104 104),Z3302,Z3302⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4659 u56 56),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z5468 u22 22) u86 86),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u101 Z2732 101),(R Z6830 u99 99),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3545,Z7836,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3859,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4840 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2222 u99 99),(R Z5865 u56 56),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u121 Z2977 121),(R (R Z7043 u10 10) u74 74),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z334,Z4162,Z334,Z334⟩,⟨(R Z1495 u85 85),Z5085,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2370,(R (R Z6195 u10 10) u74 74),Z2370,Z2370⟩,⟨Z3202,(R (R (R Z7249 u10 10) u74 74) u104 104),Z3202,Z3202⟩⟩,⟨⟨Z680,Z4468,Z680,Z680⟩,⟨(R Z1655 u80 80),(R (R Z5324 u22 22) u86 86),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2574,(R Z6606 u104 104),Z2574,Z2574⟩,⟨Z3319,(R Z7543 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z925,(R Z4711 u56 56),Z925,Z925⟩,⟨(R u101 Z1936 101),(R (R Z5489 u22 22) u86 86),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2793,(R Z6860 u104 104),Z2793,Z2793⟩,Z3593⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3886,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R Z1356 u74 74),(R Z4867 u8 8),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2265 108),(R Z5998 u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u52 Z3063 52),Z7092,(R u52 Z3063 52),(R u52 Z3063 52)⟩⟩,⟨⟨(R u1 Z417 1),Z4232,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1527,(R Z5144 u56 56),Z1527,Z1527⟩,⟨Z2403,(R (R Z6230 u10 10) u74 74),Z2403,Z2403⟩,⟨Z3246,(R (R (R Z7271 u10 10) u74 74) u104 104),Z3246,Z3246⟩⟩,⟨⟨Z724,Z4544,Z724,Z724⟩,⟨(R Z1737 u38 38),Z5403,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u52 Z2601 52),(R Z6723 u104 104),(R u52 Z2601 52),(R u52 Z2601 52)⟩,⟨Z3376,(R Z7747 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u91 Z971 91),(R (R (R Z4753 u8 8) u22 22) u86 86),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1973 37),(R Z5568 u56 56),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2840,(R (R Z6907 u10 10) u74 74),Z2840,Z2840⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3742,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1040 u88 88) u116 116),(R Z4789 u8 8),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u121 Z2106 121),(R Z5770 u56 56),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2931 121),Z6986,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z187,(R (R Z4036 u8 8) u56 56),Z187,Z187⟩,⟨(R u27 Z1395 27),(R (R Z4900 u8 8) u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2307 101),Z6092,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3144 121),Z7160,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4328 u22 22) u86 86),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u27 Z1564 27),Z5182,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2443,Z6494,Z2443,Z2443⟩,⟨(R Z3289 u56 56),Z7357,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨(R u16 Z783 16),Z4612,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1825,(R (R Z5451 u22 22) u86 86),Z1825,Z1825⟩,⟨(R (R u52 Z2672 52) u56 56),Z6769,(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,⟨Z3472,(R Z7803 u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z35,Z3820,Z35,Z35⟩,⟨Z1194,(R (R (R (R Z4809 u8 8) u22 22) u56 56) u86 86),Z1194,Z1194⟩,⟨(R u108 Z2157 108),(R Z5819 u56 56),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2947 57),(R Z7013 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z295,Z4120,Z295,Z295⟩,⟨(R u91 Z1428 91),Z5065,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2348,Z6146,Z2348,Z2348⟩,⟨Z3186,(R (R Z7212 u10 10) u74 74),Z3186,Z3186⟩⟩,⟨⟨Z656,Z4404,Z656,Z656⟩,⟨(R u24 (R u16 Z1614 16) 24),(R (R (R Z5218 u22 22) u56 56) u86 86),(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,⟨(R u121 Z2529 121),Z6561,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3306,(R Z7523 u104 104),Z3306,Z3306⟩⟩,⟨⟨(R Z878 u85 85),Z4666,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 Z1892 101),(R (R Z5472 u22 22) u86 86),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2753,Z6842,Z2753,Z2753⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3864,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4849 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2253 108),Z5943,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2981 121),(R (R Z7048 u10 10) u74 74),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z348,Z4172,Z348,Z348⟩,⟨Z1500,(R (R Z5090 u22 22) u86 86),Z1500,Z1500⟩,⟨Z2377,(R (R (R Z6201 u10 10) u74 74) u104 104),Z2377,Z2377⟩,⟨Z3206,(R (R Z7255 u10 10) u74 74),Z3206,Z3206⟩⟩,⟨⟨(R u16 Z687 16),Z4488,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1659,Z5363,Z1659,Z1659⟩,⟨Z2586,(R Z6612 u104 104),Z2586,Z2586⟩,⟨Z3331,Z7691,Z3331,Z3331⟩⟩,⟨⟨(R Z932 u86 86),Z4722,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u101 Z1940 101),(R (R Z5493 u22 22) u86 86),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2802 u86 86),Z6872,(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3603⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z3978 u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u27 Z1377 27),(R Z4874 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2269 108),Z6031,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u108 Z3097 108),(R Z7128 u99 99),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R Z455 u74 74),Z4264,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1533,Z5152,Z1533,Z1533⟩,⟨Z2414,(R Z6260 u99 99),Z2414,Z2414⟩,⟨Z3259,(R (R Z7282 u10 10) u74 74),Z3259,Z3259⟩⟩,⟨⟨(R u16 Z729 16),Z4552,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1759,Z5409,Z1759,Z1759⟩,⟨(R Z2642 u116 116),Z6734,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3384,Z7761,Z3384,Z3384⟩⟩,⟨⟨(R u91 Z980 91),(R Z4759 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z2000 101),Z5585,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2850,(R (R Z6912 u10 10) u74 74),Z2850,Z2850⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3749,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R Z4795 u8 8) u56 56),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨Z2122,Z5774,Z2122,Z2122⟩,⟨(R u121 Z2935 121),Z6996,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z191,Z4052,Z191,Z191⟩,⟨(R u27 Z1399 27),(R (R Z4906 u22 22) u86 86),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2316 101),Z6097,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3158,(R (R (R Z7180 u10 10) u74 74) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4344 u22 22) u86 86),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1571 27),(R Z5188 u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u16 Z2450 16),Z6512,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3294,(R Z7364 u99 99),Z3294,Z3294⟩⟩,⟨⟨(R u16 Z790 16),Z4628,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u52 Z1834 52),(R (R Z5457 u22 22) u86 86),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u37 Z2706 37),(R Z6797 u99 99),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3491,(R Z7809 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3825,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z4815 u8 8),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2181,(R Z5849 u56 56),Z2181,Z2181⟩,⟨(R u57 Z2952 57),Z7025,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z300,(R (R Z4132 u22 22) u86 86),Z300,Z300⟩,⟨Z1447,Z5072,Z1447,Z1447⟩,⟨(R Z2354 u38 38),(R (R Z6177 u10 10) u74 74),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3193,(R (R (R Z7239 u10 10) u74 74) u99 99),Z3193,Z3193⟩⟩,⟨⟨Z668,Z4428,Z668,Z668⟩,⟨(R u16 Z1622 16),(R (R Z5313 u22 22) u86 86),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u52 Z2544 52),(R Z6580 u99 99),(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3310,(R (R Z7531 u99 99) u104 104),Z3310,Z3310⟩⟩,⟨⟨(R Z906 u22 22),(R Z4680 u56 56),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u101 Z1896 101),(R (R Z5478 u22 22) u86 86),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R Z6848 u99 99) u104 104),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3874,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1307,(R Z4857 u8 8),Z1307,Z1307⟩,⟨(R u108 Z2257 108),(R (R Z5962 u10 10) u74 74),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7054,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z380,Z4184,Z380,Z380⟩,⟨Z1506,(R (R Z5095 u22 22) u86 86),Z1506,Z1506⟩,⟨Z2381,(R (R Z6209 u10 10) u74 74),Z2381,Z2381⟩,⟨Z3210,(R (R (R Z7260 u10 10) u74 74) u99 99),Z3210,Z3210⟩⟩,⟨⟨Z707,Z4520,Z707,Z707⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5378 u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2590 u116 116),Z6654,(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3351,(R Z7735 u99 99),Z3351,Z3351⟩⟩,⟨⟨Z936,Z4730,Z936,Z936⟩,⟨(R u37 Z1959 37),(R (R Z5500 u22 22) u86 86),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2806,(R Z6893 u104 104),Z2806,Z2806⟩,Z3633⟩⟩,⟨⟨⟨Z172,(R (R (R Z3992 u8 8) u22 22) u86 86),Z172,Z172⟩,⟨(R u91 Z1381 91),(R Z4882 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2273 108),(R (R Z6036 u10 10) u74 74),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 Z3110 57),(R (R Z7137 u99 99) u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u27 Z528 27),Z4284,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1542,Z5156,Z1542,Z1542⟩,⟨Z2420,Z6276,Z2420,Z2420⟩,⟨Z3264,(R Z7311 u99 99),Z3264,Z3264⟩⟩,⟨⟨Z739,Z4568,Z739,Z739⟩,⟨Z1763,(R (R Z5420 u22 22) u86 86),Z1763,Z1763⟩,⟨(R u52 Z2649 52),(R (R Z6748 u10 10) u74 74),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3390,(R (R Z7774 u99 99) u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u24 Z995 24),(R (R Z4764 u8 8) u56 56),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z5732,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨Z2856,Z6921,Z2856,Z2856⟩,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3715,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u52 (R u24 Z1007 24) 52),(R Z4776 u8 8),(R u52 (R u24 Z1007 24) 52),(R u52 (R u24 Z1007 24) 52)⟩,⟨(R u57 Z2070 57),Z5740,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6930,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z178,(R Z4020 u8 8),Z178,Z178⟩,⟨(R u91 Z1387 91),(R Z4887 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2281 37),(R Z6065 u99 99),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z3123 57),(R Z7144 u99 99),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4304,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1550 u86 86),Z5172,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2432,(R Z6368 u99 99),Z2432,Z2432⟩,⟨Z3271,Z7343,Z3271,Z3271⟩⟩,⟨⟨Z768,Z4584,Z768,Z768⟩,⟨Z1788,(R (R Z5432 u22 22) u86 86),Z1788,Z1788⟩,⟨(R u52 Z2657 52),(R (R (R Z6756 u10 10) u74 74) u104 104),(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3441,(R Z7786 u99 99),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3810,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 (R u21 Z1149 21) 24),(R (R (R Z4801 u8 8) u22 22) u86 86),(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R (R Z2141 u10 10) u44 44),(R Z5783 u56 56),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u121 Z2940 121),(R Z7003 u99 99),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4092,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1421 91),(R Z5017 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2329,(R (R Z6103 u10 10) u74 74),Z2329,Z2329⟩,⟨Z3175,(R (R Z7187 u10 10) u74 74),Z3175,Z3175⟩⟩,⟨⟨(R Z640 u5 5),(R (R (R Z4356 u22 22) u56 56) u86 86),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1590 91),(R Z5204 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u108 Z2467 108),(R Z6538 u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3299,(R Z7372 u104 104),Z3299,Z3299⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4648,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u37 Z1879 37),(R (R Z5465 u22 22) u86 86),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6804,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3521,(R Z7817 u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3841,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R Z4834 u8 8) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨(R u108 Z2197 108),Z5854,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2974 121),(R (R Z7037 u10 10) u74 74),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z326 u5 5),Z4152,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1476,Z5082,Z1476,Z1476⟩,⟨Z2365,(R (R Z6191 u10 10) u74 74),Z2365,Z2365⟩,⟨Z3199,(R (R Z7246 u10 10) u74 74),Z3199,Z3199⟩⟩,⟨⟨(R u16 Z674 16),Z4452,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1645,(R (R Z5320 u22 22) u86 86),Z1645,Z1645⟩,⟨(R u52 Z2557 52),(R Z6594 u99 99),(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3315,(R Z7538 u99 99),Z3315,Z3315⟩⟩,⟨⟨Z918,Z4700,Z918,Z918⟩,⟨(R u101 Z1902 101),(R (R Z5485 u22 22) u86 86),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2784,(R Z6855 u99 99),Z2784,Z2784⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1351,(R (R Z4864 u8 8) u56 56),Z1351,Z1351⟩,⟨(R u108 Z2262 108),Z5990,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7084,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4220,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R Z1521 u22 22),(R Z5123 u56 56),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2394,(R (R Z6222 u10 10) u74 74),Z2394,Z2394⟩,⟨Z3239,(R (R (R Z7267 u10 10) u74 74) u104 104),Z3239,Z3239⟩⟩,⟨⟨(R Z721 u80 80),Z4536,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1733 u38 38),(R Z5393 u56 56),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u52 Z2595 52),Z6713,(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3372,(R Z7743 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u27 Z954 27),(R (R Z4747 u8 8) u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1970 37),(R (R Z5507 u22 22) u86 86),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2836,(R (R Z6901 u10 10) u74 74),Z2836,Z2836⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3722,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1036 u88 88),(R Z4783 u8 8),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u121 Z2096 121),Z5754,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2917 57),Z6956,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z184,(R Z4028 u8 8),Z184,Z184⟩,⟨(R u91 Z1391 91),(R Z4896 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2291 37),(R Z6072 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3138 121),(R Z7150 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4320 u22 22) u86 86),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1558 27),Z5178,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2437,Z6384,Z2437,Z2437⟩,⟨Z3280,(R Z7353 u99 99),Z3280,Z3280⟩⟩,⟨⟨(R Z773 u80 80),Z4600,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u52 Z1821 52),(R (R Z5444 u22 22) u86 86),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2667 52),(R (R Z6762 u10 10) u74 74),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3449,(R Z7794 u99 99),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3816,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1158 24),(R (R (R Z4805 u8 8) u22 22) u86 86),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2148,(R Z5798 u56 56),Z2148,Z2148⟩,⟨(R u121 Z2944 121),(R Z7008 u99 99),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R Z4108 u56 56),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1425 91),(R Z5053 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2341,Z6130,Z2341,Z2341⟩,⟨Z3181,(R (R (R Z7207 u10 10) u74 74) u104 104),Z3181,Z3181⟩⟩,⟨⟨Z645,Z4380,Z645,Z645⟩,⟨(R u91 Z1597 91),(R (R Z5214 u22 22) u86 86),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 Z2490 57),Z6550,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3303,Z7383,Z3303,Z3303⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4660 u56 56),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u101 Z1889 101),(R (R (R Z5469 u22 22) u56 56) u86 86),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 Z2734 101),Z6833,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3546,Z7848,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z88,Z3860,Z88,Z88⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4842 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2250 108),(R Z5869 u56 56),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2978 121),(R (R (R Z7044 u10 10) u74 74) u99 99),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z335,Z4164,Z335,Z335⟩,⟨Z1496,Z5086,Z1496,Z1496⟩,⟨Z2371,(R (R Z6196 u10 10) u74 74),Z2371,Z2371⟩,⟨Z3203,(R (R Z7251 u10 10) u74 74),Z3203,Z3203⟩⟩,⟨⟨Z681,Z4472,Z681,Z681⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5325 u22 22) u86 86),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2577,(R Z6608 u104 104),Z2577,Z2577⟩,⟨Z3321,(R Z7544 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z929,(R Z4712 u56 56),Z929,Z929⟩,⟨(R u101 Z1937 101),(R (R (R Z5490 u22 22) u56 56) u86 86),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2796,(R Z6862 u104 104),Z2796,Z2796⟩,Z3596⟩⟩,⟨⟨⟨Z141,Z3888,Z141,Z141⟩,⟨(R Z1357 u74 74),(R Z4869 u8 8),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u108 Z2266 108),(R Z6000 u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u52 Z3070 52),Z7093,(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4240 u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1529,Z5148,Z1529,Z1529⟩,⟨Z2404,(R (R Z6232 u10 10) u74 74),Z2404,Z2404⟩,⟨Z3251,(R (R Z7278 u10 10) u74 74),Z3251,Z3251⟩⟩,⟨⟨(R u16 Z725 16),Z4546,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1750,(R Z5404 u56 56),Z1750,Z1750⟩,⟨(R u52 Z2604 52),Z6729,(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3378,Z7754,Z3378,Z3378⟩⟩,⟨⟨(R u91 Z973 91),(R Z4756 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1974 37),Z5569,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2841,(R (R (R Z6908 u10 10) u74 74) u99 99),Z2841,Z2841⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3743,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1041 u88 88) u116 116),(R Z4790 u8 8),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u121 Z2109 121),Z5771,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2932 121),Z6990,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z188,(R Z4038 u8 8),Z188,Z188⟩,⟨(R u27 Z1396 27),(R Z4901 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2310 101),Z6093,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3149 121),(R (R Z7174 u10 10) u74 74),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4332 u22 22) u86 86),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u27 Z1565 27),(R Z5183 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u16 Z2444 16),Z6496,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨(R Z3290 u56 56),Z7359,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R u16 Z784 16),Z4616,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u52 Z1828 52),(R (R Z5452 u22 22) u86 86),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R (R u52 Z2673 52) u56 56),(R Z6770 u99 99),(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,⟨Z3473,(R Z7805 u104 104),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3821,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1195 u85 85) u88 88),(R (R (R Z4810 u8 8) u22 22) u86 86),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2160,Z5841,Z2160,Z2160⟩,⟨(R u57 Z2949 57),(R Z7014 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z296 u86 86),Z4126,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u91 Z1429 91),Z5066,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2350 u38 38),Z6158,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3187,(R (R Z7213 u10 10) u74 74),Z3187,Z3187⟩⟩,⟨⟨Z657,Z4412,Z657,Z657⟩,⟨(R u16 Z1616 16),(R (R Z5219 u22 22) u86 86),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u121 Z2532 121),(R (R Z6570 u99 99) u104 104),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3307,Z7525,Z3307,Z3307⟩⟩,⟨⟨Z883,Z4668,Z883,Z883⟩,⟨(R u101 Z1893 101),(R (R Z5473 u22 22) u86 86),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2758,Z6843,Z2758,Z2758⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3866,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4852 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2254 108),Z5956,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2982 121),(R (R Z7050 u10 10) u74 74),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z349,(R Z4176 u56 56),Z349,Z349⟩,⟨Z1501,(R (R Z5091 u22 22) u86 86),Z1501,Z1501⟩,⟨Z2378,(R (R (R Z6202 u10 10) u74 74) u104 104),Z2378,Z2378⟩,⟨Z3207,(R (R Z7256 u10 10) u74 74),Z3207,Z3207⟩⟩,⟨⟨Z691,Z4492,Z691,Z691⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5369 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2587,(R Z6620 u104 104),Z2587,Z2587⟩,⟨Z3337,(R Z7699 u99 99),Z3337,Z3337⟩⟩,⟨⟨Z933,Z4724,Z933,Z933⟩,⟨(R u101 Z1941 101),(R (R Z5494 u22 22) u86 86),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2803 u86 86),(R (R Z6884 u10 10) u74 74),(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3613⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z3986 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u91 Z1378 91),(R Z4875 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2270 108),Z6032,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R Z3100 u116 116),(R Z7129 u104 104),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z512,Z4272,Z512,Z512⟩,⟨Z1536,(R Z5153 u56 56),Z1536,Z1536⟩,⟨Z2416,(R Z6262 u104 104),Z2416,Z2416⟩,⟨Z3260,(R (R Z7284 u10 10) u74 74),Z3260,Z3260⟩⟩,⟨⟨(R u16 Z732 16),Z4556,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1760,(R Z5412 u56 56),Z1760,Z1760⟩,⟨(R (R Z2644 u99 99) u116 116),(R Z6739 u99 99),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,⟨Z3385,(R (R Z7770 u99 99) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u91 Z982 91),(R Z4761 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2016,(R Z5689 u56 56),Z2016,Z2016⟩,⟨Z2853,(R (R Z6914 u10 10) u74 74),Z2853,Z2853⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3750,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R Z4797 u8 8),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨Z2134,(R Z5775 u56 56),Z2134,Z2134⟩,⟨(R u121 Z2936 121),Z6998,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z192,Z4060,Z192,Z192⟩,⟨(R u27 Z1400 27),(R (R Z4937 u22 22) u86 86),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2317 101),Z6098,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3162,(R (R Z7182 u10 10) u74 74),Z3162,Z3162⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R (R Z4348 u22 22) u86 86),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R u91 Z1580 91),(R Z5189 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u16 Z2451 16),(R Z6533 u99 99),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3295,(R Z7365 u99 99),Z3295,Z3295⟩⟩,⟨⟨(R u16 Z793 16),Z4632,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u52 Z1837 52),(R (R (R Z5460 u22 22) u56 56) u86 86),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u37 Z2708 37),(R Z6798 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3495,(R Z7810 u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3833,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1206 24),(R Z4826 u8 8),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2188,Z5850,Z2188,Z2188⟩,⟨(R u57 Z2953 57),Z7026,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4140,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u21 Z1455 21),(R (R Z5073 u22 22) u86 86),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2355 u38 38),(R (R Z6178 u10 10) u74 74),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3194,(R (R (R Z7240 u10 10) u74 74) u104 104),Z3194,Z3194⟩⟩,⟨⟨Z669,Z4432,Z669,Z669⟩,⟨(R u24 (R u16 Z1623 16) 24),(R (R Z5315 u22 22) u86 86),(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨(R u52 Z2552 52),(R Z6582 u99 99),(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3311,(R Z7533 u99 99),Z3311,Z3311⟩⟩,⟨⟨(R Z908 u22 22),Z4684,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u101 Z1897 101),(R (R Z5479 u22 22) u86 86),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6850 u99 99),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3875,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1329,(R Z4858 u8 8),Z1329,Z1329⟩,⟨(R u108 Z2258 108),(R (R Z5963 u10 10) u74 74),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7058,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4188,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1507,(R (R (R Z5098 u22 22) u56 56) u86 86),Z1507,Z1507⟩,⟨Z2382,(R (R Z6210 u10 10) u74 74),Z2382,Z2382⟩,⟨Z3211,(R (R (R Z7262 u10 10) u74 74) u99 99),Z3211,Z3211⟩⟩,⟨⟨Z717,Z4524,Z717,Z717⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5379,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2591 u116 116),Z6656,(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3352,(R Z7736 u99 99),Z3352,Z3352⟩⟩,⟨⟨(R u27 Z938 27),Z4732,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u37 Z1960 37),(R (R (R Z5503 u22 22) u56 56) u86 86),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2827 u56 56),Z6896,(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3635⟩⟩,⟨⟨⟨Z173,(R Z4000 u8 8),Z173,Z173⟩,⟨(R u91 Z1382 91),(R Z4883 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2274 108),Z6058,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z3111 57),(R Z7139 u99 99),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4288,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1545,(R Z5161 u56 56),Z1545,Z1545⟩,⟨Z2427,Z6358,Z2427,Z2427⟩,⟨Z3265,(R Z7312 u104 104),Z3265,Z3265⟩⟩,⟨⟨Z761,Z4572,Z761,Z761⟩,⟨Z1773,(R (R Z5421 u22 22) u86 86),Z1773,Z1773⟩,⟨(R u52 Z2650 52),(R (R Z6750 u10 10) u74 74),(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3432,(R (R Z7775 u99 99) u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u52 (R u24 Z996 24) 52),(R Z4765 u8 8),(R u52 (R u24 Z996 24) 52),(R u52 (R u24 Z996 24) 52)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5734 u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2857,(R Z6923 u99 99),Z2857,Z2857⟩,Z3696⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32752 ok32752)
