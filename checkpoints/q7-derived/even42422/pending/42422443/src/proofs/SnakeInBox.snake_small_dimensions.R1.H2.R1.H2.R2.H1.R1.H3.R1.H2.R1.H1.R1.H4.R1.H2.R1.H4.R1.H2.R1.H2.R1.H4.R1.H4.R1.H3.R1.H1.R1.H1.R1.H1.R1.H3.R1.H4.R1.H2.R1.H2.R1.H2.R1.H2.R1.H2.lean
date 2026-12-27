import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s27597 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3539315) (lf 155655) (lf 155655)) (node (lf 1433647) (lf 8265105201110486532124) (lf 1433647) (lf 1433647)) (node (lf 7852499029) (lf 9445624753240890982408) (lf 7852499029) (lf 7852499029)) (lf 2007219)) (node (node (lf 14295670941) (lf 1116999920441557020) (lf 14295670941) (lf 14295670941)) (node (lf 1368215) (lf 7084387489496965791790) (lf 1368215) (lf 1368215)) (node (lf 8265136760400524181660) (lf 9445777885523826507802) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 68727732019261)) (node (node (lf 1810589) (lf 1116999922857476160) (lf 1810589) (lf 1810589)) (node (lf 139101174472877) (lf 990890334647713818) (lf 139101174472877) (lf 139101174472877)) (node (lf 15772442787) (lf 1062946276331094064) (lf 15772442787) (lf 15772442787)) (lf 141304359002305)) (node (node (lf 3557138473) (lf 810742500590780460) (lf 3557138473) (lf 3557138473)) (node (lf 1630279) (lf 127555362160720) (lf 1630279) (lf 1630279)) (node (lf 1007723) (lf 1071977664975962192) (lf 1007723) (lf 1007723)) (lf 3359031))) (node (node (node (lf 13355901063) (lf 3383707) (lf 13355901063) (lf 13355901063)) (node (lf 35737416622121) (lf 900822190659158046) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120885333) (lf 8781695088973470040072) (lf 8120885333) (lf 8120885333)) (lf 8121131061)) (node (node (lf 7895918115861830975622) (lf 109964250382376) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622745) (lf 9150539925943575281722) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862871) (lf 8560136014899087638560) (lf 140202833862871) (lf 140202833862871)) (lf 141304224719085)) (node (node (lf 105014166282395) (lf 1135023667417153620) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953575611) (lf 1071944679626792992) (lf 12953575611) (lf 12953575611)) (node (lf 134156258181349) (lf 9445795912016963928112) (lf 134156258181349) (lf 134156258181349)) (lf 3318163)) (node (node (lf 11745419399) (lf 123158725263456) (lf 11745419399) (lf 11745419399)) (node (lf 15570903176) (lf 1071978764487606323) (lf 15570903176) (lf 15570903176)) (node (lf 1135037413930598604) (lf 8707908158857985982556) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3260741))) (node (node (node (lf 900803498022609030) (lf 123158389719136) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 106114751766673) (lf 900815594260381736) (lf 106114751766673) (lf 106114751766673)) (node (lf 104576584825608357357961242) (lf 792718202181648410) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 991351)) (node (node (lf 10404368998033204142098) (lf 1116999921515298860) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1126004372998078618) (lf 1035953272043389028) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010329693) (lf 1153009474127659040) (lf 70925010329693) (lf 70925010329693)) (lf 70927023726687)) (node (node (lf 35736342749209) (lf 1117019164512288870) (lf 35736342749209) (lf 35736342749209)) (node (lf 70922862469153) (lf 1062947930162167856) (lf 70922862469153) (lf 70922862469153)) (node (lf 1908841) (lf 8560280145480326545468) (lf 1908841) (lf 1908841)) (lf 3195163)) (node (node (lf 101716705222793) (lf 7084360455804573614104) (lf 101716705222793) (lf 101716705222793)) (node (lf 15906611405) (lf 9445426594857286320136) (lf 15906611405) (lf 15906611405)) (lf 1144045712428351662) (lf 3260753))) (node (node (node (lf 1216014783430770694) (lf 1008913529116033048) (lf 1216014783430770694) (lf 1216014783430770694)) (node (lf 1098981675520925874) (lf 9150611973642008690728) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 68725987057749) (lf 8781541976481743814682) (lf 68725987057749) (lf 68725987057749)) (lf 1153058410315186360)) (node (node (lf 10805813403) (lf 1144021519816441908) (lf 10805813403) (lf 10805813403)) (node (lf 68723839311901) (lf 1044933528968298504) (lf 68723839311901) (lf 68723839311901)) (node (lf 8657838113) (lf 846773492338098224) (lf 8657838113) (lf 8657838113)) (lf 2105473)) (node (node (lf 106113677893785) (lf 810734804009386014) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197695665) (lf 103362079621180) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108608430249) (lf 1071965570347958342) (lf 128108608430249) (lf 128108608430249)) (lf 3326245)) (node (node (lf 163834346553390) (lf 7084333436405832597532) (lf 163834346553390) (lf 163834346553390)) (node (lf 16040845519) (lf 8707655911099364409352) (lf 16040845519) (lf 16040845519)) (lf 7315529777) (lf 3359079)))) (node (node (node (node (lf 1597587) (lf 3424633) (lf 1597587) (lf 1597587)) (node (lf 909359) (lf 9298275991627431346204) (lf 909359) (lf 909359)) (node (lf 1761367) (lf 1062924286098538504) (lf 1761367) (lf 1761367)) (lf 2023603)) (node (node (lf 116560313417874) (lf 878296495940796446) (lf 116560313417874) (lf 116560313417874)) (node (lf 1515577) (lf 8264979113515059462196) (lf 1515577) (lf 1515577)) (node (lf 9298167940976408625308) (lf 7305703374689027883040) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 68726792364093)) (node (node (lf 2214846491) (lf 117661167542358) (lf 2214846491) (lf 2214846491)) (node (lf 139100905906333) (lf 846775146974248992) (lf 139100905906333) (lf 139100905906333)) (node (lf 827491) (lf 8560280138883256778800) (lf 827491) (lf 827491)) (lf 141304224751841)) (node (node (lf 160532187676712) (lf 109962840899630) (lf 160532187676712) (lf 160532187676712)) (node (lf 127007083520135) (lf 130849266335795) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040943843) (lf 1071978764487606352) (lf 16040943843) (lf 16040943843)) (lf 3359035))) (node (node (node (lf 145137145552902) (lf 107212585435160) (lf 145137145552902) (lf 145137145552902)) (node (lf 3288703017) (lf 1008916278297755678) (lf 3288703017) (lf 3288703017)) (node (lf 8120885273) (lf 9445804897225986129928) (lf 8120885273) (lf 8120885273)) (lf 7852564565)) (node (node (lf 10268893321) (lf 1026927928699289640) (lf 10268893321) (lf 10268893321)) (node (lf 16711688377) (lf 1117002671636545600) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862815) (lf 891800692518862880) (lf 140202833862815) (lf 140202833862815)) (lf 141304224653501)) (node (node (lf 122606218076311) (lf 1035945575126450262) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819325103) (lf 1112492473865175088) (lf 12819325103) (lf 12819325103)) (node (lf 108203214782563847118798886) (lf 8191246184813662093372) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211529)) (node (node (lf 2751782921) (lf 1135023663994601556) (lf 2751782921) (lf 2751782921)) (node (lf 181426532859982) (lf 1153051258992459884) (lf 181426532859982) (lf 181426532859982)) (node (lf 1135037413527748780) (lf 9445804943405474496604) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3211591))) (node (node (node (lf 11611119761) (lf 138551552508028) (lf 11611119761) (lf 11611119761)) (node (lf 864788446912512144) (lf 7084387486198430908456) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14832853147) (lf 8781442897289941483546) (lf 14832853147) (lf 14832853147)) (lf 2040055)) (node (node (lf 837756402579759250) (lf 109964250431534) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35738222026781) (lf 9150621013826612281444) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510338081) (lf 8781641058972081029152) (lf 6510338081) (lf 6510338081)) (lf 141304358985967)) (node (node (lf 53330676293661) (lf 1144050657881211000) (lf 53330676293661) (lf 53330676293661)) (node (lf 96718788228421268019740704) (lf 1071955129416925232) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8121032807) (lf 8560289152679581302844) (lf 8121032807) (lf 8121032807)) (lf 3326235)) (node (node (lf 828759099802173576) (lf 7084387477402337886232) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5436465223) (lf 8117288043145546956808) (lf 5436465223) (lf 5436465223)) (lf 7449976913) (lf 3178845))) (node (node (node (lf 97317584773257) (lf 1135014318682636312) (lf 97317584773257) (lf 97317584773257)) (node (lf 93696104730989123072213014) (lf 8264925065921484406828) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839492374438441861204) (lf 1044919782925271066) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 8523833403)) (node (node (lf 12684861595) (lf 963877535123947578) (lf 12684861595) (lf 12684861595)) (node (lf 95507501207548606221221916) (lf 1071955126732570632) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 141302345490593) (lf 8781496952580097933360) (lf 141302345490593) (lf 141302345490593)) (lf 8658083961)) (node (node (lf 106113677861009) (lf 1008893187614048286) (lf 106113677861009) (lf 106113677861009)) (node (lf 9445602264933595545776) (lf 1062952878165819452) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 136904835670185) (lf 8707854103567829532742) (lf 136904835670185) (lf 136904835670185)) (lf 3162411)) (node (node (lf 7315267629) (lf 7084387479601361141788) (lf 7315267629) (lf 7315267629)) (node (lf 5704933395) (lf 846751502105542664) (lf 5704933395) (lf 5704933395)) (lf 8657707057) (lf 3178861)))) (node (node (node (node (lf 73735) (lf 3187075) (lf 73735) (lf 73735)) (node (lf 1071961176731410598) (lf 6862963501421172195358) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 118211661586583) (lf 8560280116893024223240) (lf 118211661586583) (lf 118211661586583)) (lf 1859795)) (node (node (lf 5838659603) (lf 963877533244899358) (lf 5838659603) (lf 5838659603)) (node (lf 4362543145) (lf 9150449850652492824628) (lf 4362543145) (lf 4362543145)) (node (lf 53332690001951) (lf 8560081971703559094304) (lf 53332690001951) (lf 53332690001951)) (lf 114852675792889672121417788)) (node (node (lf 6375612447) (lf 136352865214584) (lf 6375612447) (lf 6375612447)) (node (lf 4362592315) (lf 87966299349024) (lf 4362592315) (lf 4362592315)) (node (lf 893029) (lf 8560289146082511536176) (lf 893029) (lf 893029)) (lf 1157564759124410592)) (node (node (lf 6912548903) (lf 1116991673299042356) (lf 6912548903) (lf 6912548903)) (node (lf 8486430125394151096454) (lf 1062970465587003443) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742821) (lf 1153049056546455632) (lf 7315742821) (lf 7315742821)) (lf 3375425))) (node (node (node (lf 110510650499207) (lf 107213927612460) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318524526761) (lf 8265105202209998159902) (lf 97318524526761) (lf 97318524526761)) (node (lf 8120967193) (lf 720660608143589402) (lf 8120967193) (lf 8120967193)) (lf 16712114389)) (node (node (lf 12416393353) (lf 1144021519011135528) (lf 12416393353) (lf 12416393353)) (node (lf 1531963) (lf 9371954901322555981888) (lf 1531963) (lf 1531963)) (node (lf 8265145767599913156766) (lf 8707755003485306273824) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 139104664395965)) (node (node (lf 8191210140627843104918) (lf 1026943873429831776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325167) (lf 1112497971423395888) (lf 17114325167) (lf 17114325167)) (node (lf 131407277777063) (lf 9445624781828193304636) (lf 131407277777063) (lf 131407277777063)) (lf 3211535)) (node (node (lf 7046832169) (lf 1026943870007279712) (lf 7046832169) (lf 7046832169)) (node (lf 1925325) (lf 6936669400828223897608) (lf 1925325) (lf 1925325)) (node (lf 7449927727) (lf 9445795937305731367006) (lf 7449927727) (lf 7449927727)) (lf 3162443))) (node (node (node (lf 13691617424) (lf 878294296514854936) (lf 13691617424) (lf 13691617424)) (node (lf 1482931) (lf 8265006128515753967656) (lf 1482931) (lf 1482931)) (node (lf 14698569883) (lf 8191201130125690634266) (lf 14698569883) (lf 14698569883)) (lf 2039929)) (node (node (lf 981886983952621714) (lf 878307492533633076) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 68723570860085) (lf 1112485874110955528) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510321745) (lf 8781650066171335786528) (lf 6510321745) (lf 6510321745)) (lf 141304358887615)) (node (node (lf 10625756967207516225560) (lf 810733704497758236) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 141300197744829) (lf 1153019922709741616) (lf 141300197744829) (lf 141300197744829)) (node (lf 7047258153) (lf 8707908141265799938108) (lf 7047258153) (lf 7047258153)) (lf 3211553)) (node (node (lf 8560118009301034123400) (lf 6862900449926877265948) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 6375989319) (lf 8781370829800298774536) (lf 6375989319) (lf 6375989319)) (lf 8657952849) (lf 3293533))) (node (node (node (lf 1237139) (lf 878297595318222876) (lf 1237139) (lf 1237139)) (node (lf 1515671) (lf 8264979109117012951084) (lf 1515671) (lf 1515671)) (node (lf 12839492374438441811996) (lf 8191345245313766752282) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 16980598971)) (node (node (lf 121508719730843) (lf 1116999922454822970) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472891) (lf 806232304564568090) (lf 139101174472891) (lf 139101174472891)) (node (lf 1153045214564941984) (lf 8191246178216592326704) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 70926889590881)) (node (node (lf 7084274890716363292816) (lf 1144001176435408926) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 9445602263833815416992) (lf 108863664291910) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9150634525732254580904) (lf 8781650087062056714310) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3309867)) (node (node (lf 4094042157) (lf 8265006121918684200988) (lf 4094042157) (lf 4094042157)) (node (lf 14430134419) (lf 8707709954294892953608) (lf 14430134419) (lf 14430134419)) (lf 1007733) (lf 3285391)))) (node (node (node (node (lf 581639) (lf 3416479) (lf 581639) (lf 581639)) (node (lf 1450033) (lf 6862972508620426952734) (lf 1450033) (lf 1450033)) (node (lf 1108003719927611542) (lf 8707863076682223829000) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2007157)) (node (node (lf 14429659287) (lf 878296496611885096) (lf 14429659287) (lf 14429659287)) (node (lf 8120639529) (lf 8265006138411358617658) (lf 8120639529) (lf 8120639529)) (node (lf 105785658228184424664186958) (lf 7305757417884556427296) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304224768189)) (node (node (lf 6375596055) (lf 1008922877850550356) (lf 6375596055) (lf 6375596055)) (node (lf 4228341791) (lf 990890335050367008) (lf 4228341791) (lf 4228341791)) (node (lf 1099008067021611234) (lf 8707908134668730171440) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 1157563659344150720)) (node (node (lf 11342766215) (lf 1116994971833925690) (lf 11342766215) (lf 11342766215)) (node (lf 15570903238) (lf 1071977664975962163) (lf 15570903238) (lf 15570903238)) (node (lf 8389500973) (lf 8560289170271767347292) (lf 8389500973) (lf 8389500973)) (lf 3547567))) (node (node (node (lf 110511187435657) (lf 107215269789760) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318524493969) (lf 6862963506918730334248) (lf 97318524493969) (lf 97318524493969)) (node (lf 8255152219) (lf 8781370839695903424538) (lf 8255152219) (lf 8255152219)) (lf 16980549813)) (node (node (lf 32437673631771) (lf 878307491996762156) (lf 32437673631771) (lf 32437673631771)) (node (lf 855787295844221082) (lf 1135023667752697940) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9371950412022486253726) (lf 999887084515360800) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9445872513899808129212)) (node (node (lf 1318945) (lf 1035953271707844708) (lf 1318945) (lf 1318945)) (node (lf 35738222010417) (lf 999897535378866224) (lf 35738222010417) (lf 35738222010417)) (node (lf 9076870068535266394310) (lf 1062952873400860732) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3326223)) (node (node (lf 89464347826477860678582280) (lf 1135043455203901560) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1794243) (lf 8191047997842755108872) (lf 1794243) (lf 1794243)) (lf 1144045712696983758) (lf 3342667))) (node (node (node (lf 148437157003270) (lf 878307490654584856) (lf 148437157003270) (lf 148437157003270)) (node (lf 1482805) (lf 1035937876733116456) (lf 1482805) (lf 1482805)) (node (lf 68725987057755) (lf 9445579727140221845530) (lf 68725987057755) (lf 68725987057755)) (lf 1153058410315284712)) (node (node (lf 51131384569883) (lf 1026927929504596020) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738221977645) (lf 135798813491208) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332555735073) (lf 8781713116566119088160) (lf 53332555735073) (lf 53332555735073)) (lf 9445881521099734106334)) (node (node (lf 106113677910169) (lf 1026906486611935260) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557105825) (lf 891816092325429308) (lf 106115557105825) (lf 106115557105825)) (node (lf 128108608659657) (lf 990900775847329862) (lf 128108608659657) (lf 128108608659657)) (lf 3178789)) (node (node (lf 163831125229612) (lf 7084306414808068325404) (lf 163831125229612) (lf 163831125229612)) (node (lf 778319) (lf 792708306576998408) (lf 778319) (lf 778319)) (lf 7315726417) (lf 3277151))) (node (node (node (lf 12147957907) (lf 109964250284060) (lf 12147957907) (lf 12147957907)) (node (lf 1466519) (lf 9298023798844391161900) (lf 1466519) (lf 1466519)) (node (lf 139103322218701) (lf 9445723842328297963546) (lf 139103322218701) (lf 139103322218701)) (lf 16846250171)) (node (node (lf 12684894365) (lf 954870336271843392) (lf 12684894365) (lf 12684894365)) (node (lf 106115557138605) (lf 84667764465690) (lf 106115557138605) (lf 106115557138605)) (node (lf 7181492323) (lf 9445624775231123537968) (lf 7181492323) (lf 7181492323)) (lf 8658034753)) (node (node (lf 8265006124671624741008) (lf 837761899331797032) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 21744091220) (lf 1071965570347876403) (lf 21744091220) (lf 21744091220)) (node (lf 7449976939) (lf 9445804931310846591046) (lf 7449976939) (lf 7449976939)) (lf 3244337)) (node (node (lf 12685025453) (lf 1026930676673052700) (lf 12685025453) (lf 12685025453)) (node (lf 696403) (lf 8117459179931387346952) (lf 696403) (lf 696403)) (lf 2023669) (lf 3482023))))) (node (node (node (node (node (lf 17314234374) (lf 3252619) (lf 17314234374) (lf 17314234374)) (node (lf 401455) (lf 9150593952646429409308) (lf 401455) (lf 401455)) (node (lf 14832804051) (lf 990866690986868744) (lf 14832804051) (lf 14832804051)) (lf 2056439)) (node (node (lf 98966516727954) (lf 1135014318951071772) (lf 98966516727954) (lf 98966516727954)) (node (lf 2023591) (lf 8265006131814288850990) (lf 2023591) (lf 2023591)) (node (lf 9298167940976811344028) (lf 8781713113267584204826) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 70926889492573)) (node (node (lf 14832607389) (lf 1135014321366990912) (lf 14832607389) (lf 14832607389)) (node (lf 139101174472861) (lf 1062947928685772826) (lf 139101174472861) (lf 139101174472861)) (node (lf 8634112179769926238370) (lf 1071953475720052784) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304358969569)) (node (node (lf 6778363945) (lf 864785696119324716) (lf 6778363945) (lf 6778363945)) (node (lf 1468220762757849094) (lf 135805256138832) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16040960235) (lf 1153042459476590672) (lf 16040960235) (lf 16040960235)) (lf 3408183))) (node (node (node (lf 13356032135) (lf 3408255) (lf 13356032135) (lf 13356032135)) (node (lf 3288719401) (lf 8265006123018195828766) (lf 3288719401) (lf 3288719401)) (node (lf 5839167513) (lf 9445777875628221857800) (lf 5839167513) (lf 5839167513)) (lf 8389566565)) (node (node (lf 1253401) (lf 954870334661230632) (lf 1253401) (lf 1253401)) (node (lf 16711622837) (lf 9298167921729048674362) (lf 16711622837) (lf 16711622837)) (node (lf 123710025162911) (lf 8707709967489032486944) (lf 123710025162911) (lf 123710025162911)) (lf 141304224719069)) (node (node (lf 122606352326811) (lf 1144030866671910996) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953575599) (lf 1071955128343183392) (lf 12953575599) (lf 12953575599)) (node (lf 1892455) (lf 9445804919216218685488) (lf 1892455) (lf 1892455)) (lf 3547567)) (node (node (lf 15503581351) (lf 125357748519012) (lf 15503581351) (lf 15503581351)) (node (lf 745551) (lf 1071984262045827123) (lf 745551) (lf 745551)) (node (lf 1135037413930598572) (lf 9445777921807710224476) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3293509))) (node (node (node (lf 900812294115631238) (lf 125357412974692) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 106114751733905) (lf 8264925063722461151272) (lf 106114751733905) (lf 106114751733905)) (node (lf 14967087323) (lf 8117360110635189665818) (lf 14967087323) (lf 14967087323)) (lf 1040503)) (node (node (lf 10404369013426501156891) (lf 1135014320024813612) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1548349) (lf 1117018065336205412) (lf 1548349) (lf 1548349)) (node (lf 53332690051105) (lf 8191345248612301635616) (lf 53332690051105) (lf 53332690051105)) (lf 115457138711704186634747966)) (node (node (lf 53328528793625) (lf 1135033563021803622) (lf 53328528793625) (lf 53328528793625)) (node (lf 96718788228421268288241712) (lf 1062946277069520944) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7047274597) (lf 8707854098070271393852) (lf 7047274597) (lf 7047274597)) (lf 3244315)) (node (node (lf 128105521225897) (lf 900818891721572376) (lf 128105521225897) (lf 128105521225897)) (node (lf 1810637) (lf 6936696422425988169736) (lf 1810637) (lf 1810637)) (lf 9372022478413690945710) (lf 3293521))) (node (node (node (lf 10805715081) (lf 1026927927625547800) (lf 10805715081) (lf 10805715081)) (node (lf 516153) (lf 9150620980841263448104) (lf 516153) (lf 516153)) (node (lf 53332555767837) (lf 9445624763136495632410) (lf 53332555767837) (lf 53332555767837)) (lf 2056315)) (node (node (lf 103914654638235) (lf 878307492936286266) (lf 103914654638235) (lf 103914654638235)) (node (lf 33538661785629) (lf 1112516660436992008) (lf 33538661785629) (lf 33538661785629)) (node (lf 70925010214945) (lf 8117414165925346115632) (lf 70925010214945) (lf 70925010214945)) (lf 70927023841401)) (node (node (lf 106113677893777) (lf 837756401773658142) (lf 106113677893777) (lf 106113677893777)) (node (lf 141300197695649) (lf 135802303152188) (lf 141300197695649) (lf 141300197695649)) (node (lf 136904835899593) (lf 1153030364848586822) (lf 136904835899593) (lf 136904835899593)) (lf 3408169)) (node (node (lf 1417261) (lf 8264925057125391384604) (lf 1417261) (lf 1417261)) (node (lf 130856783569094) (lf 8781442887394336833544) (lf 130856783569094) (lf 130856783569094)) (lf 8657903697) (lf 3408231)))) (node (node (node (node (lf 1597603) (lf 3449251) (lf 1597603) (lf 1597603)) (node (lf 131403519221927) (lf 6862945487022662680606) (lf 131403519221927) (lf 131403519221927)) (node (lf 5839151175) (lf 1071931485487497224) (lf 5839151175) (lf 5839151175)) (lf 2056419)) (node (node (lf 116560313417880) (lf 878300893987373086) (lf 116560313417880) (lf 116560313417880)) (node (lf 4362543157) (lf 9150422829054728552500) (lf 4362543157) (lf 4362543157)) (node (lf 1826911) (lf 792721500716531744) (lf 1826911) (lf 1826911)) (lf 114852675792889672658419804)) (node (node (lf 52229017165851) (lf 123158725681248) (lf 52229017165851) (lf 52229017165851)) (node (lf 7084401006900703232156) (lf 891800691847618592) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 7315726437) (lf 8707854091473201627184) (lf 7315726437) (lf 7315726437)) (lf 141304224751809)) (node (node (lf 160535408902184) (lf 1008901983707070510) (lf 160535408902184) (lf 160535408902184)) (node (lf 127008023044231) (lf 140749501890640) (lf 127008023044231) (lf 127008023044231)) (node (lf 16846282987) (lf 1153043558988234832) (lf 16846282987) (lf 16846282987)) (lf 3391803))) (node (node (node (lf 145138219294726) (lf 107212853870620) (lf 145138219294726) (lf 145138219294726)) (node (lf 4362477613) (lf 1026930676807270430) (lf 4362477613) (lf 4362477613)) (node (lf 8120967253) (lf 6493974574551758274586) (lf 8120967253) (lf 8120967253)) (lf 7852433461)) (node (node (lf 88520954929289) (lf 1035935127954047016) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416524441) (lf 8265105220901695832128) (lf 12416524441) (lf 12416524441)) (node (lf 140202699612375) (lf 8117459193125526880288) (lf 140202699612375) (lf 140202699612375)) (lf 141304224522429)) (node (node (lf 122608365592731) (lf 1117010368419266646) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819325087) (lf 891809487940640816) (lf 12819325087) (lf 12819325087)) (node (lf 131407277777123) (lf 8560181066288524214332) (lf 131407277777123) (lf 131407277777123)) (lf 3227913)) (node (node (lf 26940786663433) (lf 1144030863249358932) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695949) (lf 1153057310265835630) (lf 1695949) (lf 1695949)) (node (lf 1957999) (lf 8707908159957497610334) (lf 1957999) (lf 1957999)) (lf 3227975))) (node (node (node (lf 13758734481) (lf 139651064135806) (lf 13758734481) (lf 13758734481)) (node (lf 434227) (lf 900822191330246696) (lf 434227) (lf 434227)) (node (lf 14967070931) (lf 9445525683944693301274) (lf 14967070931) (lf 14967070931)) (lf 2089207)) (node (node (lf 981871590655615122) (lf 1116999921649516590) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 68723839311931) (lf 806229004821676040) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010329681) (lf 9445723845626832846880) (lf 70925010329681) (lf 70925010329681)) (lf 141304358985951)) (node (node (lf 53330676293657) (lf 1144052856904466556) (lf 53330676293657) (lf 53330676293657)) (node (lf 96718788228420168508112928) (lf 1071953476324278320) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 7047274537) (lf 8707863105269526151228) (lf 7047274537) (lf 7047274537)) (lf 3522845)) (node (node (lf 1044936280432255142) (lf 8265006119719660945432) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 6376005711) (lf 8191075019440519381000) (lf 6376005711) (lf 6376005711)) (lf 7449976881) (lf 3195229))) (node (node (node (lf 96767761850504) (lf 1144021517937393688) (lf 96767761850504) (lf 96767761850504)) (node (lf 1515699) (lf 8264952087519248678956) (lf 1515699) (lf 1515699)) (node (lf 12839366271999406669852) (lf 1062934181703188506) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 17114833147)) (node (node (lf 14832345243) (lf 1008913531397734458) (lf 14832345243) (lf 14832345243)) (node (lf 106115557187765) (lf 1112519958971924488) (lf 106115557187765) (lf 106115557187765)) (node (lf 141302345474209) (lf 9445579739234849751088) (lf 141302345474209) (lf 141302345474209)) (lf 8658083937)) (node (node (lf 123705863905425) (lf 1026907586123563038) (lf 123705863905425) (lf 123705863905425)) (node (lf 9445602264933595545760) (lf 1062952874139287612) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1117020816129425608) (lf 8781641079862801956934) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3195179)) (node (node (lf 499757) (lf 8264979100320919928860) (lf 499757) (lf 499757)) (node (lf 14430150867) (lf 8117414143935113560072) (lf 14430150867) (lf 14430150867)) (lf 13577380159482921549904) (lf 3195245)))) (node (node (node (node (lf 4764803079) (lf 3219847) (lf 4764803079) (lf 4764803079)) (node (lf 130853696299174) (lf 900814494077648926) (lf 130853696299174) (lf 130853696299174)) (node (lf 122609976533143) (lf 8707854069482969071624) (lf 122609976533143) (lf 122609976533143)) (lf 1859763)) (node (node (lf 5838725143) (lf 1008913529518686238) (lf 5838725143) (lf 5838725143)) (node (lf 4362543129) (lf 954873084245606452) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701855) (lf 8707655924293503942688) (lf 69825498701855) (lf 69825498701855)) (lf 114852675792886373586534460)) (node (node (lf 52228882915351) (lf 138551888470140) (lf 52228882915351) (lf 52228882915351)) (node (lf 4362592303) (lf 98417028759584) (lf 4362592303) (lf 4362592303)) (node (lf 958565) (lf 8707863098672456384560) (lf 958565) (lf 958565)) (lf 1157564759124410560)) (node (node (lf 6912598055) (lf 864793392700719162) (lf 6912598055) (lf 6912598055)) (node (lf 8486466154191170060422) (lf 1062970470351863900) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389501035) (lf 1071986461069115472) (lf 8389501035) (lf 8389501035)) (lf 3408193))) (node (node (node (lf 92919001325703) (lf 107214061830190) (lf 92919001325703) (lf 92919001325703)) (node (lf 106114751783085) (lf 9150593953745941037086) (lf 106114751783085) (lf 106114751783085)) (node (lf 1794139) (lf 8191075029336124031002) (lf 1794139) (lf 1794139)) (lf 16712114357)) (node (node (lf 101715631349897) (lf 878297596391964716) (lf 101715631349897) (lf 101715631349897)) (node (lf 4094124059) (lf 9372062987713613070400) (lf 4094124059) (lf 4094124059)) (node (lf 9371954918371161194654) (lf 8781541979780278698016) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 139104127525053)) (node (node (lf 999903581619609754) (lf 1117015865977405536) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 17114325151) (lf 98418102501424) (lf 17114325151) (lf 17114325151)) (node (lf 128108608413863) (lf 990895278289190972) (lf 128108608413863) (lf 128108608413863)) (lf 3244303)) (node (node (lf 3825541129) (lf 1117015862554853472) (lf 3825541129) (lf 3825541129)) (node (lf 1695939) (lf 7305604282303086018568) (lf 1695939) (lf 1695939)) (node (lf 8523735087) (lf 8781713156148537688168) (lf 8523735087) (lf 8523735087)) (lf 3195211))) (node (node (node (lf 112161730035856) (lf 878296495538143256) (lf 112161730035856) (lf 112161730035856)) (node (lf 1532083) (lf 963880282695057448) (lf 1532083) (lf 1532083)) (node (lf 16846119067) (lf 8560136011600552755226) (lf 16846119067) (lf 16846119067)) (lf 8658034793)) (node (node (lf 1286173) (lf 109964250480692) (lf 1286173) (lf 1286173)) (node (lf 33539064438813) (lf 846775145363636232) (lf 33539064438813) (lf 33539064438813)) (node (lf 8657838173) (lf 9445732852826087604256) (lf 8657838173) (lf 8657838173)) (lf 141304358756543)) (node (node (lf 10625756967207516209176) (lf 109961632940060) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115691323553) (lf 1153018270221000752) (lf 106115691323553) (lf 106115691323553)) (node (lf 66527500738601) (lf 8781713131959281877052) (lf 66527500738601) (lf 66527500738601)) (lf 3244321)) (node (node (lf 1044936280432255112) (lf 7084261378811794538524) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 7449731143) (lf 9445453616455050592264) (lf 7449731143) (lf 7449731143)) (lf 8657952817) (lf 3342685))) (node (node (node (lf 1269907) (lf 878300893853155356) (lf 1269907) (lf 1269907)) (node (lf 2023609) (lf 8412553061706957799468) (lf 2023609) (lf 2023609)) (node (lf 139103322218715) (lf 8560280126788628873242) (lf 139103322218715) (lf 139103322218715)) (lf 17114816747)) (node (node (lf 1319069) (lf 1135014320964337722) (lf 1319069) (lf 1319069)) (node (lf 103916399665325) (lf 720660610760835098) (lf 103916399665325) (lf 103916399665325)) (node (lf 140752589668512) (lf 8560181059691454447664) (lf 140752589668512) (lf 140752589668512)) (lf 8658067553)) (node (node (lf 8264866511433774596240) (lf 774711504548495400) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1630403) (lf 135802974240838) (lf 1630403) (lf 1630403)) (node (lf 1117020816129196200) (lf 8781695123058330501190) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3326251)) (node (node (lf 7315267629) (lf 9298023790048298139676) (lf 7315267629) (lf 7315267629)) (node (lf 14698569875) (lf 8781496930589865377800) (lf 14698569875) (lf 14698569875)) (lf 958563) (lf 3375473)))) (node (node (node (node (lf 10134560903) (lf 3441021) (lf 10134560903) (lf 10134560903)) (node (lf 26941189365801) (lf 900815593589293086) (lf 26941189365801) (lf 26941189365801)) (node (lf 1108007568553853078) (lf 8781650052977196253192) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8389599349)) (node (node (lf 14429642899) (lf 878300894658461736) (lf 14429642899) (lf 14429642899)) (node (lf 8120639513) (lf 9150449853951027707962) (lf 8120639513) (lf 8120639513)) (node (lf 105784551419033653416149022) (lf 846764696245076000) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 139105067180253)) (node (node (lf 6375858207) (lf 1026937276360065108) (lf 6375858207) (lf 6375858207)) (node (lf 4228243487) (lf 999897534305124384) (lf 4228243487) (lf 4228243487)) (node (lf 129757943210210) (lf 8781695110963702595632) (lf 129757943210210) (lf 129757943210210)) (lf 3162371)) (node (node (lf 15503532199) (lf 1008911879311720512) (lf 15503532199) (lf 15503532199)) (node (lf 13490503816) (lf 1062971565098647603) (lf 13490503816) (lf 13490503816)) (node (lf 13429788191944845590572) (lf 8707863122861712195676) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3178821))) (node (node (node (lf 110512261177481) (lf 13423370384) (lf 110512261177481) (lf 110512261177481)) (node (lf 106114751783057) (lf 7084324435803647606824) (lf 106114751783057) (lf 106114751783057)) (node (lf 6241869851) (lf 9445453626350655242266) (lf 6241869851) (lf 6241869851)) (lf 16443547861)) (node (node (lf 32437539397651) (lf 109964250415148) (lf 32437539397651) (lf 32437539397651)) (node (lf 1126004373065261234) (lf 1008923977697722454) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1843297) (lf 1044923081460154400) (lf 1843297) (lf 1843297)) (lf 9335178535360133824700)) (node (node (lf 18144022470681) (lf 1117018065000661092) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738221944865) (lf 1112511165563125808) (lf 35738221944865) (lf 35738221944865)) (node (lf 9076870068535266394278) (lf 1071960072789819452) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391763)) (node (node (lf 97318121824393) (lf 1144050654458658936) (lf 97318121824393) (lf 97318121824393)) (node (lf 1925315) (lf 8559982879317617229832) (lf 1925315) (lf 1925315)) (lf 1144045712696983726) (lf 3178833))) (node (node (node (lf 148439304486918) (lf 109964250251288) (lf 148439304486918) (lf 148439304486918)) (node (lf 11363716799950966136882) (lf 1117002670025932840) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 53332555816989) (lf 891797393983979546) (lf 53332555816989) (lf 53332555816989)) (lf 9445854497302812360888)) (node (node (lf 51131384602653) (lf 1035935128759353396) (lf 51131384602653) (lf 51131384602653)) (node (lf 35738221977629) (lf 990890333439754248) (lf 35738221977629) (lf 35738221977629)) (node (lf 70925010313249) (lf 9445795903220870905888) (lf 70925010313249) (lf 70925010313249)) (lf 9445881521099734106302)) (node (node (lf 123705863954585) (lf 1116978479159509020) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197728433) (lf 891816088298897468) (lf 141300197728433) (lf 141300197728433)) (node (lf 128108608659625) (lf 999907975236288582) (lf 128108608659625) (lf 128108608659625)) (lf 3195173)) (node (node (lf 163834346455084) (lf 900812294920142876) (lf 163834346455084) (lf 163834346455084)) (node (lf 909391) (lf 8117360100739585015816) (lf 909391) (lf 909391)) (lf 7315726385) (lf 3318163))) (node (node (node (lf 12147990681) (lf 954870333855924252) (lf 12147990681) (lf 12147990681)) (node (lf 1564839) (lf 1026930677746794540) (lf 1564839) (lf 1564839)) (node (lf 139103322218653) (lf 8560289133987883630618) (lf 139103322218653) (lf 139103322218653)) (lf 16846119099)) (node (node (lf 14832378013) (lf 963877535526600768) (lf 14832378013) (lf 14832378013)) (node (lf 106115557138589) (lf 98416626106394) (lf 106115557138589) (lf 106115557138589)) (node (lf 15504023779) (lf 990888681219424304) (lf 15504023779) (lf 15504023779)) (lf 8657838145)) (node (node (lf 8265006124671490523280) (lf 864783497096069160) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 2654292) (lf 120952453726259) (lf 2654292) (lf 2654292)) (node (lf 893035) (lf 999920069864292432) (lf 893035) (lf 893035)) (lf 3375413)) (node (node (lf 15906250925) (lf 1117002669220626460) (lf 15906250925) (lf 15906250925)) (node (lf 6241820755) (lf 8191246156226359771144) (lf 6241820755) (lf 6241820755)) (lf 2056437) (lf 3391859))))) (node (node (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (node (lf 7449485359) (lf 9298167905236374257692) (lf 7449485359) (lf 7449485359)) (node (lf 16443482325) (lf 999873890375827464) (lf 16443482325) (lf 16443482325)) (lf 2023651)) (node (node (lf 116558702772370) (lf 1144021518205829148) (lf 116558702772370) (lf 116558702772370)) (node (lf 2023575) (lf 1008916279371497518) (lf 2023575) (lf 2023575)) (node (lf 9298167940976811278492) (lf 9445795899922336022554) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70926889361469)) (node (node (lf 14832607389) (lf 1144021520621748288) (lf 14832607389) (lf 14832607389)) (node (lf 139100905971885) (lf 1071941381091909658) (lf 139100905971885) (lf 139100905971885)) (node (lf 1876069) (lf 1153018270220681264) (lf 1876069) (lf 1876069)) (lf 141304358969537)) (node (node (lf 6778429481) (lf 1026915282704957484) (lf 6778429481) (lf 6778429481)) (node (lf 1468229558850871302) (lf 129754385449040) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 15906726115) (lf 1044957166320730192) (lf 15906726115) (lf 15906726115)) (lf 3424567))) (node (node (node (lf 891803995751907463) (lf 3441023) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 4362477615) (lf 9150449838557864919070) (lf 4362477615) (lf 4362477615)) (node (lf 8120967255) (lf 8781713103371979554824) (lf 8120967255) (lf 8120967255)) (lf 8389566549)) (node (node (lf 2214797321) (lf 963877533915988008) (lf 2214797321) (lf 2214797321)) (node (lf 12953526441) (lf 1008916280579457088) (lf 12953526441) (lf 12953526441)) (node (lf 140202833862863) (lf 8781496943784004911136) (lf 140202833862863) (lf 140202833862863)) (lf 141304224719037)) (node (node (lf 122606352326807) (lf 1008923977362178134) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953575583) (lf 1071944680231256096) (lf 12953575583) (lf 12953575583)) (node (lf 61029942616135) (lf 891816085681651772) (lf 61029942616135) (lf 61029942616135)) (lf 3383707)) (node (node (lf 15503515783) (lf 126457260146790) (lf 15503515783) (lf 15503515783)) (node (lf 876623) (lf 1112519965414375528) (lf 876623) (lf 876623)) (node (lf 1067481769849749676) (lf 8781713149551467921500) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3342661))) (node (node (node (lf 900812294652502150) (lf 126456924602470) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 864788446912544936) (lf 7084360464600666636328) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14832853203) (lf 8560081968405024210970) (lf 14832853203) (lf 14832853203)) (lf 974951)) (node (node (lf 10404369013426501148690) (lf 878300895061114926) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 35738222026805) (lf 1135032463845720164) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510338129) (lf 8560280130087163756576) (lf 6510338129) (lf 6510338129)) (lf 115457138711704186634616894)) (node (node (lf 53330676293663) (lf 1144040762276560998) (lf 53330676293663) (lf 53330676293663)) (node (lf 96718788228421268288241696) (lf 1112518862144634928) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66527500755045) (lf 8781641074365243818044) (lf 66527500755045) (lf 66527500755045)) (lf 3277083)) (node (node (lf 128104984289417) (lf 7822230218754297856024) (lf 128104984289417) (lf 128104984289417)) (node (lf 1941709) (lf 7305631303900850290696) (lf 1941709) (lf 1941709)) (lf 7449976937) (lf 3342673))) (node (node (node (lf 11879456905) (lf 1035935126880305176) (lf 11879456905) (lf 11879456905)) (node (lf 417831) (lf 7084333445201925619756) (lf 417831) (lf 417831)) (node (lf 68725987057693) (lf 990876586591518746) (lf 68725987057693) (lf 68725987057693)) (lf 8523849851)) (node (node (lf 121506840682651) (lf 109964250529850) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723570810925) (lf 1062947927477813256) (lf 68723570810925) (lf 68723570810925)) (node (lf 141302345490653) (lf 8191201142220318539824) (lf 141302345490653) (lf 141302345490653)) (lf 8658083965)) (node (node (lf 123705863938193) (lf 954849992085504030) (lf 123705863938193) (lf 123705863938193)) (node (lf 141300197630113) (lf 990895284127760444) (lf 141300197630113) (lf 141300197630113)) (node (lf 136904835899561) (lf 8191345269503022563398) (lf 136904835899561) (lf 136904835899561)) (lf 3424553)) (node (node (lf 401453) (lf 900818891990007836) (lf 401453) (lf 401453)) (node (lf 184724396580942) (lf 9445525674049088651272) (lf 184724396580942) (lf 184724396580942)) (lf 8657903665) (lf 3424615)))) (node (node (node (node (lf 106663500726406) (lf 3473785) (lf 106663500726406) (lf 106663500726406)) (node (lf 131404458762415) (lf 7822176178857304195102) (lf 131404458762415) (lf 131404458762415)) (node (lf 6376054855) (lf 1152996279988125704) (lf 6376054855) (lf 6376054855)) (lf 2056403)) (node (node (lf 2080579607) (lf 878307491057238046) (lf 2080579607) (lf 2080579607)) (node (lf 3825639449) (lf 900825490670485556) (lf 3825639449) (lf 3825639449)) (node (lf 53332690034719) (lf 8117360113933724549152) (lf 53332690034719) (lf 53332690034719)) (lf 114852675792889672658419772)) (node (node (lf 2214846487) (lf 125357748936804) (lf 2214846487) (lf 2214846487)) (node (lf 9298023808194401697948) (lf 891811143248035872) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7315726437) (lf 8781641067768174051376) (lf 7315726437) (lf 7315726437)) (lf 141304224555201)) (node (node (lf 160535408967724) (lf 864790094165835828) (lf 160535408967724) (lf 160535408967724)) (node (lf 8486466157489772093634) (lf 140754065293392) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1126030764565946594) (lf 1062977062656868432) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3309885))) (node (node (node (lf 145138219417609) (lf 107212988088350) (lf 145138219417609) (lf 145138219417609)) (node (lf 4362477609) (lf 8265096195010743402526) (lf 4362477609) (lf 4362477609)) (node (lf 6510256153) (lf 6936696432321592819738) (lf 6510256153) (lf 6510256153)) (lf 16980582645)) (node (node (lf 10805780617) (lf 1116999921246863400) (lf 10805780617) (lf 10805780617)) (node (lf 16711622825) (lf 9150593972437638709312) (lf 16711622825) (lf 16711622825)) (node (lf 140202699579551) (lf 8191246169420499304480) (lf 140202699579551) (lf 140202699579551)) (lf 139104664527069)) (node (node (lf 855771900802187414) (lf 1135024766928781398) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 17114325179) (lf 891811144321777712) (lf 17114325179) (lf 17114325179)) (node (lf 128108608643271) (lf 8707755018878469062716) (lf 128108608643271) (lf 128108608643271)) (lf 3326217)) (node (node (lf 3825606697) (lf 1008923973939626070) (lf 3825606697) (lf 3825606697)) (node (lf 1679555) (lf 5903651732698609958920) (lf 1679555) (lf 1679555)) (node (lf 7449960495) (lf 8781695136252470034526) (lf 7449960495) (lf 7449960495)) (lf 3260743))) (node (node (node (lf 11544002704) (lf 878287699444989976) (lf 11544002704) (lf 11544002704)) (node (lf 483379) (lf 7822257249148155150376) (lf 483379) (lf 483379)) (node (lf 16846151899) (lf 846761397710192666) (lf 16846151899) (lf 16846151899)) (lf 2023655)) (node (node (lf 981886983952629915) (lf 1135014320159031342) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 33539064504365) (lf 806232303356608520) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332689952801) (lf 8560289137286418513952) (lf 53332689952801) (lf 53332689952801)) (lf 141304358985919)) (node (node (lf 10625756950164884652056) (lf 756690508969213980) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115691421873) (lf 1112519961656279088) (lf 106115691421873) (lf 106115691421873)) (node (lf 66527500754985) (lf 8781650081564498575420) (lf 66527500754985) (lf 66527500754985)) (lf 3440927)) (node (node (lf 1044931881915957384) (lf 9298023787849274884120) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 7449747535) (lf 8560009900915381501960) (lf 7449747535) (lf 7449747535)) (lf 7449944145) (lf 3244381))) (node (node (node (lf 1204243) (lf 878288799225069596) (lf 1204243) (lf 1204243)) (node (lf 1564857) (lf 8412526040109193527340) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441861148) (lf 1071941381092147226) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 16980599019)) (node (node (lf 12684861595) (lf 1026927929907249210) (lf 12684861595) (lf 12684861595)) (node (lf 106115557187757) (lf 1153019920025387016) (lf 106115557187757) (lf 106115557187757)) (node (lf 140752589668572) (lf 891809488611885104) (lf 140752589668572) (lf 140752589668572)) (lf 8658083905)) (node (node (lf 123708011454617) (lf 1116979578671136798) (lf 123708011454617) (lf 123708011454617)) (node (lf 9445602264933595480224) (lf 1071960072789655603) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1117020816129425576) (lf 9445723866517553774662) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3244331)) (node (node (lf 892973) (lf 8412553052910864777244) (lf 892973) (lf 892973)) (node (lf 14698586323) (lf 8191201120230085984264) (lf 14698586323) (lf 14698586323)) (lf 13577380159482921549872) (lf 3244397)))) (node (node (node (node (lf 188423) (lf 3375485) (lf 188423) (lf 188423)) (node (lf 130854635831471) (lf 8264916051025648255006) (lf 130854635831471) (lf 130854635831471)) (node (lf 1108007568553951430) (lf 8781641045777941495816) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1728691)) (node (node (lf 10268893331) (lf 1116999920575774750) (lf 10268893331) (lf 10268893331)) (node (lf 8120705081) (lf 9150593965840568942644) (lf 8120705081) (lf 8120705081)) (node (lf 52232909938719) (lf 8781442900588476366880) (lf 52232909938719) (lf 52232909938719)) (lf 141304224768237)) (node (node (lf 6375596059) (lf 139651400097918) (lf 6375596059) (lf 6375596059)) (node (lf 4362592287) (lf 87968916832288) (lf 4362592287) (lf 4362592287)) (node (lf 130307766132963) (lf 8781650074967428808752) (lf 130307766132963) (lf 130307766132963)) (lf 1157564759124213952)) (node (node (lf 11342766243) (lf 954865385248292922) (lf 11342766243) (lf 11342766243)) (node (lf 8486466157489704943750) (lf 1062970466325332060) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389501029) (lf 1153051255569743952) (lf 8389501029) (lf 8389501029)) (lf 3440961))) (node (node (node (lf 110511187370119) (lf 107214464483380) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318524526737) (lf 9298167906335885885470) (lf 97318524526737) (lf 97318524526737)) (node (lf 6376104027) (lf 8560009910810986151962) (lf 6376104027) (lf 6376104027)) (lf 16980549861)) (node (node (lf 828750302635278472) (lf 878300894926897196) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 94905178124558541550665754) (lf 1008922878186094676) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9371954918371161129118) (lf 9445624766435030515744) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9445872513900345131196)) (node (node (lf 999903581619609750) (lf 1135030264486920288) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 9371810785588751483038) (lf 135801497845808) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 131407143526599) (lf 999902477678149692) (lf 131407143526599) (lf 131407143526599)) (lf 3260687)) (node (node (lf 7046766601) (lf 1135030261064368224) (lf 7046766601) (lf 7046766601)) (node (lf 1794255) (lf 693629114774667272) (lf 1794255) (lf 1794255)) (node (lf 69826438291503) (lf 9445795942803289505896) (lf 69826438291503) (lf 69826438291503)) (lf 3244363))) (node (node (node (lf 13691617436) (lf 878300893584719896) (lf 13691617436) (lf 13691617436)) (node (lf 1466531) (lf 1008916278968844328) (lf 1466531) (lf 1466531)) (node (lf 9224371956933029675162) (lf 8707709964190497603610) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 113643749955258445950943288)) (node (node (lf 33537319477275) (lf 954870335466537012) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723570860077) (lf 891811141637423112) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510321697) (lf 8707908125872637149216) (lf 6510321697) (lf 6510321697)) (lf 140204578824415)) (node (node (lf 106113677910173) (lf 954848892573876252) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197744817) (lf 1153057306105086000) (lf 141300197744817) (lf 141300197744817)) (node (lf 8121032745) (lf 9445795918614033694780) (lf 8121032745) (lf 8121032745)) (lf 3277089)) (node (node (lf 3959808045) (lf 8264852999531353325596) (lf 3959808045) (lf 3959808045)) (node (lf 647239) (lf 6936768480020026228744) (lf 647239) (lf 647239)) (lf 7449747505) (lf 3162463))) (node (node (node (lf 1728659) (lf 878304192388087836) (lf 1728659) (lf 1728659)) (node (lf 1564851) (lf 9150422824656682041388) (lf 1564851) (lf 1564851)) (node (lf 139103322218709) (lf 8707854079378573721626) (lf 139103322218709) (lf 139103322218709)) (lf 17114816731)) (node (node (lf 12684894365) (lf 1144021520219095098) (lf 12684894365) (lf 12684894365)) (node (lf 139100906021045) (lf 806241100657721370) (lf 139100906021045) (lf 139100906021045)) (node (lf 140752589652128) (lf 8707755012281399296048) (lf 140752589652128) (lf 140752589652128)) (lf 8658067521)) (node (node (lf 8265006124671624773784) (lf 783718703803252776) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1728707) (lf 1044943977214443590) (lf 1728707) (lf 1728707)) (node (lf 1117020815994978472) (lf 8781713137456840015942) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3178801)) (node (node (lf 59927477755949) (lf 954873082634993692) (lf 59927477755949) (lf 59927477755949)) (node (lf 8043744303020015894674) (lf 9445579717244617195528) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1007715) (lf 3441009)))) (node (node (node (node (lf 11208302727) (lf 3539325) (lf 11208302727) (lf 11208302727)) (node (lf 35737416622125) (lf 900818892124225566) (lf 35737416622125) (lf 35737416622125)) (node (lf 9076798001593970114710) (lf 9445732839631948070920) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8121131109)) (node (node (lf 14429708439) (lf 878304193193394216) (lf 14429708439) (lf 14429708439)) (node (lf 12953526453) (lf 1135017069743407162) (lf 12953526453) (lf 12953526453)) (node (lf 105785658228184424664121374) (lf 8117414157129253093408) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 139105067180221)) (node (node (lf 86441664369572614550798358) (lf 1035944475614822484) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523341871) (lf 1062947929088426016) (lf 8523341871) (lf 8523341871)) (node (lf 134155989721314) (lf 9445777897618454413360) (lf 134155989721314) (lf 134155989721314)) (lf 3195139)) (node (node (lf 11745419427) (lf 1026926277821235264) (lf 11745419427) (lf 11745419427)) (node (lf 127556839325832) (lf 1062971569863491678) (lf 127556839325832) (lf 127556839325832)) (node (lf 139104127639725) (lf 8781650099156684619868) (lf 139104127639725) (lf 139104127639725)) (lf 3195205))) (node (node (node (lf 110512261243017) (lf 116561319952468) (lf 110512261243017) (lf 110512261243017)) (node (lf 106114751766697) (lf 900814494748737576) (lf 106114751766697) (lf 106114751766697)) (node (lf 6376087579) (lf 6936768489915630878746) (lf 6376087579) (lf 6376087579)) (lf 16443547829)) (node (node (lf 50031738707987) (lf 954870334929666092) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224227824150620029082) (lf 1117015866312949856) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510338141) (lf 1062937480238071840) (lf 6510338141) (lf 6510338141)) (lf 9445872510601273245884)) (node (node (lf 35736342749213) (lf 1135032463510175844) (lf 35736342749213) (lf 35736342749213)) (node (lf 70922862567473) (lf 1044933531652653104) (lf 70922862567473) (lf 70922862567473)) (node (lf 9076843046387410583718) (lf 1153024867290447932) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3490067)) (node (node (lf 128104984289447) (lf 7084252369413516525592) (lf 128104984289447) (lf 128104984289447)) (node (lf 1925339) (lf 8707556831907562078216) (lf 1925339) (lf 1925339)) (lf 1076488969238724782) (lf 3211601))) (node (node (node (lf 148439304617990) (lf 954870333587488792) (lf 148439304617990) (lf 148439304617990)) (node (lf 12685090997) (lf 1144024267790204968) (lf 12685090997) (lf 12685090997)) (node (lf 68725718605909) (lf 8191246166121964421146) (lf 68725718605909) (lf 68725718605909)) (lf 1153058410315284664)) (node (node (lf 10478164998020239958042) (lf 1116999922052169780) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 68723839311925) (lf 999897532694511624) (lf 68723839311925) (lf 68723839311925)) (node (lf 8657838161) (lf 9445804910420125663264) (lf 8657838161) (lf 8657838161)) (lf 9445881521099733975230)) (node (node (lf 106113677910161) (lf 1134992877669023772) (lf 106113677910161) (lf 106113677910161)) (node (lf 141300197728417) (lf 103359462211635) (lf 141300197728417) (lf 141300197728417)) (node (lf 136904835915977) (lf 1044943972181082182) (lf 136904835915977) (lf 136904835915977)) (lf 3227941)) (node (node (lf 1342130966965370924) (lf 900814493943431196) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14966972615) (lf 8191147077034557440008) (lf 14966972615) (lf 14966972615)) (lf 8657936465) (lf 3342687))) (node (node (node (lf 14295474329) (lf 963877533110681628) (lf 14295474329) (lf 14295474329)) (node (lf 1564823) (lf 9150593961442522431532) (lf 1564823) (lf 1564823)) (node (lf 139103053717661) (lf 8781650062872800903194) (lf 139103053717661) (lf 139103053717661)) (lf 9372081034554964132026)) (node (node (lf 121508719763613) (lf 1008913531800387648) (lf 121508719763613) (lf 121508719763613)) (node (lf 139101174472885) (lf 84670381948954) (lf 139101174472885) (lf 139101174472885)) (node (lf 15369789603) (lf 999895880608383024) (lf 15369789603) (lf 15369789603)) (lf 141304359002361)) (node (node (lf 15235080355) (lf 109962438246440) (lf 15235080355) (lf 15235080355)) (node (lf 2654308) (lf 120958292295760) (lf 2654308) (lf 2654308)) (node (lf 909419) (lf 1044956066809086032) (lf 909419) (lf 909419)) (lf 3391797)) (node (node (lf 15906349229) (lf 1135017067730141212) (lf 15906349229) (lf 15906349229)) (node (lf 761941) (lf 8707754990291166740488) (lf 761941) (lf 761941)) (lf 2007267) (lf 3424627))))) (node (node (node (node (node (lf 1597575) (lf 3408249) (lf 1597575) (lf 1597575)) (node (lf 7449485359) (lf 9371954881531346681884) (lf 7449485359) (lf 7449485359)) (node (lf 134155184283858) (lf 1044909887320621064) (lf 134155184283858) (lf 134155184283858)) (lf 2023635)) (node (node (lf 116560313385106) (lf 878294296917508126) (lf 116560313385106) (lf 116560313385106)) (node (lf 9076653869361316282518) (lf 9371954891426951331886) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9298154428528259072156) (lf 6936768493214165762080) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 68727329366077)) (node (node (lf 1302559) (lf 116561655914580) (lf 1302559) (lf 1302559)) (node (lf 139100905971869) (lf 806241101060374560) (lf 139100905971869) (lf 139100905971869)) (node (lf 7315693667) (lf 8191345257408394657840) (lf 7315693667) (lf 7315693667)) (lf 141304358772929)) (node (node (lf 6778429485) (lf 864786795630952494) (lf 6778429485) (lf 6778429485)) (node (lf 127008023060679) (lf 135805524607056) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846266603) (lf 1062971565098647632) (lf 16846266603) (lf 16846266603)) (lf 3522871))) (node (node (node (lf 1122313) (lf 3473791) (lf 1122313) (lf 1122313)) (node (lf 35737416605737) (lf 963880282023968798) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510272537) (lf 9445795890026731372552) (lf 6510272537) (lf 6510272537)) (lf 8389566517)) (node (node (lf 10805780631) (lf 1008913530189774888) (lf 10805780631) (lf 10805780631)) (node (lf 12953526425) (lf 1026930679088971840) (lf 12953526425) (lf 12953526425)) (node (lf 123710025097375) (lf 9445579730438756728864) (lf 123710025097375) (lf 123710025097375)) (lf 141304224653533)) (node (node (lf 122608365609119) (lf 1026938375871692886) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114341567) (lf 846775148047990832) (lf 17114341567) (lf 17114341567)) (node (lf 61029808365639) (lf 8117459208518689669180) (lf 61029808365639) (lf 61029808365639)) (lf 3178761)) (node (node (lf 1384489) (lf 1008922874427998292) (lf 1384489) (lf 1384489)) (node (lf 876635) (lf 1071986461069115443) (lf 876635) (lf 876635)) (node (lf 1135037413930401964) (lf 9445795936206219739228) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3162439))) (node (node (node (lf 900812294652559497) (lf 136352529252472) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 797232803100295312) (lf 9297969753449839362088) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 16846135515) (lf 8707655920994969059354) (lf 16846135515) (lf 16846135515)) (lf 974935)) (node (node (lf 102815008792731) (lf 878307492130979886) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738222026797) (lf 9150621006130030886998) (lf 35738222026797) (lf 35738222026797)) (node (lf 8657838175) (lf 8707854082677108604960) (lf 8657838175) (lf 8657838175)) (lf 115457138711701987074490430)) (node (node (lf 35736342732825) (lf 1135043458626453624) (lf 35736342732825) (lf 35736342732825)) (node (lf 96718788228421268288176160) (lf 1071953475719815216) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 57731273498665) (lf 9445723861019995635772) (lf 57731273498665) (lf 57731273498665)) (lf 3293467)) (node (node (lf 128105521160329) (lf 9150395792063801491480) (lf 128105521160329) (lf 128105521160329)) (node (lf 1695823) (lf 720650712538939400) (lf 1695823) (lf 1695823)) (lf 8657952877) (lf 3490139))) (node (node (node (lf 11879587985) (lf 1116999920173121560) (lf 11879587985) (lf 11879587985)) (node (lf 516135) (lf 900815594528817196) (lf 516135) (lf 516135)) (node (lf 68725718556701) (lf 999883785980477466) (lf 68725718556701) (lf 68725718556701)) (lf 8389615675)) (node (node (lf 1286299) (lf 954870335869190202) (lf 1286299) (lf 1286299)) (node (lf 68723570810909) (lf 1071931485487259656) (lf 68723570810909) (lf 68723570810909)) (node (lf 123710025212065) (lf 8707709976285125509168) (lf 123710025212065) (lf 123710025212065)) (lf 70927023841345)) (node (node (lf 123708011454621) (lf 963857191340261406) (lf 123708011454621) (lf 123708011454621)) (node (lf 7121298999747529801888) (lf 1062952873400696883) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 128108474212521) (lf 8560280150977884684358) (lf 128108474212521) (lf 128108474212521)) (lf 3457321)) (node (node (lf 4094042157) (lf 8264952078723155656732) (lf 4094042157) (lf 4094042157)) (node (lf 5839167571) (lf 7305757404690416893960) (lf 5839167571) (lf 5839167571)) (lf 7047094321) (lf 3539303)))) (node (node (node (node (lf 1105927) (lf 3539321) (lf 1105927) (lf 1105927)) (node (lf 104465417232550) (lf 6420241643651337650206) (lf 104465417232550) (lf 104465417232550)) (node (lf 122609976631495) (lf 8191345235418162102280) (lf 122609976631495) (lf 122609976631495)) (lf 2056371)) (node (node (lf 5838675991) (lf 109964250300446) (lf 5838675991) (lf 5838675991)) (node (lf 8120639541) (lf 8265006135112823734324) (lf 8120639541) (lf 8120639541)) (node (lf 69825498701911) (lf 8191147090228696973344) (lf 69825498701911) (lf 69825498701911)) (lf 114852675792889672658288700)) (node (node (lf 4228128799) (lf 126457260564582) (lf 4228128799) (lf 4228128799)) (node (lf 9298010295745849426076) (lf 891800695136108576) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 860261) (lf 9445723854422925869104) (lf 860261) (lf 860261)) (lf 141303956119745)) (node (node (lf 3154452519) (lf 954862086713409588) (lf 3154452519) (lf 3154452519)) (node (lf 7896134315035445444742) (lf 999920075568562268) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941613) (lf 1071984262045827152) (lf 1941613) (lf 1941613)) (lf 3350935))) (node (node (node (lf 84122371432583) (lf 107213659177000) (lf 84122371432583) (lf 84122371432583)) (node (lf 11215908654132681343016) (lf 9150539910550412492830) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8120868889) (lf 7305631313796454940698) (lf 8120868889) (lf 8120868889)) (lf 16712114405)) (node (node (lf 12416458905) (lf 1135014319756378152) (lf 12416458905) (lf 12416458905)) (node (lf 16711622809) (lf 9298167925027583557696) (lf 16711622809) (lf 16711622809)) (node (lf 9371954918371161194702) (lf 8560181050895361425440) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 139104664527037)) (node (node (lf 999887088878043286) (lf 1144031966183538774) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 12819226783) (lf 891809491229130800) (lf 12819226783) (lf 12819226783)) (node (lf 131407277777095) (lf 8781541995173441486908) (lf 131407277777095) (lf 131407277777095)) (lf 3162383)) (node (node (lf 3288670217) (lf 1144031962760986710) (lf 3288670217) (lf 3288670217)) (node (lf 1794253) (lf 6493947543058389352456) (lf 1794253) (lf 1794253)) (node (lf 8523735143) (lf 8781713150650979549278) (lf 8523735143) (lf 8523735143)) (lf 3342663))) (node (node (node (lf 13691486352) (lf 878288798956634136) (lf 13691486352) (lf 13691486352)) (node (lf 417811) (lf 900825489865179176) (lf 417811) (lf 417811)) (node (lf 14967070875) (lf 8117414153830718210074) (lf 14967070875) (lf 14967070875)) (lf 2023639)) (node (node (lf 981886983818403986) (lf 878304193998700596) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 33539064504349) (lf 806241099449761800) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010329633) (lf 8707863089876363362336) (lf 70925010329633) (lf 70925010329633)) (lf 141304358887647)) (node (node (lf 10625756967207516225564) (lf 783712106733486108) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115691421857) (lf 1153018270220443696) (lf 106115691421857) (lf 106115691421857)) (node (lf 8121032805) (lf 9445732868219250393148) (lf 8121032805) (lf 8121032805)) (lf 3178785)) (node (node (lf 1044936279962468488) (lf 6420178592157042720796) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 663631) (lf 8707583853505326350344) (lf 663631) (lf 663631)) (lf 7449944113) (lf 3277149))) (node (node (node (lf 10109185075051814371347) (lf 878294296783290396) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1515687) (lf 9150395803058917769260) (lf 1515687) (lf 1515687)) (node (lf 12839492372788973043740) (lf 1153006175592775706) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 16980599003)) (node (node (lf 14832345243) (lf 1035935129162006586) (lf 14832345243) (lf 14832345243)) (node (lf 106115557187741) (lf 720660606197432346) (lf 106115557187741) (lf 106115557187741)) (node (lf 123709958095008) (lf 8117459201921619902512) (lf 123709958095008) (lf 123709958095008)) (lf 8658067577)) (node (node (lf 123708011454609) (lf 1134993977180651550) (lf 123708011454609) (lf 123708011454609)) (node (lf 9445602264933327044768) (lf 1071960077420576828) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1049465172316979368) (lf 8707863110767084290118) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3260715)) (node (node (lf 7315365933) (lf 900825489059872796) (lf 7315365933) (lf 7315365933)) (node (lf 14698602707) (lf 8560136001704948105224) (lf 14698602707) (lf 14698602707)) (lf 13577380159482652917808) (lf 3309933)))) (node (node (node (node (lf 319495) (lf 3391869) (lf 319495) (lf 319495)) (node (lf 1071961176731410598) (lf 8412490003615593103390) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1108007568553951382) (lf 8560289124092278980616) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9224480056518695862450)) (node (node (lf 10671562903) (lf 1144021518340046878) (lf 10671562903) (lf 10671562903)) (node (lf 3825541145) (lf 9298167918430513791028) (lf 3825541145) (lf 3825541145)) (node (lf 69825364418591) (lf 9445525687243228184608) (lf 69825364418591) (lf 69825364418591)) (lf 141304224768221)) (node (node (lf 52231030431771) (lf 963886881576763476) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523358271) (lf 135800424103968) (lf 8523358271) (lf 8523358271)) (node (lf 134706081112293) (lf 9445732861622180626480) (lf 134706081112293) (lf 134706081112293)) (lf 1157564758855778496)) (node (node (lf 11745435815) (lf 1008908580776837178) (lf 11745435815) (lf 11745435815)) (node (lf 128106595147913) (lf 1112518865097424988) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693613) (lf 1153052355081388112) (lf 7315693613) (lf 7315693613)) (lf 3522881))) (node (node (node (lf 92919001391241) (lf 107214867136570) (lf 92919001391241) (lf 92919001391241)) (node (lf 106114751783081) (lf 9371954882630858309662) (lf 106114751783081) (lf 106114751783081)) (node (lf 6241869907) (lf 8707583863400931000346) (lf 6241869907) (lf 6241869907)) (lf 16980549845)) (node (node (lf 1269787) (lf 878304193461829676) (lf 1269787) (lf 1269787)) (node (lf 138001394393243) (lf 1026937276695609428) (lf 138001394393243) (lf 138001394393243)) (node (lf 9371954918370892693662) (lf 990879885126402080) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 9445872513900345000124)) (node (node (lf 999903581552459926) (lf 1144037463741677664) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581121) (lf 990890336124108848) (lf 1581121) (lf 1581121)) (node (lf 131407143297191) (lf 1044938474622943292) (lf 131407143297191) (lf 131407143297191)) (lf 3293455)) (node (node (lf 57727649128457) (lf 1144037460319125600) (lf 57727649128457) (lf 57727649128457)) (node (lf 1925327) (lf 8117261021547782684680) (lf 1925327) (lf 1925327)) (node (lf 140203773452463) (lf 9445804952201567518828) (lf 140203773452463) (lf 140203773452463)) (lf 3293515))) (node (node (node (lf 5301985287) (lf 878304192119652376) (lf 5301985287) (lf 5301985287)) (node (lf 1466515) (lf 1026930677478359080) (lf 1466515) (lf 1466515)) (node (lf 1810525) (lf 8781496940485470027802) (lf 1810525) (lf 1810525)) (lf 141303956283625)) (node (node (lf 51129505521691) (lf 963877534721294388) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723570860061) (lf 98415418146824) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010313297) (lf 8781695102167609573408) (lf 70925010313297) (lf 70925010313297)) (lf 140203773386943)) (node (node (lf 88521357598865) (lf 1008892088102420508) (lf 88521357598865) (lf 88521357598865)) (node (lf 141300197744801) (lf 891816085010481203) (lf 141300197744801) (lf 141300197744801)) (node (lf 136904835916005) (lf 9445804925813288452156) (lf 136904835916005) (lf 136904835916005)) (lf 3326241)) (node (node (lf 7181131823) (lf 6862945485923151052828) (lf 7181131823) (lf 7181131823)) (node (lf 7449862223) (lf 7305703361494888349704) (lf 7449862223) (lf 7449862223)) (lf 8657936489) (lf 3211615))) (node (node (node (lf 10403111059) (lf 878307490923020316) (lf 10403111059) (lf 10403111059)) (node (lf 1466535) (lf 8265006130714777223212) (lf 1466535) (lf 1466535)) (node (lf 123709890928797) (lf 8781641055673546145818) (lf 123709890928797) (lf 123709890928797)) (lf 17114816699)) (node (node (lf 14832378013) (lf 109964250579008) (lf 14832378013) (lf 14832378013)) (node (lf 139100906021037) (lf 846775146571595802) (lf 139100906021037) (lf 139100906021037)) (node (lf 6913040483) (lf 8781541988576371720240) (lf 6913040483) (lf 6913040483)) (lf 8658034785)) (node (node (lf 8265006124671624773776) (lf 810740301567524904) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1859779) (lf 1062958375723958342) (lf 1859779) (lf 1859779)) (node (lf 1925227) (lf 9445795924111591833670) (lf 1925227) (lf 1925227)) (lf 3211569)) (node (node (lf 7315365933) (lf 1008916278163537948) (lf 7315365933) (lf 7315365933)) (node (lf 1744981) (lf 891787498379329544) (lf 1744981) (lf 1744981)) (lf 111830139851395718072385586) (lf 3457393)))) (node (node (node (node (lf 13355786375) (lf 3359103) (lf 13355786375) (lf 13355786375)) (node (lf 3288719405) (lf 7084387480700872769566) (lf 3288719405) (lf 3288719405)) (node (lf 6510272597) (lf 8707908112678497615880) (lf 6510272597) (lf 6510272597)) (lf 8121131093)) (node (node (lf 14429642887) (lf 878307491728326696) (lf 14429642887) (lf 14429642887)) (node (lf 12416622761) (lf 8486457139288823463994) (lf 12416622761) (lf 12416622761)) (node (lf 140202833862875) (lf 8191201133424225517600) (lf 140202833862875) (lf 140202833862875)) (lf 139105067049149)) (node (node (lf 88521357615255) (lf 1117009268907638868) (lf 88521357615255) (lf 88521357615255)) (node (lf 8523341855) (lf 1112518861070893088) (lf 8523341855) (lf 8523341855)) (node (lf 134156258156770) (lf 8781713125362212110384) (lf 134156258156770) (lf 134156258156770)) (lf 3227907)) (node (node (lf 15503515811) (lf 1135012668878323776) (lf 15503515811) (lf 15503515811)) (node (lf 127556839325832) (lf 1112518865231642718) (lf 127556839325832) (lf 127556839325832)) (node (lf 139104127590573) (lf 9445732885811436437596) (lf 139104127590573) (lf 139104127590573)) (lf 3227973))) (node (node (node (lf 756688309946753158) (lf 117660831580246) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 97318390276241) (lf 6862972514117985091624) (lf 97318390276241) (lf 97318390276241)) (node (lf 8255135771) (lf 7305703371390492999706) (lf 8255135771) (lf 8255135771)) (lf 16443416757)) (node (node (lf 10404224882845128286226) (lf 1026927928967725100) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1126003273486450842) (lf 1135030264822464608) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332690051153) (lf 1071944679627030560) (lf 53332690051153) (lf 53332690051153)) (lf 2089087)) (node (node (lf 53328528793629) (lf 1144039662764933220) (lf 53328528793629) (lf 53328528793629)) (node (lf 70922862567457) (lf 1062946276330856496) (lf 70922862567457) (lf 70922862567457)) (node (lf 9076870067985174806694) (lf 8191345264005464424508) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162395)) (node (node (lf 128104447402121) (lf 8264843990133075312664) (lf 128104447402121) (lf 128104447402121)) (node (lf 1053962173398220994) (lf 8781343808202534502408) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 1144045712696787118) (lf 3244369))) (node (node (node (lf 148439304618014) (lf 963877532842246168) (lf 148439304618014) (lf 148439304618014)) (node (lf 16443220149) (lf 8486529186987256873000) (lf 16443220149) (lf 16443220149)) (node (lf 51133398294557) (lf 8560181047596826542106) (lf 51133398294557) (lf 51133398294557)) (lf 1121531563521933496)) (node (node (lf 10805813403) (lf 1135014320561684532) (lf 10805813403) (lf 10805813403)) (node (lf 68723839311917) (lf 1112511162878771208) (lf 68723839311917) (lf 68723839311917)) (node (lf 6510223393) (lf 7305757426680649449520) (lf 6510223393) (lf 6510223393)) (lf 9408965512754617893054)) (node (node (lf 123705863954577) (lf 783713206245113886) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115288670369) (lf 103366106153020) (lf 106115288670369) (lf 106115288670369)) (node (lf 136904835915945) (lf 1062958370958999622) (lf 136904835915945) (lf 136904835915945)) (lf 3309861)) (node (node (lf 163834346553388) (lf 8412490002516081475612) (lf 163834346553388) (lf 163834346553388)) (node (lf 16040714439) (lf 8560081958509419560968) (lf 16040714439) (lf 16040714439)) (lf 8657936433) (lf 3514795))) (node (node (node (lf 14295670937) (lf 1008913529384468508) (lf 14295670937) (lf 14295670937)) (node (lf 2023615) (lf 7084360467899201519662) (lf 2023615) (lf 2023615)) (node (lf 9298167940976811344076) (lf 8707908122574102265882) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 2072701)) (node (node (lf 1548445) (lf 1026927930309902400) (lf 1548445) (lf 1548445)) (node (lf 106115557073053) (lf 135800021450778) (lf 106115557073053) (lf 106115557073053)) (node (lf 15504007331) (lf 1044931877553176624) (lf 15504007331) (lf 15504007331)) (lf 141304359002337)) (node (node (lf 124256760676515) (lf 1008898685172187176) (lf 124256760676515) (lf 124256760676515)) (node (lf 21744091220) (lf 120954265763920) (lf 21744091220) (lf 21744091220)) (node (lf 876643) (lf 1062970465587003472) (lf 876643) (lf 876643)) (lf 3522869)) (node (node (lf 129754989985965) (lf 8265096193911231774748) (lf 129754989985965) (lf 129754989985965)) (node (lf 958549) (lf 8781541966586139164680) (lf 958549) (lf 958549)) (lf 2007251) (lf 3506547))))))
set_option maxRecDepth 524288 in
private def p27597 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38021cac37307290e361b9838c958f0dcc6de46d98c961b62160c25305810afe12982be8dbf192c36f46db8c961b6a1fac37507e9197e324865e8cb3192432c453d8c9a14f23f8c64d158d14fe326853e8a73193429c453b8c9a14ea1c9c37307250e3e1b9838e8a070ddc281417f84aa05fa0e1c64f038510563278414883b193c20e44178c9e105a20dc64f0835191e32086468fb31fc43ec4ef58f3a1ca2779c3df077d3b6e2238eda9de310341d483830f66204c3d44eef87560ed42404ee7815a3b9a775c7290e6200a402d80a3020e05ca00dc01b1dd53bb6291856e9cff018c73f4eeb803a0a1a773cee701093ba60338e7e9dcf001401f4e7f878639fa396c78f0e593b9631a86b49dc71a242364ee180263b3a76fc6350d753b7614f80829db7111430b4d619ac20f441e98d889db33aac2dc47cb8f96204c3a8814e838f071c1434ed78e421d1a3c3c2690f321e1a76ac2b3132d3a6e38a8e9b0e2d1d0640987409da73b4c06c80db18613b4e65b80d518c9388671087ca9d6b0dd41df47cf8f9e1fc43d046dd8cea1b723b4ceb50ed13b4674c84849d8f0c947638134857b094c19582bc9d9f02940144ecd913222e411088b29d97182c2c5853d0b853b2612982bc9d8f09c41b34ec58c2e3aac1bb83be8dab3a1c36a47e590161f923fdc7fb0bed29e653c89f29d87039c03980889d830acc5da4ebf880a100c7554ebd89aa11aa75dce8b0f793ae613e83669c7b193c71e4eb793820b444e44eb590221e6a759c19704210aee12982ba8e7f1cfc408874e93a30acc4e84eb188863aa272ac4431ca91d5e3c787569d5f3aac1df4e3b8c9e38ea756cdfd0cf93aae2c585890c2d3aa608084849d4f0cec0a74ea5853a0d9a6b0cea31ac20f5c6ad4ea3879a0f2c6b84ea189a611a274fc0a3010939d62748e749d3b1b3c2df4e9b8c5a1aea74cc67105753a5e1bb86169d2b0a9c1b34e93858a0622748c4c108d93a3e6fc87e89d1b02b402047558fe21d52745c8130f95106632784189d0f110c3678e869d13110c743c4e509691b5627383c301f6110c25a8481090a1b54742c6370d693a0e03986bc9d0301cc22780ca94f329e4024899e9cff03ec0274e7d8c9e192c25c4e7b8c9e192c2574e7987620eac73bc52f0b79384670880848e8b1fc43a24e758d9e12d234cc6990d4a185a739c20f0b8539c61d883ab0a5e16e2737c35706c60a1a736c25704aa0032735c4d109be330a734ce691cd613142688d9e9cd739a46c184bd1b1539a626384dd09a635ea733c3c500a939960e380b10089398e0c88db88fdf1f6c3f744b7855602d2259c4b7076a12ca730c3b7077a12c272fc09b082d1e06325832d0f011b7632586dc84c3094c17982609cbb199432186e50b661b0a15cc2530571396e02d8e5980521cbe39788110e4d395e138826d026d395627384848f731ee41d44e5387ca0dec728c79d0f79393e151808285730cac15c465d8c921972330c6490cc11cae401872a903f083c0d185b88ff31fe440f47eb90261faa6ecc6491bb1386670c825a9c9b0abc6ec42b5849a02e415a4e4b849a0ad2724c27104da04b2723c7911043208440f4e45887a04540604e4384fa0dba720c37b1c7f1cc43cec8130f3919862b486609c7b027471dc3eb083138e63d588030e651e5e3cb879910391e2641087889c6f0cbc1074e35833614f2718c3231c6138ce28a8616826704cc12d4e158c920ab470a4e31832e08dc1074e2f8bd2177c2e98d929c5b0c941b74e2b866216f23bfc07f09011c8e391877e84b7092c12d4e298c9619ac36c47f9904220123b3c7f90ecd389e3ca880990162022712c6350d6d388e3b387f9101904ce3be8806825f04bc13e81329c43204c3a84e1f8c721ada70ec7230f2d386e193836e8cb7192431982a30cb538663c9877d90321df23c0c6770db91c96392878104d1385e3ca876590161d923f0c8210fc13856316865a8fef1fe43fb4e138cd6185a708c2fb010d2926129864b0cee185a522c25104c1085633586da8427084c13d82148d7b112406546b98d7a17ec35c49d993b229141678a489c1f094c33882be9bfb094c15c4dd1869214861348dd10f21146e3248dfc86e3146c2fe852086db0dc4136836c9c1b1c1c19386dc83a30aac0e84e0b81e6013a1b0c36106aa0a1a704c7ed0f3f200c3cf4e0787860404027439186e60e42330c2ad0cc138162fd860d080d380e15580990169074e1558257012a370a0e6c1cd04de074a700c2ad0cbd37fe15786609bfb0abc32f4dfb8c5e19626fcc8110ed137de285837c9beb0a741b54df38fe21f3a6f8c51106f91dc60da802a8e431c843b84def815a020a6f6c37d031a37ae3d1875f8fb61d7a6f4c44b0c2d379e35686168ed7204c3b54de5840e01726f1c05d1b8f371c3b54de1889e0efa6efc1af1bbb004c0154ddb8afa08140ed4dd98c5a19726ebc1b10a1e062a22ec45d0b353756153836e8f4f20443d34dd38eb6204c3944dd190421e026e7c01900b9373602e83a503b5372e408872e815702ac1434dc990221cfa6e3c8130e611d76401875c9b8b0f842e04dc38c9a066c1434dc1854e05a405a4dbf8c9616dc563c1a30a7d298e2a1855114c514ee0cd853a8387026420b41bd838606f414346478c8a191c5634dbd80420e526ddc28b058a0d0a6dcc4f70a51) (q (ReplayFast.packedGroup 6 0x37247964fbb902e3d227dcc3411a793ede2018f789f6b376c67040b3898602ca7d9c0eb1f6301cc0674f259dc2004c1e8840d1e493ebe1df80cf0cf20aea1fac075081e0fd27d6c10b087a03027d5c57d03b514961e985249f531cac7674761887604243b080c09f4f02c400d4fa59b8e017a7c2c3731f093e8e08884c91f3605347d0c7550e693e7e3938dcb1f353e7601182869f370f64088805a9f33082402f4f9787821ab420284869f2b1e7c74d4f938b063782765c0571936041c0848eca9f23121c0678f8f86561f527c6c1b51bb93e2e0528f06902f0f7c40b405780ae03cc7c18ce1078a3e245f481af002200ac39487270ed6372c02a805701e63e0c67083c51f122fa400881e31b9b080c6e64f8980c6013a7c3cdd70ebe1e8c74d4f858b063bca7c1c3c500ce07ec0294f81840607627b1c6331ec5048624281210fa93dfe1ec811500bd3df6041863f01090af633882bc9ef713ac2424f798b0e161430b4f778106021431f8a449eeb0e1410085230b793dce3b58f149ee31eac3e64f6f881a0e0a78ac57d1e29379e1e083bf090a161c6f34f6d9db6185c2c383be9ed714141be4f698afa1e127b3c1a700553d962c18e769eaf0f647ab4f638546197271cc3851c72373a7b0c1b51d363bd40154f5f88a2185a7aec3c10b423d6e3568eb58d363b6c75a86169eb30ca43ea4f57822a016a7aac1c1007d1b7e1e086a70b410cb619686770dbd38ce28b8e329ea73d441be43eb87d6105a791c3db1e453d4628285a49e9f160c2d24f4d9dea0dea784cf090f9102ce21a846a815702cc0554f3b886a3cea790c37b1e1f1e9c3cd4e9b8a1e0df2738c18306f91fb63d383848dab126c3ec87ac82ef1e7c789405782ee015c1ec8d3507aa34941ed8d3b00ce338436a83c71a72177c2ed8f211a7a34dc0af815d0d9e14bc74d858b0b71015e0bb83d91a6a0f5469283db1a7603cc69c805719c207fc02985df0bb634f469b87e98d9e39c202bcd3901e607b40bb83d91a6a0f6c69d86d51a660e9478785111d1e166c02b87e90fda1c6c3ae879f00da06341bf825907ee0222747c5110b363a3c0ed47fd8ffa1b3c78f46d582ee0f1c5af8b63078603ec36a83db1a76381c0af83d507b2349469a83730886395424083bf0c6e162c75586b507d63d2e36784ae8dab05dc1ed83d91a761b5469a4f498b9634ea79cc67b05791d863a2873500b505de0bb8f391e9234e42bd87b901e60ea43cf876103da3d2c5f4851106fe06341fb8259015a022a7a5c177020e3ce47a48d390af61e143988ef69e9310ec21a8c4d024634d27a3c52f0ad53d06398805a9e7f0184794cdc703b53c2e0ff805482ef34e479c81770af63d045f480631e523cfc670820303b61c843c185df1e153cfe69c8f391e7e05da7a2c00500813d0669c857b1e863d046704f4380223cd27a0cd391e7205dc0338f291e7f144478c87a30f361fbc39e859b086a3c3c69a4f3d80c6382a79dc4bd08d537861f08de09e7334e46998e7f17d20044703806719c23cd60f982031e6a3cde398805c9e6b1dac2bd820303b53cce77a837c9e5f0a845224f258e4e1e9c1c14e638406378c73146d587c21b520bbcd391a7615e479285c70b9634f4670836500ce3ca479780d302ee13a469a8209086a3cc63b981da9e5f34e42e58ce100ce171c69e83651e4a15e40798177097613a469a843507fa1cf4796c7c908d53cae00d803e8ee71dcc3dc4f2983c63c9e079804c9e4b34e469985cb01f634e467080670b8e34f4275836502ed3c8e0088de49e43177c2ed8d3d1a6e1b3c3fe852f1e3f0ef42dc4f1d8aa200aa78dc0df1e053c661fe837e9e2f01a40e282489e2b08240ed4f0b9e1634f2789c3fd06f53c3e3418f0f09d234f2788c36504913a1e06f8e869e1f19fc3418d3d06ca3c3636787149e1710cc21a87fd1a693c2621d873c8a4b14941c24f07802200a2782c2b103bd3c0e03980ca9e0302b401f4eff87ee0dea77ec40d10253bee2bd873c9df339d46704e7787be39da77bc01100b502be05380af050d3b461ef838e9d973a0c6264ea38412017274ccdcb1ce93a1e03980849ceb080c02f4e638af6397e10181dc9b7719dc19682ba9b73081c6e74d61822a391440cc00100b5205e2978390838306ec0e08286902700641c148119b96202e1018dce90070044400c20300b91ffe1298ed08c07180c76547fd87c239d23fdc6451cc51f7e3228db88a53191429446558c821952362c6430d891b1e32186c68d87190c36147db862236ea3eac2531d311ec66b083c91d451e661f08e868e971e643a5478f90161ec2134c80b04d11dce3c787728ec31e3c3b047498f1e1d2239cc78f0e711e1640987848007204c001475b90261d6a220c7df088101be3ef806e8f8f20643fd471d90321c723dbc819102d1e2e40c878a8f1b1f6c3c6471f90061c7a3d5c8030f551cf6408873c8e37204438d47b590221f522fbc8010bed1ece3ff85f68f631ff42fb44418f8e11021d4c7b507511e163d983a88f071edc1d4473d8f620ea2134c78504d11cee3c1826880df1cf4037471d8e7601ba001c71d00051c7e38f80028e371c6c0014e5d81c2013c1d780ca9b9f0f546e74e4d8c92393271ac31d1cb938363268e3487e30fc472f42158c960852700c64b1c1937fe3248dfe9bf719246fd4dbd8c92) (ReplayFast.packedGroup 6 0xf927aac0691ea940c62bd81dea05f004c1c14fcf89a20ff4729466f852219ba6dec3c51f9d16a62b48dbc8b47168c1d885a89c0319ac2508e00a05b113c0664e17801a39b40ce82868cdf06e470b83488cdb19b433783bea0570c7436141dd840a077240bc397003e205a814c3c301f61202813c3211d91409631284670d1d408e33286c2a0430b7412d43458dce0c5c1a2501f862a0d1280ec5830b4d3a4621a8e90a037045421e8ff300b5406622183e1077d405e7578dce9b8b1b3c6e25015876a170a809c5770cfe169a730c3b71cc212bc19986daa0231cac72f4fd59faa3c0a807c449090140361de8480a01719547138342a01313947a55007800601b435e500582020152801ceaf07c9400626f83cf07ca3fec3df4fff889e3ff60738f029ff71cac7c54ee19dc23fe669983e49feb03ec7c14fbb8892033a7a5c3e11e95048e06f81231e053ed6324856c9f471a9c2758485077a16827c3c4d91e9b0424782c3cf1bba0f92757c7390f8939160338e0a9bbb1eec6e58ef69a77042402d4d3789b20f92699c72d0f893386001871d0e752fa65f4838499371eac3df4c4d88761e125f4c5471bb92d766e58774878f1394242412b86e63aba02bc12b01a6015c64d83c7075e0f0c1e28d331a72035c6268073019e117e158845e8ed314cc143445f8af607b40ef87691be10f1e1e3845f1c8a34e222fc45f17d204ac069804f00ca3384101805503c62d7400f8f871a6e0e5c40b8d3b07b63e947da4e4588be2fa409580d3009e01946708b5d003e176c69b83971f7534966e58ef896bb2d746924b61889e04d25aec3d50032117c5f4812b16ba2d841e38e4500ca016c67087310e660794101876b0f3a1eac79f81d9070615fc2c0800306f60df405d83e9012201bc31487b29c8b04ac06980571936013c703804d075e0f1469981e31a72035c2bd8511189a0df403987a3019e1c84782445f88be04ac069805719363d341e18d33075e035c6268f03020e00447d1879b1b963bdc02c83db040239127d1cfa31e9939167228d3a88bf117c6924e6383d20f54731445f9e9a0f1469c857b002604ac069805719360f0c69983af01ae3134781810700e60f547fa8ef708be39027fbc79d06f53fd63c2873d0e521e6c72f4f4d804e3d327f9c7390f713fc61ea8ef71fbf38fc1be4fbf8c7a29127dcc071050d37ae6f5837c9f530ff47ef4e9f8e7a3a7a6e9cdd3031537ae6f5818a9ed314147a743d387a63da269ac4fb0c2d04ae69a87310f3a04ac7d1c3c51a720f0c69983fd1e9314441bf4ebf88763af269ac12b078634cc1e38ebf189a039c1d78073019e0ac41fe8f030656015c64d8f491a6a017c1d183a51d7a1f4439081e09a6b34d4032820319c13d261e189551e5b381415d4ef980323be275fc12b07863afa77cc3d500b53a7e3e48ebc9a6b015c64d8be900223ea469a4e5f86f63a7c0144e45878a34e473c8d371bee1e9439687709a6b2fa41e38ef707aa34941ed8d3b00220164100812b1a6a39e469b4d3580ae326c1e38ef7074604ac1e28d39078634cc6fb87a11be63af23ffc1a7048d0f1e02b8c9b02123914626412b80ae326c7f883c7189a039c03987ff1a6639140958ef90e621cd474587551cbe34d426180b3029a3a7e1fb8e9e9cbf0f1c626812b1df21cc474580e7009e0194670805500e6015c64d844f019e0ac472f83a71d79397e3b581e31cbd04ae03980e707b60f541ec8d3b1a4a34d41b9844f1bc23c0c067858b02560aea77cce4501ce013c0328ef89c8b039c02b8c9b020e0444781844f1a691ffe7f883c7189a039c027806519c201cc02b84490d7a033c1958f2d1c8a1cd43aa87ff1d9704d413880971eed1ffe7658fb90ffd3cb61e38c4d01ce1124027806519c20f6c1ea8d3b1f7e3492722c0e71d9639d21e3c05719360f1c69a843d1c8a34cc5af805719360f1c69a8e451a663e6c00083fd1e59391602b8c9b02120f1c69a843d07b23d2439887350e821e743ec8e45000213247d1849b08460dea7a4ce0700ca33841e38d3504063dfa1e3c3c71d7f34cc21d805719362d8e1fe8ebd0f9a1e7c1bd4b5f8e623a2c75e43c796be2d8c2218e0700ca33847a483c707b60f5469d8d2506e60efc75f8ff49e93381c0328ce10886015c64d810916be2d8c7f98d2506e60f741df8ff5080a100c7bc8eab1e9234e27fac10100aa110c240848709ca167469e85df1a713fce08084430032016c39887350f3a1d547dc8eff09013ee602b8c9b097613947dc4ff197d23d36008805719363fc469983fd1e9a3b3a7f8cbe90022015c64d81011c0e015403581fb1d9e34e47f7c7291fdb14443ce837c9fd7132408883d90032103424d87dd1fd31ce47cd4fe78af61e127f2c6cf0b713abe1ef8eae9fc7081c02f4f8f819e3e3c0654fdf9fbe0dea7dfc01f1f0a34e42ed8fbe9bcb0f6c6f24fe1878603bc0274fdf8f9e02ca7dccfb9029d3f7614786549fb708246e74fb583c63f3c7da4fd98ed20df27ebc485090218dc33686169f533ea43994fd58656033a7e9c2091bc7378c78a4fd18f6e1a327e7c0651f9b07ec0284fcb81663e6c7e4c7390fa53f1e78a8dc71b9d3f1620f83829f87042477b4f41803204240018f409d7b0ff475e4fc1833e13fc0bf4fbf9a6e0e5c40b4fbd813a106a0e3c1bf038d3cb621d8fad0986))) (q (q (ReplayFast.packedGroup 6 0x3a3e2be82091d1d41f638084b4a0f31acc2d350778f3e0ea2823c37306ea380a813c8410019403e37e8dd88a3718c428d47dd8e721f727fdc2ff06d93a6674c87ba9537018c54d4fe981de0152401c7bb1b96200a358c6b10c2d3eb62428481077e1ac434f84031d2d3e76073804e9eeb0f6483f4f618c2e3aac1bb901883bb15f40ee4f39803e010a779c7bb1dc7372c7ed45258032149275dcebb08d93b261dd800c9d4703ac7814015802a043402d4e5b9efa101c0424d39803e0e425f4c43b0212030a563c7271567372c75140f581ea05ea060c0f903f2013202cc109029e1d443a787411b96017c02c83a30002030208fc077023e032a54dc0f900992a5606d8ea69523093418c878695171ef43dd87bf0f3a1e9c3958be906f9204e1ea881294fb160c1e090190dba0efa53ac0191b961e9c7ba805c94df15ec0f782b30f06293e3909030946337c43d187210fde14440f6857b1bda40c42cd8259056219fc1874053878a07f40294a2d9dfa00647f487ae944b004c20686d50705280e21d80d70181280606d84c3086a3b8a4ffc4dd07c9204e3d38dcb0032204c02d8409208d25660088f608f9b004c1c24755835e00aa263c37b0f9e11a223cc7cd08e71e7c1bc42e380423e72169c0ef201d054e032839a814f13747fc402d82a603dc0a986370c72022c0ab80a7015a00b44a686ad0c5a17fc8148ec30886105c23982e305a6306408a8bbc88e713742638d8685c7028c31b862d05a60b8c00881150052361c39587bf20650b8e7fc8c6a85a728b451984211461054e080802d129a18e435686370d461ac404580a307861204221844905a6328c6a58c55099e042c4ac815302a21d543e0847300ad054e651847900ca2fc40a9805685a718e431685fb13fe280450182e30df22a3c844902714d60b4c54442e38bf60b6c16782e3144a2a647648aa504fa09b401c80b4944b42248138a7094072a5416d82e3155a422453e4a018c7218b42fd86f71402280c37d8a90940742248138a6f05a62a2a500c2db059e0b8c5009089204e29d2500ca9b1e721e045128ab3027e124c66749ff92b213842638cce92b318dc31685ff140627fc0e18421140125463aa87538f820f92016c6390c6e11ec016808a88f3328c1a08ce688e70f2c1f2438786e63bca0a9c13d012b00441e78e5a805b18b435886a30c6a1ab44a6847b08f211cc4a8816b005a028c25d8095096e13cc1cd83a107ba2b1c4ac8153070e15b20a9ca4f1a7230243a9815102a6041c06a8f0318d5293e1ee85d10ada14bc10a8c250972041c0a887539ff61d4a4acc33f00ae17442b6852f1aa5025631686b10d4618d43568639129a11ec23c863712a205ac0168095096e3d1c4ac89ef1f5a035452785751d8631fa7d6ca4f0aea35424acc33f12b13d1e153836a9c07026420c44b784fa09b405a409582d61ac431b86ad0c7211ec23c8951096e0254044402d82d632f40b58bcf005a0e6c1d084f307ba2b1c2b6852f0ba23362563c561096e380c563402d82d6028c25d8fad034e00b439587bf07ca178c2e883c919aa33647a38cb09f5b15d48258cd492b315d48258d5092a30194785494d8c721ab431b86350d461ac46aa907720f23eb423d908b184e253401c816b19b641f44fc89e5030a276a4a6c6ad0d46422c6138fad08f641e483b86b11aaa18e431b8635015a336c83e895912a206144a6508b9f5a41e435686a31b2a12ec0518ff980220f3c7fc80289f5b41e435886ad0d4618e431b908b184e028c7d68cdb20523654221844900220f3c6d88c85022a396a7d6c0a31aaa41f41e181011d8612040448c85088601b46d88fad021637243a7814d099a3652845d07920ee1ab435186350c5a381c01c908aa11f256c2158956a11b37e40ec508b8aea412c6da50798c7218dc83c508984820db2843c3c9210b137c1f25083899a0f9283bc6390c6e41dc83c508187aa204a83dc4bb206541e6080808aa0ef1ac435686a30c7218dc83b8e07184e028c6aa90790e4e372c83d907d19b605ac8148443089236546d88c85079e41fe08a8ef6a0fb03547618c84a0f7028c61390790e561efc3938dcb20f6365466d83c3184e00441e7805b1f360f940848db10976321422180ef090141ee0b59029088611246d88d61190941e60d3802ca0ef00dc70350758786041402a50738bc217746754a21822a0acc51050718796419626283e4955314bc10785bc954f094c1289064949f2aa45538553149d41be7998028a0db0df472883e4a0d70f3c02e4e59879e004472c805ca0d3094412b8088a0cf03f43558482a0cb03f41ae86ab061935866e48dcb07b23582831c5151db52aee262840d1575418629585bca0bf372c82ec3cf00bd416e00c83d500c12a7617382cf153941661de83af0b413f763108fdca0af20243fa48158f12205282ac3bd076a414e326864b0b714146008802aa09f0ee413c80251cd9413671f8dcea097412c2a885551585412e52d854f14ad41263de8d36a08f041c258504590320302821c3fd08d1410621a83cb0f093af621d80d71d79122600c83848907120c1d78488a07f13441f2503d8d82127281dc0e50d7902ae0558f54a0731f3c23747d388da1d243e9503786f61f3c235435f815a0d4c1ac835f1eee006c0388f54a06b0f14027425d816209740415033879e) (ReplayFast.packedGroup 6 0xbfc1b3511f84ae0944043511d89b2341a88dc43d14dd44662ea8cd8a22f03fc02640a9815201c40424a439ca23a6a113cdf10f3e1efc84340e981d2033a10ec227043a290a88ac10b2209444e7038cc6a22337c43d18721221f15ec0f681daa21b17642e48d1aa21710ec53751098bb2177468e51078baa179c6d94e65899a39aa3b4c3971cca1da41c8510581aa3a9a881c511220307cc2bd87210ebe062c11181daa1ff10ec87f50938a22210a7c8cec301ce0f0c2248d5521263e4287fc0d708d53fa61e18fe8a1fb112424347ef8fde166a24dc10b087a126a87dc07301ce0212066c0ef0892033287ccfd7077d43de1928366a1eb039c8604a0181b6130c5008e211d4d2e661e18b989f6711247d950f389b643c619f814ea1a70dcc1ce883aa1a30ebc1de85a6a19b0d641b2845ca1970f241e58bfaa1872f442e88bd2a1730f341e48cb2a16712fc26b8cd2a15b143c6f550858c9a0e5283cc39900853db61e08f6c974f0eac5d34a8b80262a2a833cb892105413e1e59049887a1cf2816c43b086a319a80dc43d0216030a187c25104a60c3a805c25704a6033a6cfc4cd09c6367a7afc4531ebd40161e58fce9f6b17ec305851c9f4b193c04e82869f4719347da4f81853a42627acc3c10d6603f472a46e78c6a1472208ce5121d105de0bb876c8137026c20843458dce0d127a0c3d920353bf61ea8f409b9b07946e64ebd845a402a743c2091f4928961e88a24945b0f545164e8387823e8a731c0191cc51ff61f087fc9ceb1bbc8594e5b87aa3bf2726c277209d01be127806e8e3b093c38e4ca7878a329a715c3251eb1355e2a190b88183019c060448987aa12223fdc4eb20cd151e2a387fa9aab0f0c8024d4785fa42b269ec7091c992fa604c8e3a87e3193c1f84ba7876e169a5d1c57d03bd2e861e09078973311241c34b899ca20df25b6c20921852d1e04b81349643137472940e5889203942424b0589be40ca573c37b1f8a40ca3e9c20903c1104604c84111cb51e367be84068ec302b474347479c5616e229dc4fb0ab614ea174c4e70901092e1e78fce831b06343b08b470496399c5d385e11711092e3b08b47049a092c06980f301fe039c0808b2116da2c145cc833b17d21d1c3c681e705d11d865c4818d0ec200445738dbd00ca2e9c028804d07862e64069824d01e603fc0738b2116da2c1426c868908761f4c5f44761879e0634127876100aa01341e1806717322c8438d8b798f7634da3b0c24f01a603cc08080e716422e643b08b04831b093c12681e316f22d1c0c68ae7002207ec5d390310e3e1db23aec0eb1d0506365bc8b4703c609341258dbd174e40c4288876d0eba06325bcc24b0406078c69e87210e6e373c5bc8d55001e00445738d4700be041c3b6875d0312069c0d88ba3072e010c0318b21021204445828fff174135560f18d3d0e421cdc4008d47879e2e2269ec24d1f0133ae00980288f9b0f243e64ca783fa014262cc1111ce92fd6264840d07a2126a157c2af0cb91fae1e7903e88bb34f41e787eb08ba381c6a3445d97ea1ef48688e8b08ba3af462c4bf587ca421486684d11a8d1fae7c48bf500ae0f3c0318ca709be0f9422e8c591f122fd40318ca70212015c1e780651d3233aa22ec0e71f122fd402b845d1a8e0f0c224804f00aa01940f18ceb205a355c8398d550fd61cc4101876b03b20ac47d8502d9f122fd41e1804f00ca33ac6a7c5d500ad34c61ee83be8fd73e14698445d9f122fd48658ca7079e11746aa8dbd1cce33ac0f182030fd61dac0ec82b11a6e1eec6e5805f020e04448168d4e8fd70f3c824445da196329c1e790490af60f3c3f5879d03da14447a4845d0f093e2602b90d3194e03cc7c450ef9fce1ef279dc3fd1e7543b60088eeaa1d701e400650e9879612fc1f250838796420a873c0111f35439621a846ca1c70efc74bc3751d2d3e7e0088f9f1d9d438633686b49f230f0c080807308923e447fe50df801e397a86ec0e700e6397a86dc5e100ad3f0e6e58fc2a19b329c07d90cca1a3434465350d98c621962698c80b1a61435e84a87268ef31d743bc47ff84021ffa091c44f024543560098f6e8ea737cc3a950d3a002015a6eec3cf1bba34da868c0f32195433e3cd87a51b961cb402e822300550b4e1e182d2a19b329c865cd3d1f130f3c8658ceb20e635541e28f8917ea43160d781e500224312865cf831aaa15ec28881ed1be21e8c3cd879f0fde1cf43df859b08660f9433f84bb08b2351c1e18484a1930f3c69b50c787b2016a862c02b1b9b1c9c6e587290ed63732861c1111f493d660ac8f468b830bdc7ac45bb8b820edc2dd50c180e603227b7c3d11edd0d1633290af068942fe6168115193d42f6333868ea177188c33385950d1942e60c985b10fbd154e30e8553216f0a6432a481f903e084a09bc09d026d402e14885550c421be480550b58652083a2d4c6310b5142ce30d85550ca942c6313825aa15f1e5c34650ad853a42ae31c8a44a1531c2c1548dd8a14f11ec27a50a581fa426a851c47b0d71428631c86b4a13f199c725509d8cca1b127aac3290b7d049609281271ea9407e41086c29c8f391c80f4fa587b63e9478a509b8d561212151c63305454266192836a85470a8c32f5097854618cc522509587aa29d2849c305090d42461008248a1170e541cc507f83da)) (q (ReplayFast.packedGroup 6 0x94c128833f1d6e27244e682cf08f626f24c7cb070c0209d4135827904a2263c1b78b5113222b3c32e80b5014a271c37c89c09323263c5a8827504d60dbc1288991138a263c13a826b06de2c1c1288a8d14e22d4412a825104ae003401789c314e2095412b800d079e003c19f8b27028e050402d8dcb0f76094486489e5020a2cda4e2c27504d6263c1b7830f09762c1c12889c5006200e41b988d110aa2cb40a089eb87920f9469287ba938b263c5a8827504d60dbc1288991931a0944300826b0cba1be44c8498f938a01ac4c749e784d609e405a49c5938a263c4f389eb16722c1c13a827904a204d40888a1c94e3094446949eb8072447a4f3c9c51672263c1878b0704ea09e412883f713d62cdc4f38af50262042c4458031143927ae5838a7101a6035c4f58af494e32ce4583827504aa09e41288257026a04447e5888b001e00324f5c27504f2094c12b81350191279e23b8a6a938b263c18784e5166e2c1c300826b0c2a09e4128840707fa2a4c46a8031159e02d405289c4806300c4736498f861e180430a825113ce2cdc20383fd131d279e12984e51f662ce4583827504f2094457a813102162582187c30f160e183c300827504d6094c4f38367164e381c59b84d913d61aec81a80e71daa2bd24f3c30f1c0e0c3c58386130c022cdc26c80ff206a2d0428f851113610c3e4f3830f14e12a8e135827904a2095c07f8a97816a020a544c1fd1ccd29c6300861501fe224e2039068861f2c1c26f89e7020a0f0c1878a6b1682224c22184850d5617745a8489395ea2c1c13a826b04aa09e41288257167204c408588930106003401780b494d71124805430f820a1acc0fe830e93cf2c1c26f89e693d7094c12889eb14d62a8c1628a9694d7094c12882cb05ba2a224f5c25304a22a3c54c82d1155d279e593827504d60d9c129825113ce2a3c54c82cf059a27c40248a7693cf094c12889e715120b6c16c89eb009229c24f3c251058a0b241638a6b0092279a574cacf0baa2ba28f1c085054202227b6c5171ed946368c68beaa3c318f430b51df9b06130c6c551dd8b922f3a8edcfcf198d41b6282906ca0c7145c83151d983d6076a8ebc07501112e8e0fc8a30812307ac5d1406f812201ba7e6c3c51f9903a603980e897470acc5d151d598fe0acc6a85199916a061445f511783f2445a871c1ed03153f660f791989daf3b5c05f4ae383f2091a358cfd91f551ab62bb81da8d371a6c356859d21c501c60388f768d3f1a7c35846058c9219342fc860515c5367e26c8d9e89b7136c6bd51bda37a015a8e9c40300ea02128e8c7310e661e7439591cf9e3a0df28e6c63b080e184428e40c381860e9c0ef51cb8a8612228e4c55113b5280e5b080ce9033042440c8a029ca3394474d51c79c2e0684143417580221e6c3d2879f1b961cb43df8174a38b02248e1cf2f0109470684b8086a37f01cc06f80cea37b117427184cb193d46ee054808904ae0a1a174c44301ee0ba2748c6851d2146e61de84869ddb141477651b7864209228dac68508e146ce03980df010546c61cb838ea30702b40239183007d39467289032a35f1e943968ecea35b1a5430b41759e0e0f3c819805b014612ec0ba47ff802241441e787ff00b9181e3038406a07b0f6c21e811520793e9e0218fa7008d451e2919146a357005c39d519d850e467412483270b7d46a620f908094eb0f541f08a74a34f425c2b6519d841646728d2c3d507c9468e32686490ae546862198f02a33f1e7c3df8b04a33b08341435163820e458a8b7c25122dd466e0a19032a3330acc81851978e123d8a122c35b04893dae3ce8f6aa32b11541df4d8f8bba171c2eb8d8ea3271444704519187b21cf28c4c7210ebe14448c44ae38a3e15c2570cae315c20a1a8c7c64b0b75448e0d39122a31b10d45f6518b8a6216ea8c4d10f2122062a8c3c0570bba11728c2c6490c961c5a8c1c01f0731460615880c8a2ff08040d38f108ff73bfc3fd517d8e661eac72d517b8faa36ec38a4f39872e3ce227dc4fb0c6a15d227dc5750ae613ec28f4175820e05d2848c1a7212145e60d08e1681e311240788484a1fb03ac87e430d88ea0c3286fc00521bd439626190e4a2ef0acc84642f186420bc43ea406f80de1eca8bac0f7090545ce31a851ea2e31fe4361516f853a0a1a8b6c5e71b6945ae1fe90391e2545a615981dca2cf03cc04145b78b6e15b28acc57b22b1459620c84b8a2c7102425c51618baa2f828aec43507963f9c8ae515f8bb23442102c2050afa3cc28aec7bd21d1456e28781e51bd5456683b8df0a2af1a2406c846ca2ab10f47f350ef887a43ba10ac7010429454e12b8251010545460cb81caa27b0ac47d94e0986fa166e704859aa22b0cf4660473f81aa44f439f9114a29f18ec203514d8a2207cc0d78deaa297172468a51498b922f8a8a3c2010b753d8634b86a31ec145167e78cee8cf319e415f5143821610f424e4ee189be0f2477051418a6e0e5289fc0d5227b0acc80d513b8f7a1e741bd87bf0e561eec3d383c9205e108c67551398f3a3c4a89bc3c91f9d44d60ff8d54a2670acc06a89e8878f110c1e35131878604042434fb181ce3ec2897c7c70fc6151a896c7bd1fef0fdc7fb512b8bb6172c6c75129a2021e8a881cdf122061e8a893c5c9192944962038086a24714446f55121864a) (ReplayFast.packedGroup 6 0xf0435384eb13822ce407b83c693833f3c59b8031098a0f948969174933b43144c2496384d609dc0e486130c02185413c839b0832258c28e865f20962cf45ba81af079244ec5298a5b084a0f924b1c26b04ee07240188963165a27044ce8cea92c709ac13b81c912c627046ef499d814626724e0c7290e4e1e743d3837d1dda1f324b1c26b04ee072413a8963041e080c5204985959e2ba42f485e715da261456a83c90062185413c839b08323f3c56d83c101ee1a9c2758e5515762b724cec25104ae459a4c2c26b04f209d413b83a315c1260e0d8915a80a703e402943a387be160c1d149818b060f0480c497b806225ce300861504a2095c0568083223e03dc203430b80c60f1470541738062094412b817315ca03cc6f7417984a609440fc830a82e700c44bb8b4100ce0f3c008897b0f361e943cf8dcb0e5a1efc02d802907ca041c05184bb02f205cc1b280fb12e525ee018837b07ee03cc8344977879e0044101805d0e661cac4bac1af20a1038e129825701c5258e4b18b2c92e72ea426b8b9286170d6418540e381c60322408c8110f750e8e13b8275155104fe5ae822e814b0e8c81b4031814a04fc4c88031161a09561e4801910161cc43998dcb0f3a1eac3dd8ae68063029410c827704ea083c09f825503ca2644135896f06ce080c4b98975009200c24bac21904ea09ac1b3827904a609444f4812d12ea0cec5408a7f059e27824bac25316b22bdc0848efd143202ec4e74973930e0cec5ac8a711b9d25be1e281fd103303fc02a4031916600c4533430d867620e212ac13f132202942f08b1d16ee29c4405413f814a095418681fd027e1784572413f814a04fc1358277043207240d7821904ee09d41078818861b095409f826b04ee029410c81c90c26180412881e512e626040c28985194e147a12ac13f04d609dc05282190392095418681af03ca25ca186c0a5027e095410c827504d60d9c13b81c903c625bc4ba81af04a609444bb8979058a0c324b7c1e3014a04fc12a821904ea09ac1b382770392180430a83c512de2c240d78deb12f614141a08f890baa2dbc2c185a10d4e279c203911e92df029409f825504d609dc10c81c904a609444b781af12ee0b144bc496f814a04fc12a821904ea09ac1b38277039206bc4bd4255843209d4135836704ee0724309860104a22b3456981f10676260c12a896f133a26f62cf851e933f0894419495f939e01244af499381da27a24c6cdc7221d25d62f08b68827f029410c806a827704fc0a1813b13e104fe4e5813f137925be1298251131a264c168899e92c706bc56a4819840625d2186c25304a228ec4ec804912f509564bd81851319029605289c1139a184c3008255138a258c18680651322206400780191cda2ddc28f909290330f3c6e5805b020e3e6c4b78b031032263e7f687bc92df094c12b80d10866113c39e857b17390c364b18dcb138a09541e7896f15b600441868ef692df09544e2898f01ce09544b7498f93d22c044b7c9e51595258e3dd89c504aa20644b0c0e713d120668648b0084ab271412a460f90321eec864425584ea09e405b812d144e04241e7860f0c020954129825104ae263c032882d12c62584006800f00b61cc454991170d7625bc5b24a939d160f3c26c80d708761e142c9846c931f04241e78a8d15b6136406b843b10321d3c3e4814d08d6028c4c74a8d82120f3c77b8a719b9629ae3dd8b04944f04245c98a2700ca3e1c5724a278c1e1804129825112c6258488b8b690d7625be168896e943b07e46aa49c5938a27ce0328e06938b09ac13c825104ae271240ccdcb1b9220624f4c27504f2094c12b80c916c2402a4e6c9c1014a07ec6de89e913990c367cd8107061927a64f28e6713d235540738b0093d32794733827504f2094c05b812d1aaa03fc5b28109056607ac50849e589b243247fc87bd01461e7477f911e939b0f3c6aa8adb21921ef43dd87411b96399c40c80e7159527261598a10861b094c12b8b01061a2e3a4e3cdcb0f7640fa4e0c0a513822c746de8acd002207ec1e283cf1aaa399c58c80e701fe2bc421d89c70e621e743c2837d0aee3d424e3c60f0c02017402d8201041204545918b1b0b0640741f08e9d0d6d27064e0826b04f2094412b824b163227160808a969387109c1f249c180ca163c30786010c2a381c88b8b19080e2c2435d83fd0d1226a24c7c3f7223d1f0e39087c307c90c3e1e08f84826303bc53540a582620dcc7368b07014a2ce418784bb001e3e6c6e586098f7640ca098cb2d014a0c3c3048acf09de185413c841d165a2ce4583827504a63ecc57a8131021610345138967112200c2304c0a516720c3c25d8b0704a6182459b8fb315ea042c21e8a248c13009c0528b39131e2c1c12890e90f7a3a2c3a08aa3164e036c87280b305a20fdc80d8ec315e902965838609159e029459b82531bba041c08490f515e918263048b2d13230dcc00f8e6c8c130f240528b37160e34dc3e2825304ae1ce43a488191df22bd4083830d889e0342052c30f04ea09ac272836f16a202944c7830f160e094c7d98af5061a2c9c19f80d5132204044f982d113d10c3613b827504d61824129825102060c348dd499184ee09d4135860904a211ec23a91ba814b09ac18784e516a209d41b7898f160e09e456780b5014a26445518b269323)))) (q (q (ReplayFast.packedGroup 6 0x2dc62580b3163a2f92059c0b3192e341469a8cf9003e3cf40318e8d078a0e5c5d48d20816f01cc0598c9701e600846878d05097e0f2c05b83af1e7a2f9400883e50f7a1efc3ce9010816f02cc64b80211a1e34141e58f1b020e02dc79e8be5138e267205bc0b3192e3c6c08380f316ea047c0108d0f1a0a12fc69a8cf909162d445aa83ab078a34847828be50ed2018c276851106e226c2059c0211a1e341425f848b027213c405b8c4b079610d407380b301b611745448d210af646445bc40b38042343c68284bf091604e427880b71896039c039895700d60cac05983f7010a00e44fb432b822234140108d0f097e0f2c21a8d3519f21f246e587b523222d2402f849d0aee348c10086bf07be16fa05bc1110272122c05b80d71ac204bc3a787c912d227540a790e5009203fc50a82df08b900860108c971cfe2f94682832b09371314782432b820e045469f40219a0a0f2c26680211896420c3dd87b5093610243df872b0f7a1e7469a8cf90fa6348c1ef81010656347440b852f17ca437c1ca432b9486420a010c4cd1a6a33e43e98d2307be04e4245875d1f661124075810706560c3c69081351e0a00845f283970bb234723e9cd431896341426683d70f863ecc158857d0fa5350e0858d5503c63a1a69fc75d189534d65678d049a630ef484a4d2d83da3c525a4cdcb079610d45a447978dea0b2c1a187972175205640a8e4a98770a7c85546938a2236d2348c6910be21a4a1a5c2b318750d1e322829103223742131c34b04c60d1a694c16f06cd04ce31081331fb934961a18e271fb9339e0f68a8c99cb1784651c5c919d1327e8418eaf1f3531560d781b117dd2b361e08acc98a317848954bf18bc2441a5f6c5e122192ea62f0910882ab05548904b8f827239925c2c4d921652c062738b0096ef07946ed417981f205e25bac0731fa928ee1e28a3a87eb112c1fa4b6b853239d21f5c09d07d52c4e0188b1296d303dc5c24aa987be2aa25b3c1031f592d961de8fd696bb13541fe843b206d2a365468056969304448c885ad00bd2c764e38f7496370f2c3dd90649613045421e84c50da92c062219028951b2d7458d8bf1163a2a34651806716922c6c5f88011079e12ec58e8a8d1946019c3cd87a50f3a372c3968eeb160203ec1b28b091a852d863d391a896bb2c6c5f88b1d151a328c03390330f7a1e745a4cf1316d12a3658d8bf116922a3462a4b499692328c26f80e720662d2465187bb1b962c6c5f880111e0a3e6c0838e8104912d2605b8b1b17e22dac5b383cf00222d2425d83e51e0a3fe43de87bb0f7e02343ce8dcb0e560dec02e802b063606a40d9873b0e3e0fa438e4b4996362fc400883cf01c22c740338eeb0f3a0dec1fb82d316912c6e58d8d2d00322d9412483cf16ba328c58287bb0496372c6a1805b13ce110c0838ea318a92c6e5b08b0504961ef46a1879d06fa2c6c703881700ca354c2ea8ce696df113c08380ca96cb2dbc6738b650f76372c1e78b5d18b2328a5b7c06504962da67038d4296cb420c5b0cca316bb39fc5a44b59820e3ff25a4c24b1a852cf624882489673006436783e1165b16fc2dc82010a4638e2591c6cf1e960f8478f4b1d99ce25dc02b4acf879e2b3a58dc50f0a223542576cf451eed1da600f8768866b1b5c1a9833484932c6c6a5824915da36f46a78ce49637015c2e482489633039c02642499a9a015c58c8d4b15da17646a488171a5237c43cd879f0bc2372c3df8ce51b9e01940e282010bba09248668b05193d2c6657683c516323cf464f4b1980ae2bb46de8ce50bce352440b8d29160a2bb46de881119c92c3628a8f6c9613135c22e4af78d4e43445664aed95da2bdc0338c9f17da2c246a581fb00ae399c0738d5518a23e1c69f4aed95da3392584c05715ee2c3464f806716112c3602b900117d92c262f08ce4960f1cac3cf8e7120a12bde5768ce51f9a2fb45768ce51a96015c2ee8af708b92c0e6e9905095ef37c43d1879b0f4a1e7c6e5872d0f7e2bdc0f6918896030f3c008805d2122414257bc05706ca327c1e78af58022016c8cd8f0695e3377c39487270e561e743d387bf06f640bc20f83e495db43145f64ae98e8e083a573c5b90e8e1b72570cf2315bb44e43984adb8682117235ec3b70b410e3e10486b080ef0f6c7f14021804201dc1c7809d0d7904863ae81211f650fae25183ea95ab258c0434217865e085a09fc203027e2002569c1d701892b3e26283e51936396a566c6a71ef52b2e868848495770f842de4aaf889e0dcc6984aa38f76372c4f3405989be016254bc1fd20e928666aa810114312a4e2748f0c9503112c22683bd07c21b3c80e85a50b721a8469a4a7f873220ea529cf13002246ba520c36d133528ee0fe86a92039289e081848494331a6c24244ff833e13fc29e49e782123be2102c1e504091b561ec840d0daa42024f2c2a90c5e1c3c32e49d98c8a13dc89746078bf2181a4e7c6150c02101a252c4431e9638f43cc449f894a127c1df49cd87821a9c80e49c181e601aa4cec011218d258e318865c91270c9c190867c82e7381c07986010c2a224a07bc17312c603da4c2c7a7091125ee1f08e9c92c700c41d1c0f31f0503de0b9897b0c26180413b826b039226144b1899d01ee0e8c28e83a10cbe412c59e43a387462d2207bc031079a17447e78b51166e) (q (ReplayFast.packedGroup 6 0x96431c863309060f1402681e3047a3f04235856d0bdd0d562fc8a44848f2d241aa8b2d075a0a840538ac900f23efc531803d14060eac1b0824716522b043278fa321150d865a4870f165a0eb415080a702da3efc531803d13b614cc019825904a2078c52285f906c22b4c2b683c3078a17be6f685f70a2217ba5a4c16d038213d2596c07b13d927f601183df22810e7e2b6839e93db013c120805493b713b403c807b13b514ce4f689fd0a66034c019804d02d207045934b29854245bc52f9179048d27f659482a11f7e27f2594c53301a6090c02649fda34e14cc0538ac11406091a299c2a1047a27f47df846b86a6029c1508a45212e02b42fc846b22de15b4299839a93fb034c27689fd075e2ca403c80ce965327f41d883ad075608f412080a700660a841288b29164e3efc52290971f4617f42b68ad31f82467487583890a7d2ca61e189fc941342ac24149fd8482034c02749ed81a613b403c89da93bb0a8485549dba182254e0ac80c88d270ec48dc40a7814e070670382411aa9029e797863d00f601e4319803309da029c0b48243048215d40de8b27019243020dec9db13f2060c4ee40a79e5e18f403d86330bf200cc27680a304a207041a9815906be0d9486081bd014e254a0dec1bd0ae9029e349824b1b46029c608469380ae35f406c8c688383282403d8f2f0c7a18cc31c85f9006613b415082510d260d540e080b48d2738ac7a390c104f60c9c026823d0aea013c0fd83b1164e0eac8ce89fd16521a4c4f64a0982da3cbc2fc82a104a202d40b681c106aa13d20e0c1c11f4d26b64db89ad092e25a2503d18715192816324864b0e2127f64fe86f30dca281a4feca090dee28124fac9f513fa11844fb4b27964e328462980d71a812c9e5938c3501b23312594c3291b1e4752593c0db01aa31ca064c32501912b2601a8a629587192c193916e95830c8c32681a322dd0326064812c94c705b405a4a03807237024d2c5050a9e298a235c0ad074100ce1508a450bfa425c7df8541140600cc23541cf8dc61172019c2a1148a17f484b8fbf0a82090c0e78033007a26945618549158126962a189a480670a840e780330a7a0dcc564446b88d614f41b9904b07122b267e090ea940701ec1508fbf212e01e412884ed1a8e29142fc8ac90d8e2b4c23540c994060322569c19f164d2b2613d8ac91b8607041b98541073e24342a1890e95930eec1d685a1009e0904531854f11da22fc49e82d519cd298e4568551127513b6150832115a62912235c46b14c613b45644b27834a43aa52cca59164e152c5604b2794ae29662a1855114b12c7643e887b08422202576c07900fe43ac813883d208e107c41f4ad38bf60aea52fc2a104a20a1c0cc819521d51b1e0cc86c6842f065c10b4a439e763dc47b7417580ae0f3c0ba8a5e942b326c84049ff948641c2023c0471e8a3b74576417582ea381a24dc111098610d436a417580ae05d41258ce282eb015c0ba8063190e126c22189ff19be0dcc1ee8b050f7a1dac6aa81e3142a13948398a8d13023c546744a1582020f0c1b983bf16522c9c4d88a19080a100c546812b194527fe2218c87160a1eec6e589e71df230f40838ea2893705d40318c870492044402b83cf160a327c3de87bb00021d043ce8dcb06f6017c1fb8f91187a10f4569904882eb2f5458e8c8701f6285466f8057079e0f0c24d83f706f61e7c0ba87bf02de05741f289ff098a117412483c708860f7483e449b96023e441248c3d022a126a58ec13900d529861ea9081167210241de8f4a942b285402b83c90702298407d8b1d07ca12ec4ff84c508ba09242218b01159a12946728a8c963b2f5489d805694c3015c1e48a5f9f9e338a50acbd5190e3b8402b49d580320f5459646598cb237ec31685a0938f03bc3fcc1fb1ccd1b661e7879b0f3e372c3d387bf1df2420424883e48d8f0654006431d8b661ba418e86550ff21b1a339c6730db102961fe80a51f9d26c61d8900c929b3f4440347d38fa63de435085170b451f4e2d285a70a2e14548d647c18f8234240d78c108f8306c40da8bda8f6b396c7878df08ed3416c314cdc703b1184674d8da08947128c7de460f8c22182c22a45f78a22143c66a447987fa11e423845ef98fe2d746d0455f8bf6182c28f4501801605fc308860b0a024652283c6110bfa101a276c54b14c11276088810918f511ae2aa85490a9e297a20dc55f1c190fc62d7846a871716ac3f8409f87e200341c5809f083511ae36185ef087f1fdc413432988ba0acc64042e99bfa0ca48db414d84f609b40e44015802a341205bc3cf0c1d008618291d6802f06d485640158496343c08083c305d23cf464b8b050f7a1eec3ce8dcb002e3be467c801506fa117454485111a41005e08381091a7d00561e7824b1a1e008468b83c305d23cf464b8b050f760f742218373077e15dc39e8dcb002a1f143ab87bd0f3a137c0808b53169e0dec1be83f70c520fe47c883f5090e312c05b810901aa10fc283805b00be053c0a685f7002e0a4c189878685d3092c6878e070042345c1e18443020235545a88b5517ca01ac1748e5507ee10141bd879b0f4a1e7c0ba87a70e5a1efc1808f072066109c8408cf906e60f7434d90e08657041c25d89ea816f2d445aa8d21129a3de2059c4d108d637cc3e09032804300846878d050796) (ReplayFast.packedGroup 6 0x15ec6f891931bda1e8c1688a4e89db13b45b48dbd06c113b62c783610c26180413a827912e600c4589854d07aa147c28881ed12c204b457d84ed0212015c0fc8a1688f31a2423c454d93222dc2276cafb221627145be44598f0a3cda1b0c36103c62ccc01880f70b1e14446f8879f079e1efc2bd83e51c120ea43798459002a07fc5538b3686c30d8427644fd8bba0052276cb331682184c300851f0a2207b41288a6d04a629cc018857b03da464c168817501f228c21b0c58f06c113764b7805682e7019c0b9446b96ee1c8439b8db888cf094412b8dee82670a3c09943839b8e41aa1b0c0f716650d5626e801486a7080c4c6880a86a30c6c046872484bf1dac7f38003017b02f4818424780220f3c39487a90f7a3c1c4e18382833f00448374033806637040cf40a7991e091c646403586ee0eec0de4033806a18f401982f905f6013402a802f075a097c053434d8cfa3a5a18cc27b039503a622780e884bf13f487541bd875a169c28f41b7864608ec1b7419981ae25bc649419583da30da053c96f0a3d01e6193870506dd00d603f803305f20bec15081b700f2067c0b48055075a06540538035033215c47e08354814f065401982f905f601541d6819f036e029c1218605063106561a6803305d60be417d8055075e03a40cf8169036e029c051819506b6090c032865b0a220d4a0cac03305f6097c0db82fd032a06f201ac037006a07220dec36113e906560cf8169054202d4150819f02d200cc0ca82f905f601541d7835106de1c3c053834d05d603a412f81b7006e412c0de85110bee035c63f434d80660bec12f81b705fa0d321a8c35109e90d4e8258cd51b1a31fc60f810901290d364fc8ab708ce2b1212fc1b704be268c12f803300f206dc0ca80a705f20bec1758169069a331c02a83af12a603a463a810914550d3612f8033036e0be40f68a7a84bf06dc0198079032a029c17c82fb05d601541d780e904bd0c660db8033069a090c8b78ad30add097e02681690146254c2888cc71afe31d408480951826019468581e5142506fe0f28d00833306dc0cc8dc1037d066631981b700660a84151865d037e0d443828037005e06642b741bf8c66192401982a104a20a8c32e835d06a202d48b781bf1f4d06de501819f80660be417d804c833300cc12f807905d60bf4128864d22de067c0cc8ec90cfa3a5c5694199877200320cac03305f241d2053c03305f20bf42d14035875a1b1a019c033054200d413d836702da05a4053819503322bb2053c2a12156029a0acc833044620ba06ec42b108d029e84b81b7014e0a84019803504f60d9c0b484ed13320a84019803504f60d9c0b4816d09da10ac4cb40a7836e0a84019803504f60d9c0b680a706d21b840ac816908d6119c31282d70bf220743a580dc856b0c6415a40dd8272037405c835312d111ae1508033006a09ec1b3816902da26d40db8033054200d413d836702d211aa0dbc2a1006600d413d836702d201fc4d482a1006600d413d836702c205b403f848302d2269c05382a1006600d413d836702c20564276807f08ca06dc5178aa101720b5c8608c4e836f029c23282a1006600d413d83690dc20d9c0ac84ed00fe186c2f785fd0a9a183416b8175036e02b45f5460d80fe239c5698a9e8bfb05a437084650c3642dc40387b7132a17e616b90bc8bdf2834526831901720b5c33388152179029e84b8033006a0a8413d836702d205840b6807f014e255a25bc879001910fe2d9902a814f029c4aa43578b2a10fc2f641a58aaa42da01ac1a5006601fc01a836d02da05a40b089551ec6423a053c42b12b500d60d2807b014e0d5c019803508c707fc0264035834a01ec0538357006600bc01a83ad1e150d5e03f9035212e00bc01a90471639029e1508251014e09fc73780b4848f130c25f8c8a834b029c19284ed01a6430403f81a5006605b41b6870d01a60d5c34983b107760a840538fbf009e00d40b6836d0e1e2b24017814d048d0d5e1508033034a05b41b6870d0e1e034c05384631f7e14cc1ab8a8d078612dc0278a03006e15d48258cd501aa31fa299c3c50b41118e01981a502da118c06982a1148a17f402a804d02fe0eb41aac35521d5118e019858f03fd0d5e1ab8a8d01b6036461b439f898a39aa1b0c36108c6119c55f4361956a119455c4357951a331c06a8c74834b277401981a506da2b0c84b871086ab00bc0354247a09615d459341cfa1b62a320d2c4ed1586029c192816906ae091c7b180ad01a6430403f81a50966411c1b081cf06aa0e7c2998e1f0c1a19b41ee84188a6726a4235c42b13710e7e1cf82d7132a10ac4cc439f88ca117462786f1017226620e7cf63132e26cc4db839f096a113470f89b505ae073a1cfc3dd073626821b0c3ab075e12d20d2c0d32182069412490350d7239a44cb82d7136906960d281c30bfe183435b8361132e269c4b489b50172119c16b8c4e86c30d5424989bb085626aa1aac96506a710ac4b641a5935a06944b8848f12cd091e069807f054228220d2c491092626ba053c2a106aa45ba01ac2a1148a43ac2fe817e80672cb41d680a7054200cc01a80b506a606941aa8a5e834b029c01982a1006a02d41b28f6306a609447df8a450bf245bc17181a5073d00ce1508a45165a0eb487582a113b63efc0538a03048e01ec299803300fe))) (q (q (ReplayFast.packedGroup 6 0xb7481390a710912bce1d6805103f2013c119883915de20b40a0882900f620d416282dd106e17044244aef875a013c063883705960b14424883515db1ae485580ef1c912b264248ac182021ae255fc6b319b61acc888820919ba0dcc65a83bb076642543cd8df094d7240442c842911f52866326827f0506192c7394965875a014417f804e8d3b079c45c469b8baa2afc2f082190d6600c41dd83b9075a0ddc1d98373143232d46bb869d08ba0db44b281f106762b2441c8f5d0d360124282890310ee0b9c6f64a1987921acc50c8ac114d62b247e78cca95a720d4162883695931acc10c80310baa2afc34e836d08ba179c1dd83b90766002419d883911ee012443b80d501b631e46d48da3019e3e3c6dd85330ab21012535c3c90bc2175435983bb076629aa560ca190792175455f85e10d6600c41dd83b312ca29ae66d8db71b4e34dc84a87ba92cb086435983bb075a1a742d2845d06da14140f88965117128662ea85e114d628646db4a6b9432178435983bb0766336c84a8a6a9433175455f86b300620eec1bb83b31eba14141be879f0f7e0eb41d983b9234a12ec50c4abf87760ecc55f46b395a6005435990c515811ace569801515922bbc2f0806315da0eec1d98af3184e1acc6db4af395de2b4c00a85e101ee2bcc564806315da2b4c00a90c518512bce56483bb075a0ddc1d98009212a2754829879b0d3a0df41bd850507ee14cc7a78f5d0cd6012470f808895df2bb4569801515920eec1d983731ac6365c0318c0d0d6706bc3594aed95a600542468ad3002a2b242ea806318192b4e0338ac89597092c6b64ac9875a382a53fc54114fd2b0e846875895830eb41b98f3d18012ae61b9802715712afe8298baa957b0dcc55cc39b10752ade41a818510852ad61b98398955f240c46f82c511e52a9e485841f085a2424823885a923f246448f8aa186ea0dcc218842510ba380c48b40dd81ba409a54fca9f1256108c4334a9f884210bc42f4a7b83c60eec1b6837314f6015c15881e306e6080c3b48d63067a2414548c6e5120529ee6768e8713aa340a539c065163129b61388e4294c7007c8d84a5f8f76372c527c20920b929362ee85d11a3d291e224830e945f135c8da4a2b88fe02042424417882e2abc20c4a17886a13042634a138bc60052506c79d048d194e32984e1157928261ec8f349407392484c426589ee1f943c782650fbd27d6335862d0dfa1ad24ddc6f31375277e191823b13b705a474a49c58ce21aea239ccbb0bc23352136cc8d09a2322a055c26d04de09ac139827101550ea623983a893870fb420346f185320a3c5234237846e1bc24ddc4610d2126e637a822d068526d62cf8ede860b0c1461d49b382c23a524d7c2a5047a0d9a4d6c313068526ae14e82f906cd26a60c881b89123110c242428d851a42c2427c891112a10a442749a78552258a4d0c1691ba926660468a90932f0a7417c8368932b392487b41a38b72068c2df44ff89fe14f41bb800c880b160c2dc4403880610147624993832a1a4a4c6c5dd178125ce275909a92e32b348318e8292db174400a49699db643e21c6c64f0c9a0e324b3c27104da04d240cc1f9103125961168dea8d3b0eec1d681fd0d3a169a357c637080d1a5634a86a11d2d1a7634e86af1d2d12360d7848c92c30f140738f9d12b71fe403549578cda3a124aac3c300a916d60c985b50fbd254e22190a48fff1e94396879b1b961ffa473ce8b0f0a404c2364879841207b47e348158db20924409c3e10f3634c4339474b80e63e3a397c5e70bb205d46de8a8c83e707cc0ba472580220f3c86744ab87de12ac22a46db8e0a1b6a378c2a5032e0722339c79b0f3e204c3df84bb234906561de8f971f6d005e0ca8017185607a40f386f1186d14de7999050832b065461843e9804614dc1c84195802e30ac0ca85e7186906566188195186e1c9461c801718560fa46178f65102e08045d6801112ea1cbc83543e98792065461b83c50e4a30e42c1801718562bbc00c867306f60df428285131e9e07f4616880b04061cc4399875b0ed6000c3d581db03b20fa41c2858113b23a4c09f4725802e30ac2ea8c30891b0044828872f1bc9065600b8c2b0bc230c200bc017175a36f40ca8017175a123461a81c500ca36f461b91110a9a08045718c2c891b30c400b8bad0bb236f461b4017802e30dc6188011091a41ac7f68730891b30c400b8c3715de2bcc28883cf00220df4837879b0f4a1e7c6e5872d0f7e016c8289033063602340c7829704d21d3408e857b091a464200bc72503f60f146188017186a00443a5906b0e621dac3ce8f1506fa3da461c474b8402082461c85831eca3d3c617850506fa19ce3cd86d90ce64252392c1eb0de325bc61646dd83f63552358c5050d611ace00990d7005519ce1f08c328c2b0aa4387896285f70c9c36e42af8c620aba15cc2fb1f01031e06382b88c2719cc71485a683bb079c0ee460d86fa38fc8354605838a3ce22fec1fd020a1acc56545ef874e12f482145a386ca2a4a12bc477080d05ce23a8406816b05cc5b484ed06c21804135861504f2094412b83c51c8a271405a912482f315e41ed87b882e705cc2b8805702f2163c30986010a3e14444c98afb03da0d840fc8b13138a03fc5be80d713bd05e60bc83608ae307bc2a6417386c205cc018454d8a22) (ReplayFast.packedGroup 6 0xa7446e82a710ce0a9455f828906da0b0c111818f03721d8c3be828c85830c9c33b82c105de1e021accdbb151a0b54478434f8dde252203cc16b055219240b0888d00f2224c1b58275064e3a5c7b1862f122a19841ac407982d60aa40b0888d07760ecc1a78ab50cc215742b18f630cba17ec1ac832700f21b6c2de82330de72364454889b030e22621acc8b1127e0614470434f911a24540b582a902c201e407f89ec82d72d4437a816b11a223dc55a86610ac622da17fc115002d05ae7b18b5082c31bd40b0823d02d61bcc47e416b82c21bd44f282af111a241455188fb02d623e4211885882c327940b08167055e00240b6808482c3279444683b906ea0ecc1b9816104fa09d4193832506420d341a7893711ea225c25a8633083a238449782d1167905864d2816113ca0aa41b482ff132e2ca20b0c35913ca0aa484b8b5502c22b525aac35913ca425c59449e593ca1bbc11e4b37832620ca43fc87f02ce05bc415487f8016001c004887f02c6409a4f2c6f5120208f459b88b4911b08f444689e4966f05bc4234b33885e21a21a6c3bb077209fc190834c952305bc1b749e58dd21b944a3488d847a22345488f63166e27945998912966f1b9411e4b338cc208f4372893d166e237a548c6e50dd624d2446c6f5152208f237ac337047a223437a8b331226158c55a4b338dea24f44898661115e3d8c0c288de855f002415789631c9e11de1ba847716652d265a78b488f030ee400480cf0f02032a0b5c16b10712d4e31b8375080d2d46446823c969f1bec376893691131bec4444b498dd62412551c37506e62a8a37ac6f504792d0631e851e966f06144574b338c62101a596c3770c5e147a594c23d0012020c044816d055e22d258ecee50ad90bf617e8df495ab002456a48bf8b2a22fa58cc185127927b61d689ec95eb230c577c6ef118126961d68aee8f0312a43c042cd934a0b32579c00706e641e48694aef80aa058c02848d9a33206040c188d895db002404341738c6e05ca560c42910a12afe45786ef11592a8e25084148a9f25042a7893894f7192c3358e9694070754478490383aa232a471c8cb0dde2332463c6f7120122e64888555114122de44f818511fd224e1dd83b90552224c1b548b5916a24cc3778934916b1bcc37b8946911b223448186ef1201223637c86f5128d222637c893290ef211c377884890eb1dac7ec48738566030a436c911084a242240cc85b08622442359c37506e6211c21884251052380c41f469d9546421a34dc5490a9622b22a6c62f0a390ae60cd853e854321142d7884a847b0dcc11e8d630542365434d823d054236541d6854d00aa03fc22e823d054236541b9869d00ca15340f782b88a9b078c2a6469d847a0a846ca83ad00a2078c34e854d83f2153422e469d847a0a846ca83731ac61a6e1a98014854308f43598cc10d3a3f34653869b0542005234ec23d0d3a0dcc0fd896f17162e346b183bb075a0ddc1d985a50b4e141431a8eb50d6e19ac4ea837d1b2e3b8c3cd469d8d6608f466083b90766002400a869d03fa012422e836d067621dc06a8c6f019e032c7c78dbb020e29ea34ec015047a1acc660896f08ba0db419d869c8d370eb4028804f1f9a3fea186c8d105a2238a166c8a90aaa24ea150c30d08b908f634d8015047a36f40fd82a106e60f3c40c8c01059a1e6c3d2879f1b961cb43df8af490331a6c00a823d1b7a07ec15082cd0032327c1dc83b30f361e943cf86731b961cb43df8c1d1df246940a18cea859b1a6c00a823d03f60eec1d68f5285430eec1d68f530d660dcc65a83b907661b643398cd2847b1a6c00a83ad103211740f583730d36005411e806505420ae61cd88ba85430a8422e823d0d3600541dd83b303c608d40248dbb0b7e0b3443882b911090b3655f81e30d36005411e823504820a846dd82cd08ba0dcc0a4813d0a9a27ac6bb42cd87660eec2df845d118e241415cc5b30a9a36da150c45d047a1a6c00a8abf0d660ee400482b9059a078c02480cf10ea0a8443b80d50a9a3212150c2c905960b14441887321563924150886d0282213243ac0090772033c1b988e310ea03540a4813d13d6318a166c3ad00aa0b3445b88e305be2b0447942cd875a0154166807b15de22344448aed116a0b1c16588c2916b22e416a8902911b280c0a088b905aa428c48142cd911a22e416688d0911b0b1c16288b491132224163888c95df216416388529407050c0a088fc8573117435983ad211208ec12180550572280c56082e894070eb402a845d1582280c0f588b69407117432088c303aa2332320c2d51166226445a8889031e425c03d88c10c82214a15cc3ad00aa0ae45018fe90d722b2617488b511be0b5446742e985d222dc17288f285d30b3416888c2847b1a6c00a86b3075a014402781f908ba08f40638aef106e20e415c8a03106a3f8416886b9109108f6359869b002a2afc1d6805103f211745798833009e20b41748837163220e411e882f031e2c7441a82d115912c7684b807b1a8e211c41488490c83190414c8b6b1332203a58cc141058a2c72174c82d0d661a6c00a8abf075a01440fc845d15e6013c174883902822c6458ec82900f620d2174c3ad00a207e46dd884b106611741dd83b3047a0c842df82e90faa16cc7f088491b521a246db4b19905a002c0038009028a)) (q (ReplayFast.packedGroup 6 0x2d410c822906d20c04418426781ba08f401a884b0dd242a442340dd806a002c00380090e1a1c2c06e415582aa124a10ac0350016001c004882f04ce085442582970e1a1c2c45f4297806a08f437488471c2a15a441d4267905e0eec1bb83b306e638c42de8e0d0ac220ea0d5c1ab19fe31446c641ab97e22fb468c41678a1e144468c41558916123c4a9883e806b00d40b340438fc216bc2a3403580860a8c0aa8035112e21220b3c15504cd05661ba863f080d055601a882f109201e43708043006a153414e889307760ee41d6800702b208a4191883113560be47df85a1116a210c1688a8d0c4620dc16b8667105621fc04081551366059c41e882d007e20a423f8461052e304c3458b950356266440e42d1875a37f4070804e8087212403c86e100861a6c2a08847106a04cc36680350a9a056419188351092224c1dd83b305860b4441b8dbb103d1b360218267806a20bc13388488d3700d457945658d3622ac2aa8940861b0c34557454f8b2a22ba249c493105913fe1dd8007076600241b981a309fe16e22a6c82f045a20e2021c035000e0dcc55e80430732158c250cab7105d08de706832c80830ddc5a04035806a212403c804107760eb411b85a10336128229ec37706ea09448f04237846e0eb407f804e846f224c0ff8236861b1e241864237875a0142020c0351126065c15281cb046e0c8c1d68007009e259447180d306ce010443f85690d6514ee324864b0e2512860cb88930e260cc410743499276218c2148926865b153c2a18549127505b6334803da2e23f7201ac3b3077600f42df82b9112621244258833108a01e43728e35104a1f944048d571086066c3898711108e186c2a486551fba0a6c41a882904a218f40b68035069a26aa0cdc5650a9900f601e832702d61b4c19687031092066c41c432d8c9600f413a837706ea0c9c0b586cd0c2e1b444248861106500f64248079007a1c1c38288d885730ddc1b982b8807b212403c88930776002c00383b3001220e44198225069200f40cd80c90e0616f442290270b62340c2668d14833720cc112831300f21b841dd837707660dcc423861b052a0cb42de819b0a7a15042b0855b0caa415c468432d852a186c03c86e1065a20dc16587970686210c3ca853b101221142a48654807b224c41c822506c201e4325837706ea001c36786cb0c2e218438184a90942211c416883f007a2af409e8041105601f4210883c8693224c4198839044a0d844248079069200f441d48619072089403c889307720eb4005800700121c6481380c90c62211423f883d0b6211846864349906620e4112831300f20ecc003889307760ee41d6800b001221841a48719204e03242de8845065a16c441b8d031a2a0b2c25f817501fa34321a4c0790dc20dcc38188470c360a541a48795101229fc32a48619126323c6458373159e322201ec64b000e00241b98399073621840e3803d09521284050486186e61c642b483988857247c215842f085a24ca215c8610856219a20fc91710be107c42e4917922e107c2138918922f2494216891692e712d4481c97312062494218892a92e72184433842510bd12d61dc837507660dcc20a8419013a12d24a9c37506e6027420e49378c4e186c46e49038852109c499441f8846107c43048e3875a013c4b289b291b3002c0038009117f1acc813488d80f222344a545978b2e22fc46145978b32165c49e48b78b6236ca449c893116e071455e48d18a8201e4370837706e6210c2b585950a7e16ac2f648b786e60ddc4498e0d108a22dc2a48543108e153442148b791260dcc1bb8e0d10920eb445b823100a122de42283bb076620cc2de85b11f9a0dc46d988b58b2a210a449c219105e212445a8267908e2dac2aa88051042099c55c81b884cf01e4370837706e6099c0c78191112620cc422884b0fe216ac81148b584322bcc44bcabd105e001c02185631086060c0c28831106a425c17c82f3107220dc14883110f2d224e1bb8373031e06444198dbf108921de03c86e11222239446982d1026506e614c81b88feb1fd43f9880910422dac4658e3512911e2616e82cb119d1e0614887810f2a1dec3c488f1037306e47118b6a8ef70a443bd47898522099c0c889b9059623ba3c0c8090eca2dac0dc819112811dee18882cb13710d5e2a080790dc20ddc1b987f10aae16ac48683570d851d8e18882cb068515361bb854c8deb0ef4730435f88ce0d7a1a6c32706991b6e25d8b48885710ac55046618bd2293232ec1e722d103f607e89728c5718ac12d44a589ca254a10bc239042d0fa61ef83e8842b0c9c10a40798cfe01e220dc3d516710d661d78a80869f0ec45b242c187822bda15ac0d716b90a9e27284a48303036c87940c986ee0dcc20d4079847a01e406488b482c323c448188c0819308f4377816b047a223403c834f064e058406488e3054e0dbc13782a5056a060432e42b586ee0dcc2a0869b0a7a25020c0c07902c2060411e42a780f2211c11e80790192238c446834f02d60eec1d6824115de169c2cc83590582280a064c07902d6032411d88468303009c0358876819301e40b5823d111a0d3c193816106de0a7446e82a5157e0a9c433836d058629b4004818115ea3fec176888111e2199c146877b0f120ad406488948cbb01e40b5823d111a0d3c193816106de) (ReplayFast.packedGroup 6 0xddc1b98e0d121e152432a88050fc2099c486863b0a39099e1b983771c1a243c6ab91511191095e42d842f122105561bb83730a8215ac6df82b9119216ac11285ec81bb00d411e86f911ee090c0b782a51c35011602289150e0601e40aa8912808b010c156804512261c246ec40458086032448785af097601e4372866503361c3c48688f70b2a188c2a183172046208c41387b70fee1a3434585eb05c20292021c4bb06e622840218911008a244c03c86e10e1e1c0c47b8915045a199418b80dd042a13fc48785af0a960fc48118d73234a209c3de87f70f3a37c42f640dd80862444022891300f21c3c47b8703122a0c5c33288a1045a0a4437080dd13721e444108e350d8623242d78357121d037645080451226010c48880790e1e23dc3818915062e037446982c3212d0376148862705ba38644dc4045808624440048d3d0e120abc8cb80868087228401a8651008a15d448680dd1226010c11e86f90dd223dc48a816f064e0bf411bc18511a5010e37086ff0aa6245410a88050086243a06ec90d0aaa0eec1d6867f00f22dac2ca85a1101e387406e870711ee06140c1877b11a622ec47282f31b75037648a821509fe243c2d78db2808b011401a823d00f21be4374891311ee245431a816f064e29ec13580b504320dba022c8a10ca21b8406e88f70e1a1c1c48989150c362dac3328805100e20843db8e35008a2322118c31f092e4272022c323006a08ec489800b000e0024022868d0b1e166445d8049046212dc31d9025120d08c61bb85190ae6083c2988212808b00d40b780070586276c022806a81bb1b8445082990aaa0ddc1ba822d016a037448986350dfe245418b8187101e38741a182370d2a185c34b82310082234a11bc3bb0766193482991a3174a16bc4874231858618d416282d911ca22ec2cf89c4830f195430f8173120d037619b82990ca20ddc1ba867f16d614ec3898807101e1df470e877b11ca19dc524853d0c76234c48382dd0c5500fe1ba863b04ad00f62a0837706e6180431a823704cd00d601e823d01ba00d441c803f0df2211c0aac62d14f609ac807403f807a08f406e88390dda212a01ec03f006a0ddc1ba86e10e121bfc29c81550a46061c14a803d04a218e411882f910960a8418b82d106860b0c13986950c2e198c36188251012124c36d427384e642aa17cc52306ee150428e832c85a31e444108795101214e418b8187052a055437086550be216bc3614231807a14e401a80dd071500f601f80350dfe212c0c381550a4614e401f80350dfe1b8418b82310a8a1a6c33488350542152401e4231830e05543708231106a0b4441288090a923f72168c539062e061c14a81550a4600fc01a86ff0dc20a8441b85490d863f7469285f5100a0b643f088310a52170459b42318a720c5c0c381550a4600fc01a87090dc220d414a8377058a34942a086e70659061e01f80350e12211a0aac03f006a1c240aa884682db094431c861682ab0b440aa88450c9a0be40b68539007e00d437f837706ea212c41a882f062e3af456982530ce2185c31a84a082db0be40b6864d007e00d437f83bb06ee0dd41d982b90ab616fc05a8699046220d44218187106108c629c80350b8208c4569817482db14e401f80350dfe1b8406e854d0a8a0ae434d884b106a16ac188816c87171534182854485f300fc01a86ff0a72193431c837706ea094430b86710ad2198c370837305f22014410884b087e1b0c1c5883288fb020403f884c85f300d4326863906ee0dd412886170d2e14e414a86e10caa187c702883c82ab00fc01a86ff02a90b4601f80350dfe15040aac215108900fe06e8839007e00d400580070012409c17c823d0d4e00fc01a856108fa20f41bb8375047a1a8c34b86bb106a0554162883704a6185c327864905a220fa0aac035007e1a5c35186ab02a9158601f803507720eb441584810c6e158411e86ab0d2e1a9c35d883505b605560aa8a8d21b602d235dc035007e1a5c351837706ea094430b864f0c92240c1dc83ad00f61dfa359c4b516a6107a01fc6bb00160024003902701ba20e41d68051009e00d437d823d230a1acc41a807b060a00fc55e46b381ba20e437d823d006a0eb4028804f06121b34359862d0f111b3601a83ad00a2013c184869b058a1b323c4c0dd107200d41bb837506c205d430b82c50ce220da35dc0dd107200d41d68051009e0c2410c8fcd11b2425c35c89f50c5a20d4370884b138a1aec18b88370cc61b4a36dc04110851b461bb8373087e1b0c46285ab0b5e1fc446d426380ae1b4413146d3858a1f6c02b86d1951a1e442e4901e8d9b015c2f08a8d01ee1a5234dc035106e17044cf461d856631022b4c317062223d22b2c889118e23f22b0c2f91081151e36d8b4f11f9151611588308a73037441c44938c3a151432a42f981ba1bec41c4155801600240039027006a0ee41bb8375076629ec30b884b1cf6055412442cd84e609fc1b340dd875a0374027417386ea05ca14bc63714f5037601a80dd06ea20f431b847d080d099e1bb83750aca0b3432682150c6a384a10ac37706e613fc29c40dd842a00d41bb800b06ea001c00480dd047a099c325866b064e0be481382970dee185c316884685f300d41338e01107e0c9c06e866b0c9608541bb8375052e185c31682d18842211a14bc03504d6))))) (q (q (q (ReplayFast.packedGroup 6 0xe6a0b6c64b0cd6010c576415d956a002a0aac8a7114a1244443414b9da6015a0a4c0ed1511038e13a834c81bb0ee41ba83b306e64592064c26f04f634a205cc2a5063226ba01bc037128d02662b28717047901fe2a788a880f7071c2ba4045806a2a440b5404386ee0dd40b6403d86ea453a01bc599118100ce30d8295129a1952005c03311ee010c485803507760ecc37d823d006e1c5448a8717062e002c11682250456228446488bb0192061c2e083050b72239446982170cd20744145888f0d860514723400b8086242c01988f70df608f401b87150e2e18b448a8317230a0ddc0058375000e002405a86950d32185c33186710d2e239436988d3007a098c16484b700f61aca01ec00b000e00240a4814b096e01ec42d40378066010c48588f70df608f48c283bb075a0ddc0058375000e002401b89130e3200f4022807f0b1e16840cd862f1142292430b829111ca198c16587630f261edc34689bb0d22189c483846511a6020425b407f8066010c48588f70df608f401b8719165a011401b803d0066010c48588f70df608f438c8913230a0ddc1ba8373121a165404c88a10522154403f80b9121e36fc46483130f2e23945248633046d02e648688a10aa200d41dd83b30a4615bc0c188bb046a23242de88b6813300dc4898595008a00f40198043121623dc37d823d0e32461401a80c9121e150c03f82391192355c2d887e10fe617b203fc37706ea0dcc6808d1919ea195c30b8acf0d96344a022c037007a00cc021890b11ee1bec11e8719230a0ddc1ba8219045a089445088c906623acc36486170c622a9c483403d8066010c48588f70df608f438c8913075a0eec05a822d1142066c48685a10b2a2da201bc03d016a086401b403d806623dc021890b0df608f437e8911230a0ddc1ba8a7b0d2a1a6431c803d11a603747ee880f1c3a0b140e787da806f010c485803311ee1bec11e86fd06ee0dcc13582770c0202d411682250456228446488bb1b7e072c4de856a8067010c48580350016001c0048033008a01fc1938701047a00dc129826b016a23941b783690bd205740b180e315f6223c05c84b680ff245402280330086242c01a86eb047a1c2c488815500fe09d44ed843110b501fe01989150086242c375823d0e1624441dd83b300fe026446485bf0b66088c10f88a11176072415c8305121e234c0c98fdd100a1f8441085290bea10fa04cc0330086242c375823d02aa1c2c04c4155875a0c0c180805480ff00cc48a80431216011403f8155030f0ddc1b985ab0b5e1fc448741558dd608f438583bb06ee0dd41d980990d32414c5a64099806a277c40c407f80662454021890b0dd608f438583b3008a0eec1bb88c90b7e16cc5a68d030d2a347c5f684fb057245cc2b54045806600d411d8241119222ec17881d511c900de3808a7b047a18b437b8910806700d4489807f006608ec0aa4033808a244c03c807f06ea0dcc01986cf082900ce48980790086242c03f83ad008a00cc46480370e0a24441b983771b7e243c2a483270c960eec1ba8211050209dc0cb841d0ae61b2c0d586170b42169c31e8186806f244c03c8705064e00d44ed88188067244c03c807f0e0a010c4858819008a244c03c807f0e0a244402183ad12160ee41b980a317d2026401b890708fe00cc45088b908c2234c111818f19de06140dc801320dd05564648079006a09041ad88bb03aa03766dd88e4808b244c03c807f0e0a010c0224037806a090c01b816900d501fe02183b9076612d4257890900fe243c48a890b091e00d41dd83b30b7216bc6c4842709be216c0b48cd080ff245448584b51212123c1dc83b3095e244c01a83bb075a011410a8557121a16842ca8d87084e137c42d8169199d0116436890a8087010c022891101ba055414a829b051e23dc42d88d300fe00cc4838099084224220aac911122a1ba411e81c9006a055447b824302de1c3415289130c36199432a8805100e20843db8e3511920c8c1b382c30d1a166445d89ab030f0bb443b415592222454374823d03920ddc1ba83370e26061c4028807101e1f843be8e1d02aa0b0c0e888e504a619c412b88d30c72185c13f87d484af07444728671058624541dd800b000e0ecc00482db05b212dc45d847b0b8226d42df88c9121a0ae42da890e83a30b1416388d3060a22ea0aac3170dd20d0c11588bb060a234c310825a81bb010c02289110392037437086ff0e0e244c47b861b052a1954403880f0efa38740e88155053e0aac469885b05ba0a320e8c035043208fc11c88bb11920b7c4d641c986ee0dcc2a085491c1a243a0aac043008a244406e870711ee00d41dd837707660dcc12b803702aa38340e8890f032e15242de88c9044a16c468d4155808600d412b8037008a244406e870711ee0a5437f89130c361b841bb83750a8219544078e1d02aa099c28b81c91492065c47288c9044a1d8a133c043008a244406e86ff12261c1c47b861b052a1b842a08655100e1df40aa80412042234a0aac9110c360a542a08655101a1fdc0aa4257808a244402180dd0e0e23dc14a86ff1226186c3708257120e099c2a08655101a1fdc1398155921a16540aa4273808a244402180dd0dfe244c30d870711ee0a5437085410caa201c3db837706ea18ec52488e50cce0b2c346858f008221da133c9130c36) (q (ReplayFast.packedGroup 6 0x1504003816b0dc200d400490b7100e1edc3458457010a0594277403f8012002c0cb8086807b001c021830c800f010c01e800b000e002401f81c9075a0eec021800700fa18ec2d0803d007e031c03c80c90e220c9c01a81cf0b2e038c121823b048a2a346dd8ac881c700d40b180ff006a0dcc4ed81e91c76240a03ec043000e00f4063807901921c44193864b006a0ee41d6837506e6101c242810302c601f40c18e970d96105448140c9818e01e401e8007008600d41dd83b9075a0dd432486310e0a038c2038485020603ac0b181831d5a3a5a063c03d000e010c06389470c620aa400585a90cbe00fc45785631632237a063c043007a24d41ba8373019224b470180c6819300f402184251269031e218886881030dd41b984ad082900fe1dc83ad010212140ac403d800e010c1ba83730c2a002c0cb803d02b200fc4a38869085224b4551841509ca223201fc0070c2a002c01e815908ae010c31f80e306e600d41cc839b007615040b7837500f21c1c2728415007e2524456892b0192208c41287b70fca031c2f98623127615644a085af032214a2063c0790e0e252433286e1053a0944063868f05863efa064c0790dc2032401a403f800e002c1ba8373007a056403c84e5082a00d41cd803b032e00fc099cac1114900fe30d80070c2a002c1ba8373007a056403c84e5082a1c1c37084570c7e09641288043006a0e641cd8027007615040cb816f05322dac402880d100e20843b387b7018e14142ac803f085211f443588650bf208c44d48857109e08641758ec6807f24a44d482291bd900f602180070c2a002c1b98035073600ec0cb815300f224dc3708707007a238442a889b11ba19940d28429100a235c41083eb0da20c7c445403d8086001c30a800b06e600d41cc839b004e00ec0a980790e0e150401e82e5007e086411d82411166230444c818f037100f603c86e1126e065c099894910ce19941468723103a1a34347859508ae00f449d413380f21b841b983990a8204ca01fc043000e18540058373006a0e6c01d8153032e05bc16182e705ca07a471d803f006a220402488c0807f0584214884d007e21420b0c8a510fa00fe0c2803f0691054e1b9803507320e6c01d8541032e18540b78375128e21a446f86f1085218844968aa308321054446894b04e209f424586e1063a233411d813305860d9a064ce350462232c44a823b025e26ac7f440c781c60a7444686e1006a0eec1dc8fa31d2e198c33e868b05d6165c1208d28814324b44a3842910d100de2ca8862800f00dc0038043008a03240508078808b065c0054037800e010c01a80090e0a01e401b823b0482233446180451ec6022417781d511e501160b480c6806f1c1403c892105520c9c01a8045134200da06ec0430193098c4a340c7864e0aa4382836a81431c1c215403790d210b449a400786e6002c1cc8173006a010c446870f0016065c12b8007006e01241084037832e22343878036800f05cc005803502de054c0cb80070646002404381d11d49001e021888d02e61c3c005803502de054c035803b04ae15043708007009221bc442888310e208dc12d4007808605cc0058035047205bc0a9806b007615040cb83ad00aa001c27781d1111a08f424583bb076616fc01a870f02de0ddc1b980c9151a14fc115836704e20a2414e80dd018e06f417481610c32087c4704007875a015444683bb076616fc01a8b69032e1c3c0b7837706ea0dcc272810501de3b1c20a82cd01922a3429f822b000e0c841a682e90c7a237c32088ce800f002400380a11bfa45bc174885511aa108c46b4037806e098c2cc88bd085e214a131cb331241096e3fa85b30bd9095e00581970012034c042423d84fa0c9406e423982e600d4021800b032e05bc1dd83ad001216842d385170482038c4d58086830f066c0054173801600d40c3817284232204426842f10f505ce0b9842a83d309c475c417380860024043864907760ee412886331d2e19f4175817283a300247084173801247020b4c035001205a40b1808482db08b41a340998ac6002a021c16d02e608e402185470479010e0b9816d001600d40cd803900861a9c359404382e605b411c8099001600d40cd803b03d2010c0e89097039e1bca0f4c23902e64614021800b006a0ddc1ba83090d521a6413a8277016a2da410c8211041e00ec0f48ecc847308e4021803502c6002c01d824300d508e601a804302c60c0c11c821906da1c2c0b9816d001601ac01a803912e508e60218303006a058c05a815306da0b3434a80490471054e01a800b06e6054a129cbbd182602dc5e7423983a2351c379423790de088c438418384d602d410c83668087002c0048183032e08dc324808300861a5c7b1423782e6002c0cb816d12e5060e005803506e6060c0b9816d0d65073e024803482e700240e7800b032e05cc04241cf839e18e423d803502ca0c1c0b6837506e613bc11b841904e2291211bc3b9076612e418390ab01ce39220e7c1cf08f6002c0cb800916a6021a115c03506e60e641cd803b0ad9087e18e88c4842f00e4041421586024222108c035075a01ac07c805483a30ddc8b941cf801600240e4c197010505b6005837302da0a5c13c826b1c76065c80789cf08ea240a0cdc3730735065e01a818786e6060a0b6c00b006a0dcc0b681838072) (ReplayFast.packedGroup 6 0x92c6aa8caa81031784658407f8baa32ca03ec5c9196101e6127871a808b04ec0a28141027a26fa021c1011aaa112401e40418af637c43d1879b0e421cf405e871a807b01cc7d880cb16ea04d44b380971efa0984041403b9f760bd40784037800e03ac22480731f1e2dd43ae8e0707863ebc24284a702be3b2a01ac4351de100ce0d781b51a21002e0fb81f28013044482e4007800e00d40c3803b0015001e0228007008605ac0048715006e057403c8657075a0eec01985a10a760dd41b98b691d2e1b2c20a803d083d00fe25f89ea807b0ddc021800702d6057403c865706ea002438a8a49006e0eb41dd80330b4214ec1dc83b3080e28ac5b3803d1519002601b815d0086001c0b580790cae0eb41dd80330b420dd41d9837309761c0c00483f7080e1394275800b0aba16e43d88e5306e60102004c0450086001c0b580790e0601f40ae83bb00660ecc004885b10d221ac431885d0aba199431283f90b7201fc43240098086001c0b580790e0612ec03e8009006e05742a083ad077600cc2d086e107660dcc0408921007e23e44918665062e002c2ae85b9123a16bc1f889eb1ae90206211808e80fb00241b9888700fa128c45280811146002c0cb842310a10206021800702d601e403e8703116222bc01988a90c46227c01b804508ee21444378293028e0b841a2407d808622bc01988a90c4600244438007113e00dc0ae816b00f2195c1d683bb0b421b841dc837706ea002c38a855d14920204455889d114a191427b824d0cce0b2c54690bb10361e3c1f388a3144e101a004c03702ba010c003816b00f2195c1d683bb0066168429d83b906ee0dd41d98373020e002403e87151492026420a809d014222bc44e815511460b2c5ce840716ce2a3204ec09d00fa001c47e8045084e2162050c07d00120574021800702d601e432b83ad07720dd4050803f1d52101a050c291013a024c04c83770086001c0b5815d00f2195c1ba807d0e2a2924005855d006e14ec37080b51d2e198c050824d01920b2c06387630c4642ba063c3150066010c003816b0dc224c4063893881930c54021800702d61b844a18935018f05141a340a1862a024c1d683bb0066010c2d0800702d61b8447588ef028a12445cd8346813b0574021800702d601e41ba8373013210541bb865700fa1c54524803311f624b4452892711d208b418a82910f2d0266003804302d601f438a810702ba01e432b853b07720dd41d9837309621b2c20c82791d2d01f6004803702ba010c003816b00f2195c2a083ad077600cc2d0853b0dc20dd41b98703001615740cb819b16d2009c74b80990cc60c7c03e8415091613943628407104a228c01f88f9123a1d9414889a880fb010c003816b00f21c0c0ae809d001615740cb819b004e026418f85410dc223ec452892900fa217a04ec043000e05ac03c870307720ecc0838409097212ec01b815d075a0eec01985a106e6002c0cd855d032e009c2dc8099092e35bc6d78d870b66405c8d2409982ba1504021800702d61b8448288b1128a21ac18a807d845a06440a0866e801301f4004808f8086001c0b580790e0612ec01b83ad077600cc2d0837506e60ff4047841509ca35a46bf8a152349023e1ff83f907fa00dc03c815d0a8200cc021800702d61b844968927125e190c332800b0d16157440d89290b5e0992004c07d07ee041c01b815d0086001c0b580790cae0eb41dd80330b4214ec37083b906ee0dd4004837300161c5423f855d149203441fe8b93172231d474b86cb082a366c47d88a51252044c085811702d901f61fe83e707ee041c01b815d0086001c0b580790cae0eb41dd80330b4214ec1d9807d0e06002c2ae81970b722da474b866308460ffc428886510d6218c03fc5af031a276203ec409006e010c1d683bb006616841dc83b306e611fc2588d69081a366a01bc045006a00cc021859706ea0dcc0ae800702d601e401b84190cae14ec13c8e97082a1b2c1d9800b033602747448407009202a201bc07d006e00cc003859511fd00de03e807f0086001c0b5815d00f2195c019837706ea00dc18b83110b2a24fc52488ec80ff00cc021807e806f00cc03e8037045a0574021800702d601e432b85410a7600cc37083bb06ea0ecc1b980b51d2e198c2ca8927084e108c005893112360de42ae8703080e1e7c49c85b9127e13943df83f10f620f9203ec0330086144449e40798066010c003816b00161c64389819715460d2403c859502ba00cc2b6852300fa002c021800702d61c643898aa3032e2a7c7908488810f0f248d28c9b070901f60058043000e05ac38c87131546065c25d83ad077600cc2d083731abe40cc3de879d153e0dea03cc043000e05ac389800b0e322a8c0cb80a0808332f46c38a2d1abd00ce1bb80330c760dd40208a4902ba1504021800702d60dcc00581970736159c2b18559004e1c645518079010e01f409988ac810f001c535407d845a1e0203cc043014101060ae8043000e05ac04c8712807f08b447c40338086001c0b5853b02ba0ddc1ba800b0ace158c2ac87190e26065c5518647007e18f429e8a490cc61b2c06e8033120222b4433892b11e22504148808f049a1dec18881910a4100ce020858f02ba010c00585670a82001c0b586e100f2227c44e82cb006501e630d80410b1e010c005819702ba))) (q (q (ReplayFast.packedGroup 6 0x9862ce899284bf07b412f425980ca096212dc1e504063ca212cc1f901da013212bc41b1b3509462f08d08849f14441b8839d1345093605e8a8c8373039c0398b750371090e1cd824282873fc40a1819e848b0dec6ef8b610e4d090e3df872b00263d9c3de87bb0f3a1e9c1be8eed070908e61f081cf0471090626f8ef3234908ae1158d9c847b0cec56d423987c2414c6f4818e846f17a46d1423181b6035c5d8422da1f62774761422b820e04247ff8c76800f001c4b44229800e255a111c007238d027e003809e843f001c3634211800e3e4a0f9c007093d0776003898083ab001c58641d1800e29f20e7c0070cd907260039018837b001c70b41b9800e3eba0d2c0071bcd065e0038de0831f001c1df400d800e00320b6c6cf09dd05ae5c28cca82b31dac32e81dd227a005a09dc1eb1e2904ce00c809c8193148c3f640819d3642b43cd854b130901fe81c837880fb080c0b140318062381c0b58031019201f41258fcd198e37c40b6813a80fb00c4064807f196600c47e6807c80ff445c7e6807f0b9215c4652407f951a33640408132806301fc0328031178a05640cb86dd031d065e03f806500622f44018807f00ca05642e486dd179d0566018807f00ca2f140ac819717a225bc0c7c18f179d066e2ec8bcc832f25bc8ee415980fe01940188bc9178a2f0c0ac8bcf0b922f442bd83cf0bba2f4c3f587bd0f763f9c8208dcb0f4e10cc5e58ef921020f843679162831f37c40b6818e82b301fc0328031178a065c0ac8bd0832f0f140fd8f4f0a0a0df4409818f8db22f2a0acc07f00ca00c45e28fdb010308242be87310ed6476203fc0c900fe32240408a97192621e40c78c94810301fc64480c90102324c03f8c89079203241e185c9192a177400a8d55009205648d284bb159e323c2218191854e12020acc7bd0f763f9c6e587a71df2420408384950f32323a040c08102e9054e2e885a70d4e0052040c00700320f0c0f5809d192a26042c18c8f0db20df42828f4f0dbe012400a84cb13d6469408381150f7a401c00b407f819201fc54b8255010101fe064815300fe3264040800703ce080c4c08cad02b2058e15986291efd01fe03f81538192054c0b1913482cb045426589ea82c7001c2c18981079217a4101880b03ca1cc46e581650ed61e743dd850503b20dec1f286df07ee12ec8de82d306950566021801682a7032c0a9880b0e621e743b581e70406006404e91d90aee0df42f485050dbe3372064c0c902b232240b1896f1926063e6f8816d0db2323a0b6c8131be1058e4b7816282b303244b7816c819303240ac818f192632241e4912703221eec6e587a71df2373c24481070402148c87a8dbb0b75063e00383c5191200640c785831f26029c4f591a5010e041c3dd85231b96373c87a8ffd040236ec80a418f99120f240c7819184da0f920c7cc951de63222064c0c902db05b42f081851961051608391a0819305640a28007078a3e4c0648c99195a32ac87487bd0f761dac6e580e700e6080c0f3905d020e46040ec40c9800e0f147c980c90b060f3c0c790e91cd60f920c7c7bb1b96425477c83b516b105160a2818500fd061e3de876b1bb506164058dcb0f761faa0c1c5e708e505766b087ba82b3057400b8159191232340ba83c9087603640b48c8f02de00540b98a6f192505ce2c1841a82df1a1426b8ebb206505b62f08cc682b305640b5c3cf1f9e32aa0acc15915ba202a0b4c115007d056600b8159193905966f5837d044641320b1cc950b92324a0aec01702ba42e46448c95191a15f47ed843b1fe5057685c815d1966326465581618cba15f421d877282bb054c0acc1e70566055610186291015054e2ea8ca4828b175466441419dae40c209ec67b057d02ce1fe80b2823b173464841178ae220546f8407980261eec03c802b8f7600ac3d386450f9903265678cc2811b19348c7403180620234049ca0d1be100c608b808d006204740494031822e032404680130792047409e8d5502820f9425d8b1f078600c40808e07046a051c241802d0289051e1fb8a0d06f5051624089b11dde418476d41418f7a1efc3ce80030e5601b40808e5e827b004c66c80a11aa9047636e80c8817b07ac04e409399aa17dc05e837c8057004c1e487bd0f761efc6e587a70e56373c77c87cd205e00ac0c9831b012606cc13487870e9a1f9c29484f90f0a410421d811c822f023406483c9022e476c89b81fb078a3d3c282837d102604ee36c8cc2822f023408b91370119045e6648013022e0274583873282673f6c66c41179fb63322089c0131b961e9c83591470f99040e08384331ff903c622190088193032401380e380d6381a06ecddf0e4e1e9c39587bf0e521e741e483e523520dea065c5e12231032604683c91f9e0f245788c8c818f32542f38cd6817b3bd47c640a183c6027204ccd3321d102360468959195d023e0fc8244811b023c6588b0f161614446f887a30f361c846e583cf002214dc0cf805b00ba06a40d9808d06361cec3c581ed0af640c42b88041213e3822047c007011e02642a085ab04322c3c585858f078a160c0fd85a50a0a067c1e7801106fa14dc3cd879f035206cc6e587bf00b6017481983510fe617b426b84cb19562604656408f99661724658809903f6023a04ec20907063c5204cd0c51911025e2ff8454811f) (ReplayFast.packedGroup 6 0x17745f18f41002a2f74272826a8187042415980d501850206273826a807f0e0401f808702d200c201fc1170052040454b80370ff235540f18e7f0102037409985ab0b9a00fa099c08112b2346c6228b0903ba3442040c13301022f7a099c5e70baa2eec6108b0903ba305a08bc117026600a408083810a82021c73f858f01ee1fe412191a50976050c1aa4117826600a41c08541010e39fc121811682871a9c5028970826700a46aa81e3026600a408083810a82021c73f8a97006e163c07b87f902862b445f18baf12e2077400a816517b9050e0148101070215040438e7f0b1e03dc0a18aeb12e217a461441438052077408083810a82021c73f85e90b1e03dc40891a5098a2b7c4b88c1c822f045c8d2402b836a2c0a014c143226e071401485d90b9a369474d86d91026366a014c02b00ca445c0a19137005236842b88d40838b050c89b8257028644dc01481c482d3143c1324143870200ac1e28f3d010e00c46de91370032327c2e685e71d36341c4098d0c82270e644d1402b870205a404385d9049e0e040b48087006200ac1e48c13151617342f190831b4a369c6cd86cf07922a2c8d280130286044c3938f1c849f0e040b48087006200ac1e48d370f7a1e740388381010e00c41e48d37151609e400c8c9f183105a6015802907020e7489b824f02d2095e2f385d91a15093e89b802b00520e046d0825700ce093a12bc029226e00ac0e2c2511b4105a603383710a1e268a038c50b1e3100ae4b783c500520e041ce8019005600c40438961193e1734038816903f6071460a8c7723a2279a0e2d01d1e9e141431a8173181e31c40848ff082e705cc05e86b682d301ac0e687c112f901c600c85cd193e0f141e48d37016e2a2c13d8bb1177208c42c183e102e6063c5e0843302dd00ae1e2802901e6391473381e300e200ac0b48959030b260c5ed41698032342460880799b9a377a038c03f0b9a25640c2403f826630848628d1a8057160c1e28e4500560f840b990950e4e1eec8d284d7002a179c6ef8c22805703cc73381e30102160c07983c51c8a04e401591a521d2344408b8c16805716ac3dd8079038900a61c08541010e00a479e83c507620eac0318071005603cc05690950f76469425d905302f60d7c3f58d0b0bd22b3c12b8da680530e042a08087005200ac72283b1075603cc033803f00260f2484a87270f361eec72f91a500da12ec00190ec807f0e042a0808700e200a40158e4507620eac03380f31f06304c84a803f0f7630648d2841b09ae309a01fc0f3206a05a401f8bbd048b041c0398e5c805344dc01441c59b96425477c83b507c2041c781880b17ba05a45d741178e4a0912014c02904aa2f6a014c1170052090c8d281c50e4a0dec5b0872704f9090e1e48381048500a64b7802b0b060f1400c83810a82021c07983e102e602f4409909506f60df439383f70a0a00a429980a31c3e022a08bd137022d09f66ef81c5959e341a08bc0711826431468540c987c202f411c86b70a563f92038c02b0702150404380f30792163c08b8f3d015a018c1d583b100e2445c0e290531e023b9c1af8005001e141c0bd8f7d0106147c25d909707ca15b406487ba80e30e042a08087022e3cf41d883ab00c602b4079846700560f2484a87bb07ca17842ee84bb20a6275400a817b064e0d8c795835d00e2071a123c3af07561b5c09384b8822f0e042a080870056091c0339117022d091e89b824684bf048c5d74247848e17845ed424780320e042a08087079217845678d070246310c12f8246817b0f8413e409d889a063a015c3810a82021c04e80bd00563cf41e2827384963692015c0bd013a00ac1448c24817b02741c08541010e03cc1398f8300ce445c05e8a8c851f07147808ee7000a00742838f7d010614fc28f91a6817b006405e427387021504043828f01e6018c13982131fb608243988dcb129e0f4c3dd845b23490a3e04e802b051d09ce04e83810a82021c1488f3d078a09ca148c09d00560a24609428f8512458204ec09d0702150404380f300ce445c2e4802b051a02b40e28ee70c0e0d7c0bd832b02e10a362b88bf284eb3ec45ba8f2c813b0e042a08087005617242f08be31e7a0eac1d78df10db219cc68a402b87021504043809d04ea019c88b85c9051603cc0338139079206346f8802b0f3a469425d90ec851715c46a24275813a17241e48fcf04e9027604e828b00260e042a0808701e61754146806701420132146c3c91f9e342a145c09d07923f3c6d242898702150404380f30ff2399c0f1809d026606165f18185182902761c08541010e03cc73381e30ff204e4144801301390a260c690c51a1a00ac3f5421b84362a0a142c4f506da098c4cd427d889a162c0c7427b89b200644f58c9f020e3b845df8fff183509e626c89eb020e3ffc12942758bc23432139c5d51a1509c6142827f025a39f212dc25b101509b63a0876b018509ae1f084431cf60f0c0e4858b0202100c4d8404589e6098c8448a23154a00e4022426980ca013a120d0ef2105002e0f190750015089e11380308327006464f8c1909be110c4f5810702123ff45de4087810e090401840878062006426f89eb234a021c084810d0f7a1eec132879d1b960dec6e783f903261f7c3f1871d0e35099e1b68263154909965c4908684c708f400a833f02e9)) (q (ReplayFast.packedGroup 6 0xc6de8ced09ba35646548d5b0986044406d8a950ea23a2c6ac8f3b1ab5011618580311b7a0f142c780f700b2000c2c1804503fa41d47a7901d0a2e145411c829c808b0c2c0188dbd00b20a4c13d81dd008a030c154824881870774018800305562c143de87410ed6030c01b8c5c855700c4154c111040629c482e42a59b96080c82e404583ba36f41858031000633c426f90670a0a381c08080371aaa0574097804484f700c41e2858f01ee000c2c182a5053a0f840cb80bd20a6063c15f844b02ca38cc29980c90d4218e41b684df04c613d45478a9904f617a4167845c853b092c5828eaf05390a961258cee853b33bc6b2800984060022142c0db09b2029202fd05f0f7501664b78dbd0616000c149805900ae33b46ae8ca9067606c4101822f0eee1dd43a0876b1b96030c0ec81db18b60ac41d2805f020e43d202cc0031b7a0a141858031053a33cc6958c5f067603541018058853b0a740ee85e702ea33c410f8c3e853b179c67780b7187d0a4e0f581e502e90a161858dbd0b060f140cb803100060e6401b80e709de2e3c4fb82851ace036c69542858e5e036c2f38cee84f70a141b68263009227c210fc0d51ac22c6a0e9c4df1ca10036006845507de27f20e5c1f12159053606c814c810f03640434155836a02220a6c43b0165024e2c183e106b2063a044c1eb215901e610f81ca80df3c5c10087688007000c0fd80791aaa01ba03cc089000636f44b083c5000607ec80e8f4f0c6a086405a85830a2a08e42828fdf00f102261d1800280f33be414b8029052632e2009c4cf21e1000e01483810b0601e40378093054a0f144b78003002633f41f081970112063c645814b01bf10cc5b1401380520a940018bd9002601e4049858307a210d486a84bd081a28943d687af020e1f6439c84991eae1afc62089d5076a3ff2001c079054a024c037838101be02240148583078a065c4b7814b000502261e2858307c2063c2259053017a25bc0798e4d1c6614cc06486390c6e18b41cd808b011215ac2ba814d03a5037e15280df12c225bc152827a81bf00a403c896f00ae0f14152806f0702160c70581e704f6037c158815481bf01cc07990f51f62055c1da845308a2415472680df1efa09bc30b852b04f109ee0148057053a09ea05dc0bb03b10a9603c80930052160c15283c512de3cf402b8c8b01b613541fe8fa9206e33f421983e1031d0a9603c806f0b060f144b78f3d054a039c10889e91cce00f4229845120aa38cc29986af04590a9603c83c51e7a25bc04980290b06052c152800387c2063c219802900ae0aa41558af915fa000a155cb5f13cd0aa60148b151622000a152c02900f20f1479e896f0296024c152801914850a9663382b519710a86473875082cb02f47198f4e80f30f04014858300f2072467e82a102ca2f64792803b19150a8601480790b060f040e48cfd003231047ab87310e661d043d582a121aa2f62150ce7f19162a5c89f805680f30f0403c8211053f00ec02141659cfe010a03cc583078205940e4802900f209ee8628c0480f3059413d8078853b01e414dc1e500f905960148e7f152e015c0b282971df21cd43ec81e704b6080c1d3816317ea005a0b2c029152e015c2c183c1039239fc6338cb903e20594149429983fa2e8203cc019005201e45da429782220bfa13dc01904f50a560918c4081bf01cc06f8f76812700a467d829500520f1479e8cb700320f544b7805710021cc439987410ed61eac0498c650422396c6bd4295a18a300a13dd17d1ead05ce1af817080df01bc1d1838104f60e740378029078a25bc0fd89611e9e4074282863502e604bc14a8cb9002e015c7078a20852b3f7c149c01900523e6c4f38c6684f736f4037c06f005233fc13d895917b109ee014806f19fe006401483c51e7a322c74d879b1b963e6c4f38cfd04223102037c02900de35f413d802900de0a4c6be406f8b0600a44c183fd06f61e6c3d38e5b14ea3612001c1f100320f54400820304b61cc4399857f0b02000c3b5879d0f5607641bd9081056610041fd806e84f7015c0f8827a852700a451d85e51b050a467da8288801b115428083f300190a2630784550bfe147203ac07500e6115213ec073001909ee0d8801907aa200439887330eb61eac8e5818a84f32ba42de4097839e025c35b426598aa05d212bc26500ad095612a8257180d099613191151915095e12a81b117b109560d781b519fd093e0f38cfa8487179c6d042278bce284a0e2c15d0029064e21d9156813b161c04e419180da40ea0b4c57b1e8105762c186de8267160c4bd411789ca064206ec57118ad024e0f380c2810f0574874403f835e3112014c029010e00fc50e8036807f00fc0148087026600ee3ae80730892040470383c302ae057c041848500763e3a01fc029010e1d740838255007e0e044f58acf09be344c0918030810f021c04980dc810f037408b808682cb1cc40a3c7410ed6030a043c013004e00fc0148d551c0e0e04035823f010e15041ce837114b2148c3e687a90f5e1e7439691ce822f037412a803f00523ba4623802904aa00fc77481171612344a08bc1471601037608b80dd02670e041134117870203740188255007e00a4703811700ca1a746234117807e064c01440dd84aa00a473f8ee9016a2ebc12a803f17c2006401485c90af6) (ReplayFast.packedGroup 6 0x2fec0198bd703e202cc03e8bb2816700340ee829e806707745fd858305320f147fa89c703f600cc80e4097801a003c00180970dba077405990c5019230fa04bc003001e00340ee86dd0166004464f803b0061003e00681dd0b1e03dc1e2858307be3e142228097001e414c0ea815c812f25bc0aa8583001a2e64022858f01ee026c09981dd01be025a0aac3c51f0a160c0068b99008a163c07b809b026604f40ee8bdd02ea2f7c5d781eb02ea143c74d8ded0f36089c6b083a10d4e2a72099c96f026600342c780f70136179c0aa817482670034862858f01ee026c2c18b9903ba311468880c99eea0454398879d1e0a0df426585050389026e1e28f8507be07742c181fb203a414c4e68f5b0a6a2b9a049c093004502661e28e0b1f0a160c039845108a603cc1ef813321ea055c3c690fa801b25bc0064059878a160c1f0818f0896414c0b2400f87be160c2978ae6801b00340228003001e092c5fc4033825e0a5c5d98be703d6383c4e4400f801a163c07b8003013200fc0b7858f01ee026401f83c50b060f840c7844b086602f4108800d0006003c8298e330a6603243508059218a00cc61f4059a18a05d2007c58f01ee026401f83c5017a084400680450006003c0e6839d00b2026c0d781f11479026e4ac8cf280b3078c15f90c500b100fe1e2858307c2063c05e81fb20a600fa04cc00d0006026c0b78003016602645978b2b010d05be8628cee81674314678409b800600341e281fb1e9e141404d8d6520ce0df401880670ffd026e1e281fb203a19fc001800d013602e40598e45006102ce1e780db09b202cc7a68c5c817307ec0d940b38ea6439204dcd2704922d6c5ab80878166026a02cccef187e0acc06c81cd19e606d44eb8979009228e2007c1750bce34aa006c045001e0f1402c82110046003412580b880b3011400780590046003404b808701bf07c42f3816e810f2f6c5d7808717b9008e1e28f8507be160c0114059801e163c07b805901270f147c2845108a60f7c2c1852f20a62b9c71980df0a650166006800f008a024c1d080b9030a17a402c418587be0e341f483c51f0a163c07b858304f214d47af86a120b2473431e8ec28127024c5ed416f982e01f45dd40599846016460e41339b763d5415d40df8d4205f47af40b9830a304204bc0df17dd024e5ef805917b901d61598a4a80a30f1473389c100a100fe04981ca801b003c0d8800d078a3e1421983df0b1e03dc0228583027a01d401181cd074200fc32c8a5b1496089c05c832909ae1ba452a81f314b901d61ef858320a60f147c2844b017a04cc36785b9034614d4107861706461a84389862f0a6500fe0d787c1036a00fc1328033802a03640b7400d8362003c1e28f8507be01142c1800d00d603cc019853300460a42019c1cf012e115403a86a107da4712006c3c51f0a0f7c2c1800d00473d9429781d1034209e2006c3c51f0a0f7c2c181cd052214cc0e7800d004609e41c4897d0f8206d401f80b3006500361ef800c83a30f7c2978405072a19d425541cb8b4a389486841b381ce399a0d8c3df0b06414c1e28f8508a2003c2c780f70366072c29a81b083970f7c13c8281082e27f20d9c3df0b06414c1e28f85001e163c07b853302fa06cc7af417d87be14d4281817d04f106ce31b822c8173089c05c41b19ebe18f431d8ec2801f163c07b87f907be160c82983c503f63e1486881cf0b4a18d435b809301ce11541f7850507be0a247b2852f04020e54007860c83533c4c77a87548293031408dc00100c104662c190530782063c0e8906302b9037e2f38174817308dc6844099813225d2059c115097e3c1204dc011097e43a478287bd0f7e046408d879d0e560dec82883fb036606a467040458136037c0598045148e205c0e580b903ba2a5c02b8dbd1b0a0a6c67f40b98616011440b809b01be291c05981dd039604bc1878447152e07746de810900ae0afc0a48cfd03e20cec0d882b3143e282c05c8a1083972a5c02b8dbd188231a40f8833b0a1e06c4101818b0ef208ba0a4d13f1f2a1d0a06fc09b008a205c6de80df1afa33ec0d8896f0396015a06fc09b0616037c0a480d31512052a0a4c0450b060f141c3843316c602ca06fc0b30136052402b80db078a01142c180df070d06667e085c28167026c0228817061632ec6de89831915026e0228dbd102e0c2c1e7809b148e2a5c0ee812f0166074c24e81fd033209ea149c7510e9e1d046e5904484f70774523881718f62a5c12484df04732544882419983ba1334833850502ba098c1b6819883fb291c6228d11043e05d20e9c1d3016506662798a2281670c2c022809b03ba36f440b80b3199a131440b8a471b7a32440ee8ccd052e0a9430440b38bce27fc647409b9b7a011440b830b0166066404d824b1a1231cc08484df160a1f144b78757164e3a9c6a0419983a602ce1e78045102e0c2c0598fcf198902ce0228583078a0e1c2198dbd0616163c04d80170bce323405980d903321cba04dc0450b060f141c383df003e1144073827d1f820e5404d841681873f0413e405988223a6a022c30b0006016402280c303ba356c6de8ced152e015c0f8820302c6010c62d419792ce4262061c0031b7a33b41e28ca916e62dc42c18d5901860f840cb818f18b6112c26a83fd02ca43fc0f181fd0f92080c8bb80568187)))) (q (q (q (ReplayFast.packedGroup 6 0x10c6358cbd022244d483a81e304063a1c7bf8d930e621ccc3ad87ab1bae363440b8e5b1abd04860039103006a39fc604812118d63dd4399872b12ea3022090d103006a36541e1844901fa04820b5c3d9087a0354149910482cb14448948f4881533c0c5ba80a90269048607d83c309d611240904035806a001c0b28d7f079e05ac609814f898a053a0b5c0291ad217546d28817048505960039005000e00d40b280d3181105961ec8435040a364c0b28817130636320b2cd5f01730ff47908e5a806b178405c8035000e0f647a18c0281a700440d44035806a02e42ed85cb1afa205c6c040b9800e10d41ec80d2813f0e5c5318d391f82027a01ac007006a1ed46ac4035800e00d405c843501a5049e1fe8f490f9e049a069c51101a5058e38c83270e2100d600383d1003200d42c9815d80320f4472d80351ee217ba0abc0291ad1053e40183e4826f11748858bc0826704445004127886a12f4344846881a715ec880878280a70a040bf400780a6001c069915f1a25042e084910481a7001c02980d30bce36aa06fc4c70b260ea2003c053000e344c00a80df22960f3c0148cf1167602d440b8bdd1f9e341c07984eb002237c4288879b033e372c051906b23a6080473b8589069d001e08580df00a600a40698db116d22e7c6b784eb01f639fc1e18c190e4a17541bd837d1b5e0fdc28283df2052120c4d884450d4605f4003410b80a6034c1258d9a81bf014c06f8d13005233c464785c91a2a205c8008bdc81bf014c0698ccf005235bc2ea8daf102e400460c40d38bc2014e6c3910319f9004e0c98fc508dd003600680130006037c0068003002604ca006c6dd0026014c3708003001a07ec069810b1af606cc6de8c05000636248168c6701ae25bc124868508da1f241ed8fc2821707ec0d98dbd0ba231f47a68c1a81a7014c009800319a2174465c401380a6049c0698013029e04dc01b8057099e000c6aa81e302ae1b041eb85d31882187406a810b228609b43eb41579a061cfc63641378dc204da0a7c6dd0027034c093800312de015c00981571b02174c67d401381a6049c4b78057067e014c37084f1099e000c1e281fb0c26004c6c086c1156204440cb8a36802707ec3708003078a184c02b833f099e10d406d8e910f92004c36083d715621cf42d68a87047626da009c0db1b7a000c605811121ce3e8400940d3824e014c0018cbf029e014c09386dd000632fc069814f8ba6322a069c6e1001a36f45e38003197e034c4b08016824f17a4093413f832a063a09bc4f3026d049e09380530006174436e8c950dc2044454b817506da098c0218101025e312406a89d2826f0f042fe412780a6000c2e881371a1a3254088896f024e05d209bc5d10dc204dc2e8896f027e36f40a741578222049e06d8127030104fe1e584cb027d053e1e584cb17e6305419f80db078a07ec21a81110542053a0aac3cb027f0f943dd8dcb21cd04de0c68cc9164a36f404390c2824f388474840df81be3622029c12700a6000c6c483a301bf174c67e4053826e174c09b81270746014c73f896f17b205d400883d7041207ac2be813b1e7e1db408381150e3e0644620405399f610d4029811902e9014e1eb805300c6037c5ec4137824e0e8c0018d0300060f641e2896f00ae0cf40f88f3d181600440d7813e824f000c1d181330ba20e8c00181271cfe17a42658be31e0a041c08a875d1891049e1d180030bd206341e28f3d024d04ce2e885e91a29049e5a58d0d010e2f8a08cc3db0afa08240f58f3081bf00442be820908b1034e7ba87dd207903261d586bc8133026453b822514d101d633c8074814b134405240b3850602ca05cc3cf07b2356a059c27f041e0232053d1c913f1026610e821b14a1025e0188ca8801b003404b809909b632e204dca37146a1b8c519400d801a477c6604099899e130465b409789c62e142658cc28127029c266911c81131c640b6871280ff068c71b85be801f0fa400740759b763d546fe40598c9e4212022c1c31da100fe199832f0b7d00ce10681270669008e4f786f913f5003e7d282e31da100366cf816a800725bc001800f001a008c01f8cec8047003402b8003001e07ac01181dd1ab60f147fa81fb203a271c14b8e0f18b604bc4e4402392de000c007800d008a2fdc0198022807f003c0068003008a43145fb403383f606cc007800d0006316c02b81eb05662dc41e281fb203a00fc1d18e0f1ab604bc14b8a1080474314676400f8b060f7c0078023006614bc202874700b20462019c96f001a0114007802304aa07342c18b9903ba0f147c2805700662ed46028bd9022a04f47608a0b040628fc71b832f026e27f2019c00d008a003c011858317320f147c2813d00ae09540e683a100ea43146204023843202d404d400f92de003c019802280fb0ff403f402380460f7c2c1852f0e8e0f147c2844f0126016613b8aa88067003402b83c51f0a0f7c007858320a63d941008433043207ec7a7901d016a016428b85150cfe1fe47af80d322d631946bd81eb02c5003e4b7800d00ae01140198c070a1e003c12a8bd903e201f476082031586062a019c96f001a00cc02b804504aa43140448cfe80fb02640228960806725bc007c219016a0f141ef81fb203a073c7a78f85007e02e4144400d8b06003414c800f03ba0114001809717ce) (ReplayFast.packedGroup 6 0x1982003c09500ba001c0714191864a1c52003c6e100ba037404a80070786129489a414387c2103c2978ed881bb01740e180dd00ba025407186a7000602d407d84eb09060fdc1bd87a30e42050c16081e312b2064209fc02919e230fc10f803081d70f0422480eb027e43f20e1c05d012a070c07141cb820209846aa41c3888603ec5808acd07ee0f3c5908014812b025402e824b200232320bec0e71f3a01341d7803c812b092c02e809503860604685409580ba092c0148cef0386342c2ec85c91a123434297817d0129070e02e824b0006070c68640dd801a005202ec05d0dba400406e805d1aaa07e47748043012a0a5c85f8571199d037602e86dd016a01740e581d103c607e477480dd078602f41f08443020209ac0e784bb09ca09c47fc8403014644c4850808a81bb073c06e900119b1037600883cf008203720e8cd5500b9072e00885c91aaa07e412641bd878603ec72a8b0109ce110c1f08e7b045206e41534095879e3c1404a81bd1ded07161598c74804b14bc012827c833f0f8482985bd0b72082c11980af02f612a40b8405d84960172050c51106e20e844d1405d814201740e58003002207146f8879f0f7e0e7c819405d8006072c0cf81cb20020f3c2ec8031198a14bc02e85dd0402371466541cf879e3ffc08380951dee028c3988ff721f5072e1e780290006019c72280f3039637c46b489591b4239e4100805c83970f3c3cf879d0f7e41ec87640a1849602820e2ccc7193e366a050c0a10386400466440a1838a0e8c6d28011014206820e2c0670b9237c43ff81f90515070e1e6820900bb004402e90030022396402e81bd885a39020dcc3c3039216241ef80fb1602139c72a834f0452103c07841b5881e0d3a0d8c1091d0d06be8ee8bd0835b14bc1e183df1c0e04046aa8a1d047e08d473b808d0b760ef42c584030d2626c44fa86ff163904f609e8679070d06a669d88750e6106860338f26833f4004663414f8c9e053a0cbc297133906560c08be08307036c06c801683031774003417d8bba041c3fe801482f3113c1f081b882db2eec8858bee82cf00a45ff415b86ca45ec389815b02d9057622781b8812310ec2be87730121052653289e10092261a061c6890a223d2406187a3074e1fba072c6e1000d030e81c8f4881770f741cb8d39003e030a042c02919dd01f621e8115029101b67be89c30109004e18580e5002601f405d8e7f1a162d1403183fd06f619842f1879b0f4234643d38df3102e33d400c80b92102122468984090a460f840ae817501f2013c1d882470b7a09e438d828104de007403681bc82bb0ff451780d90246311a07ac029049635a205dc0130bba039203ec0130bd20392009c0e50176340473f8cfb0d06004c54d81e30af6464a009c0bb1a02039402b85c70bae340c67f881719da00641ea8e7f19f605f467e829501b2004c2c8807c817703d473f8d7f00c6039470580ad01e60ebc02681e31c5e17946c688171abe05740b38c6b04060ff4269843b017640da0aece2f0bca363440b8d5f00c603cc73f8d7f0dc2015c35c868502ba361c091817918d502ee00c837b0f461e6c39080bb0e35059e8d982f31f6103d62ef80e581ea03940318e7f02ce007c7058e8d078a0e5c00a85e122d9059e0148aca81eb0c2c0b34087879a021a072c0e50302005418580f483030c2c0b391031b2905e606c895c82cf039407ac4e900c603d403180f308c5055619c81ad045d004e344843b189a1cf43d487c9002501f6344843b00f903d61ae80ad01e903961858006819710d408c40c580524512043cfcf0b9a3422003c007006a032c0728d01010e324c0889083193e1ef43dd800100861d046e58c4720ba10f406281d7209d0396685824b1a01021e0438e7f17c234042628f05020e04543ae8c46810f342c0728be11a022cfc5a1808681cb018c6808d0b01ca33d400f80f31d1a3c040268397034e078c0b38dea81cb018c25f843516121b541228c468197001c01a80e5030605e40c081950196038c1e585d90086055440b8b050f7617248338c490b2241220aac3cb04823112065c0cb02a906062628c8d079640cc3de804322aa005a0bcc195191633ec7cf8bd907b2010c620843d0302205c68181790e7208247bf418199fe060474d4155899a05520cac19500620f2c014908319de1ef40219155187d065667d8197087a010c6204183800e00d4072819f22ba322c5298bd902220f641fe8435032a340c40b8cff0a16060a0cfc4350496065e6458feb19d906560bc87391f31064678a8d1a81cb001c01a801501ca063626283cb030b263c1f241838af60ea2023c06301e602b402340e5830a2f640c6801107b2060c67d86ab09d60f0c6aa80e503c60104620418d82ea049c89a8cfa830b39fc67d8183886a0f641fe8f4903033bec3cd417d9cfe049c67d415582aa2f6a0b6c2a30cbe46cc72b414f8c9a0e4a065c5c90bb2032a090c5c90197342440b8d0c806b032c01a80e3024205b40658007079605f40a78c2682fb04840038035079613141f287bd1aaa1e743fd81fe82df179c60f40cb82fa001c01a81211cfe0f2c0c08817098a05bc0654181800e00d40908e7f055505f60908007079600d473f8183099a05be0888e9907c9016e14b805a82db1784090c035000e440c090816d01c505ae264816a82db)) (q (ReplayFast.packedGroup 6 0x39141d580ad172e2a3407b8c75038a01bc6cd8e5700663ddc6d28005007d01be02e80071cfe03cc0d081e3172e0d7c06e80fd00de35a204ac05d000e004c649403f815603040328e45015a03cc78083b106be05c47bb81bb007e3ee203ac76b0275017602e8075030101f61e18449015d01d6003806500fa181402e83cf012a03bc0038e7f018200a403a800700ca181405b4095800e019430280ef018215c4124407d80ba06042ec8095000e01941b8851100fa15c4089817d025e04444b54113a22e3282078c259002d01f62ec807d0496366204ac00700ca068404a81e3224502568c1800680eb10d404a405d8bc201d402e80f1049615040038121010903c603a805d04961764128407984ba01e203ac00700ca01d430280ef0496001c060806500ea181402e8029016f15c46934075800e019402e80f100ea15c4089804d022a176407f8a73016e314a08ac00700ca013407f85d91941044e0fc8df10f3e1efc2ec90c9194101d600380650ae2044c02680ff00ea3272089c1f9022503f600380c1008e03741cc40f181fa03c2089c5d91a8103f600380dd87ba007c02c8065043213b406e40f186e2144400380650225037605680f3024a05ca02ec05d01ba01f42ec85e1000e03bc40b8075192103be03a803081bb017403e85c90bc201d464a40af81de121203ec9f3000d017673f80068047175408e400780fa0174011800701ba05ba03ec5e10045017601185e100ba008c10c806b1c0e01f202ec02301ba03b402e8007005203745fe80af184a01f407e80f1184d03f63f484a481e317a4011405d81ba008c07680dd000e02bc6128ae5037a01f2011c02300ba287403ec00701fa01f45e4807501e103f607883cf09a2061203ec07d0bc203c600380dd0496304a076c2190bd200d2057c5d50b9202bc0118a1d00b902be06e80af00fa2f3c0118c1301e203b42be80af079a037469b87bd0f7641046e5807318322dbc52740f181ba02bc03e825281bb000c00380dd01e2059a06ec96f01e2000c00380fd01ba00dc5df40dd81fa008c0788003000e2fcc2c780f70432000c703806b01ba0a6c60d40fd800603c4003824b182903c62ea896f0045037e0e586de81bb0f041ee8443031e161404e80fb09ce2b3437a8e7b0369001e4bb8006815f1754003409589a20ff428880de80fb008c060805c80eb467c6f8402380fa00dc011402583d62db2011c02900fa009402e8007016a01d40018023012a2f9c54685d9035a2fba04ac003005202545d98bfd2196446c5fd4095800602545de85d9035a2eea04ac12f0786025406a8109027a04044e8409580062f3c0d6819a804701d400180b5000e0174012807d078600a40118be7015e281a011c3c3000600a40118bb3177a02bc4c64023878607242bb80030052025406a802317fa0f3c0f7800185660002011c0d508860f8413880228003042413687311a76000476b81de815f110c1f0827109ca03c43cc86cf0826103c0968f610321008e1e180bd07c2110c0018e07020207046aa826b080606b411f84e507ea44c41b883a1025618b40538023184502560018571179d01d6003805d004a01f4014807501ba00c45d98bff012a2f9a03ac07517e6172408087f9151901d607e807502021fe4057407597a201d45e540dd816a001c012807d01fa03745e18bf30212297c58240fd802e2efc58287bd0ed635540f18f1481bb0f742218271014a06bc057cd5503c602bc1468c24815f0f3426f83e5028e1ef2052c3c30886072c0c7409585660424057407d804a001c03e824b012a000c609857117d5025660a8961014901f60128007012a2edc5f582b3179201f41e78109015e30540018c1303de06a40008140815f15f41048a4f0e621dac0f040a58b92304a04ac007004a029403ec07d17d62f2406a8bb680fb060c1188bc280eb0acc019c43d079615f410487b90e721d2403e4025804a3ba402e402580ba001c04a8067004a2a341e78033231a14442bd8efb03da1d64798818b0402069c7888a068067001c012803302462ec2019c007004a0f3c5f5843b012a45645464025812a01740038033015e01d406e868901c2391403983ab075e0ec47c791bf16ea047c6dd82bb0c16157c2e4828d004a14441d08ac481bb306421a8119184a03840338e4500e60eac1d783b11f1e39748df8b75023e36ec15d85fb0c16009460f85e302b6309a012c1a30b7205fc01240af815e303c5db8c130796446a057c57101b900ce0918007012a02d402e803300eb15c4609403381ba172403381a11c8a03cc14683cf07620eac2ee85d900ea414c0b68033033e14c409b80af06ca13a40bd40dd829a2ef204ac3a300bb001c04a805d175e03740358fe081bb001c06e8be101fa06345ee40fd800e017412f40dd800e01745d7809501de11240018acd12da2f8a02ec05d01ba001c4b7819481bb025402e80e3012a110c00383c31eb203f427e8be080bb0254703806b000e00a45eb817500ba2f840c0800702ea00a45eb805d17c2025456880b50372452202ec0950786001c56880b500ba072c219843d031e0f745ee4095800e092c5ed405d800e000c08c8be2800f017406e8095000e00540c08d130022132c8198f050f7a1efc08a879d0e564374623409580ba070c07180948387025405a84e704d60174003801501ba) (ReplayFast.packedGroup 6 0x3ea0dac39701c506be0d781251aaa010c0f182971d0d06be0b78219016a0f0c01481cb143a060c0a941ad852e084c50d4159812e05640d486dd02a506a650e81838ae2015a0acc0fd03062a5c02b8db902b21cc20c1c0fd01f7172c0a9403b805639fc01d407d85ee01f201dc0fb0786355472281e3007608240c183db0022378a0c1c183031a00cc4b885d300bd00ee0d6848d00220f0c722814f0af206a40898f41007602aa0d4c3c31c8a35540f180fb1caa19fc0d441ad8786391401981ab8b96059a0d4ce8f029d0016002861c834b0014127419f800a09520cdc00504ad052e002814a832b00140df4191800a2bf20c7c00515f106360028ad6830f00146c94185800a2e020c1c00515b106060028afe82ff00145c34057800a015a0bdc00516fd05de0028b7a82e7001465f416f800a2c5a0b6c0051b19059e0028c0882c700146af415b800a361a0abc0051b29054e0028cbc829f0014680414d800a340a0a3c00519f505060028b34827f00146bf413d800a35f209bc0051b0504b60028d7a825700146c54125800a32e2090c0051809047e0028d88823b00146054119800a360208ac0051b2d044e0028cfc81fb001464540f7800a31a207ac005198103be0028cb681db001463540eb800a31b206fc00515f503260028c66818f001463240c5800a31ba05bc005176902be0028c5a8157001462040a5800a33fa050c005180d027e0028cba813b00146c84095800a2e0a049c0051ab9021e0028d58810b0014676407b800a2dca037c0051ac501a60028c0280bf00146064049800a2f1a019c00517b100c6559879a805700140158d7d196e00c401985cf19f500ce00283a300ce02846bf4031800a00ac65b8013018201a47e680570ae235fa015c005006232ec7038d5503c600cc5e3806b03f632f4286802a8067001408083c304d2173c64540258356173c0124031800a39fc1e18e45006233fc2468c06806339fc1e18e451aaa078c01880110ee23dcc3944031800a173c5ec402987ba110c0c74025800a33fc2e28d00804700142b88d8c801b00146be85c51afd002600280131915001e4af8a0e800b092c0188025004600a40068005160a00cc3dd4005800e00241cb80230062137c002807b027201242798a9704cd012601880050012008c26f83cf0d4e41b400280070192027a006c029000e007c0048397029e0014018800d00f60094011858f01ee000c68a8d0d002a419c28280de8053008c012803109be01ec01483cf000a000c6b58cf71ae22a5c0888d2f047200dc63040098046009401884df000a01ec1e7800307ca1ef43dd879d1b9601242f380091b59012674d8d1a8063092c245807b004a008c1e78005000601240378031160a080c115805e80df0f74003801f00b200142c780f70149012603d8025005200140018d6b19ee0f142f480491af10096125806f012a0094011813909de01ec2ea8093000a001c0428d07072e0444514812f010e06ca04ac5d50ba201ec00a8023004a0f3c002858f01ee001c26f806f018a0f1400f83dd072e053c531840f0fa6021e0f183cf0f863c52037c07b004a17540434025800a17542e8807b002a1a9c03785cd0046001c54b8175012a009404f80c9174e14140f1838e804b00946884095800a2a5c0ba8023005204e42c780f700060f8c59880eb027d01ee0038dbd000901be00283c10ba217540038dbd002a012627286a71d6100ce6e583cf000a000c62c8d9c806300140018fcf1a19008e0038005006600340378031003e008c1cb814f0b1e03dc001804919a23374262824b206633243de81cb1ed61b7a024c007000a36f41e28033001a01bc0188023072e000c2ea8c8f002a1314109809f076e082454284ef02a61b7c0f186b08067001c037803100460e5c00f80050b1e03dc00183dd00b2298c1c8840f0a5a36f41098033192a17a410181e50496262466e8a671992012422184e5034900ce037803107ba001c0118a63081e007c1cb83910a5a00142c780f700b20f1404e86171c6636f420985d50ba2005410487d30cae1a840f1807b1f56058c3b684e50f3e3c4c646402380de00140038dbd004600ca037c0070616001202ec177027500ce0028003018d001600280ed000e01bc02e80ab102e0254139806f000e00cc02e800504962c143dd80bb1b9631d40848076812b001c03780ab072e0f7469c852d14c6103c00f8059012a00cc02e80f70786110c082869f160a44b424340ab80de0f7404a8033000a01742f3824b160a03fc6d087bd12aa0f0c221876b03c6063c10186ac812b0014076806f012a01745468033000e017400284df160a1f143ab810b0baa205c05d8c82812b001402e80950bce092c6d04095800a086489a406f806601740028219005203d45828d5507861ef40f1876b0406061c03781db1aea35dc2bb81c901c901be2f480048067017400380050432004c01885e719aa205c66c85d5000b01740198005000e00a467a824b160a342c3de8d550ed61e740f18e9b1a32205c78a8d1e806701740378a8d0066001a037c005050a01740038b050f7a1e7403780650c0a381c308406f800e01744f98156800b025400380050067019488b4005812a092c003806500ba444c0038e7f00ba2e5c0568e4501e60ebc1af8171000a09d43b04005820e01740038e7f01e6))) (q (q (ReplayFast.packedGroup 6 0x121417d89a7013501de0958a2d00dd00d61e18d55000e08644c883df003e016401a8443017a0724201858907ea44c434f81fe806b26441ef801f00b2011c40b8d551c0e04040038025025e0174279800b006a0d042708a23146608543778a3480bb00ac003404787863ecc0218f9102f2113c15b8402805b262c110899a80571b8401a40298992135409640239c6e42d406840078002008c003814c804300040a64007800e008c01483c30392162422183e1017a05041b081011c0e3554135840309ca3e4489882150056008434f402b815605d433c819b226500a60118113000e010c055843d029e0f648ac4023800e008c4f98001030e0004015811c8047001c05a8023078607242bb83e1088602f47038d5504d628740f1823509ca023420191310cfe1ad48c9802c8047001c4f981a902ce3e7c0ad40078002008c0a68023028e008c023814f07fa00a415a80ab07fa15ec02e811307b210d424d83a9010a142c003405d88be03a2023ca530066008e0238023027e019488b8182808f008c023805d00c30ad4076405d80ca445c03980e702fa113c5ba80cf057617ec70291c31d85011e1fe8065222e00a2011c023027e01a4015c01102b1008e1fe8a5302ce008c014c05701b6029a011c0ff03f2294c5188166801b1a140ab4007902e0292002c13d102e021a000c00100560014000802307b603ec4b7805703ce058400b8e8702060812002c001000a008c07e400180ba00142d5896f0052001c1098001028e081c02b81a5018e0cec03a40078b56001410983fd09aa115c014805d12de008c1ed814b00ae0824023833b00c206440c7857d03ce3a7c0a48439086e2654003810f021a15f45bb800d0e4237e41bf87370eea144c2848de501261f1c8d5404787b6011c055402980ba001401185ab006206cc0f1821312c2082403581470afa096c2e78e87010e04f4088802880d71354073803112de0f1402b80db13c613bc7ff84a700d5011e2be804680bb0174050813f00ee13541fe80610142001407683db01ce065405b40bb9d2a26ac04140b79d0e051410240a18b9601de002814f00ba00140a383fd014101ae4b7815c80c3042487f8fc900ed0096084802480bb115c000403b89c2135409b4029817604b2002c029000a00441ed803a805300ac002801107b600a2006c7a30f421c846f981db03c20b54238400580460f6c00283fd001a02840b3896112de030a006c065222e017402b4005800a00ac000817702f600346de806500d604fc88b808700c2015a050c11b1e91001601180050092028400682b5016e25842e28166801b00040344005804636f403291171c0e015c00683fd000a135406d80bf02da143c1bf87a30e4204ea05fc51108f101460788056808f3c2487f4005800a054a011c0470192008c008801300a1011e06480bf008e004c090843500660f6c10240c98746008a05fc1390055008e064813900560ff402380bf019610d401180cd82ce034c0a740cb82262b8409040c9802602fe0608057027200ac02380bf0196056a05fc3fd0af21a242888f4903ee166a048ce2f0069011e05f804700ae03e45444047827200ac0488ae1008e0f6c0918161016d024605f896f027200ac05f804707b6032402b80331f06038404880b681930044028c3db074601440f18fd2817f04e40158047017e2b840d540bf827200ac1ed80cd029e019c0648123017d033609c802b07b615e4789879b0e7a10ec0668123018202aa066c13900560f6c2bc8f130f361cf421d80570d12048c05581a103c6464a064d11700ad030e05b809100ad011e73f80630b56004c0608dbd01ba02b40798047051e0e6205fc09101d901060f68040807b039c01e405b87b2016a053c1f70185025600180e4812707c40aa400b9bfe002a01ac219006901ae0328604806325bc01b402980623c4a011c3db0af241dc7a4400b8cb6436404540058b8a027a000c02b000a04e40008e071aaa01ac0fc8036800304e407183db1aaa28740f181fb00ae15c400080ec800b008c1e185ab13e60824005800501263fa40f1809500ae2a5c2be8e8704b6041c0888163019a056c1cb83dd056e00a469c852d0b190256161803681270824002809300ae2a5c0ca81b101d9024e10485ab04260f0c16181e7067635540ff807501be06042be8e8704b6072c08880af0052032203ac2c30272042406a8007132a0522002c3db029e2a5c2be805723b21dbc39087450e6e00dc05580050212035405f400b93e608242bc83db001634b483f8f310eda19fc219879f1e920fdc898402582220322011c023004a2a5c1e181390b56015c03a80a5012a06140f88207014e024c0e58037005203dc109812f093a035400340a788d6029203aca970b9e015c1e18361028201d439887a90a4a02140e58037005202ac1048f7f0225009601185ab0049008e36e89f307420dc47038d550202287411f8057006e008c05385c501aa03b2000c57d01aa00020accfef1d9d01860fb857907b600643da8df123261e6c34386811b961e9c39e90810912102c29385b10f660184084844082371e8c3908d2c817f046c05f403b958e3e2a015c02b01de00ec0a38013091a01a201dc0670746445c0c1813e805700ac01d8159035e06d407e82070b5606e40928043025e06b20dcc0fd162605bc1e180290396) (ReplayFast.packedGroup 6 0x1d7c1fe8435097a3cec2638011002b25d40a7401181e601340f1911700ae0b9c16b8685031207648bf81568017001c004813f07fa05fc00280130182015c07980ad06be06840b881e3020e0dec3d1879b0e423724005812301da0364439400b800e00140098e450756002409f8b6902fe056c05c8163003e00fa004c007000a381c033814f1cfe43140b340078306002c86280050182001c091800b004e02d400881410156005c1fe801906f610ec3cd87a10f4e37cc004801509d21b3c1ae8a9314c21a9404281430a5e2c8a00cc0c10035005e07c8ba3028d004607c83c31caa004433f8577002d003e21d80d922d5002e002800b0432004c0c680070102003c034401187860722005c00500420062003c007003a02540148025000e007404a8d5503c6002c08985df0255002e008802b0016008a015c169015500960c18007003a009404a8029805245340894029802228240a3801507fa1a0c50b4025800a381c6aa875d1f66057c03e401d8042001200dc3a106e207340cf851114ad001e002801b004a0484034800701820072012c005002600860608182803b049c02b401b80360012005c57b0406002a00dce7f1dd2001e00c8095000d00362d1800c8033004c019401783da464a004c6831d41001e2ef805e800b00040028173000a000c0a9857b000e03bc00480491e261e8c3af90c503da464c28885712222438c07e868300ae08040d3808f01e90026002800701de0ff400181530012205c04b83d500320594020857100a203f2004c0050006054c04f80090bb603f2004c005013e001c004806512b20122004c09f0006054c07780710f461d7c2858571222207b40c580570402069c5714007800a00040b98d5503c60f0c00381c90aee0f8422180bd03ba0014589816f02a6100c898867f2325001e0018007002200140a9812507b2010c0208016800f001c0028049024a027c40b80970032396c3d787390086016a003c007000a000c0a981251bee1e6c6e58043032d001e00280490006054c0d485db0011001600d8007003a001c0028e070202256a003c007000a36f44b7801b004a00040758057029a04640a58109067613543e58ebe800f00146de896f003600940008d550042078c075805704260cec003402580360014000803101ce04643fc814d0426080c035401d8002047452981188037000c0024007840601d2002c029003a001400382190002009402b836d03d20f0c0808d55005603ac4ca801b023e110c27283c709021c0474484b307ba38ea015c44900e62dd405d4025803a00040028007078604146aa8301012238bc1e38114803b00040028187000e009402b833b03ea00ac08c84d501b604cc344811f14f200b400e80ea805b113c073874a80570004002800700560f0c003802500ae0cec0008005005a03ac08480d50036047c272810113a6224415e9132805b00dc012c005000e00040148025005738bc08a4029800200140c38119001e001a012c6ab00ba0f0c08283c6803704240b5400b87b210f47984005804a0014003800b14a6059c007c3fd02c9002e09f914d00d1001601280070016003c002801a8047177c06240058a82205c00282b506a602ba002c3530009003e00580250036001c007802301ae144475f91010fa1008e2ed80f6803b064c710810a8037018409f400f8bb604f2005c025000e0864039802907c2113c0738fff13d22dd4094800f0046002c00d803b09ea39ec0e3801d009600ac05891e304ba3df404185071c760db428f8f63095e16dc04c402b843238b41118098803b3ffc094844f01ce2dd41f08e7b038e3ec4039817900aa097417982871d86020c2988963007215ca00dcfff07c21b3c00d83b100fd006e3678fff0252113c0738b7500e605e412e80b3050e088c8c5400b81ce27a4007801b09ea002c0ab85db0139006e07389e904321b3c01583b11ffe113c0738b751f620f840398a19005e09f400e801b1c6e180c12e82ba8057113c7d880e700e605e402a82f705e60bb476180830a360222011c0e713d2003c7ff8129089e2dd47d883e100e60864027804d076200ac011803b09ea39ec0e3897f005a08f4520402d84ba0bb4111802c8047113c1f086cf12f6068c011402b8732039c02783b1009a2dd40398a191f4e01e40ff400f80e6086400f827d0056003c1d8802f889e3f0455d819d0045003e1f0801f00b2113c0738b751f623ffc039817900aa09741798217001d00ae00f827d07c201647ff8129089e039c5ba8073009e01341d881ff1f8209741118aba80530094003821909de039c0158029012a01dc1a0802f075e3c0c0548b7512ce3ef47168963168e2aac5568429139500be04a802902fa039c277807300aa00f403680b1005e00e413e83bd076a2a940db82fb0331002e00583990ca6177c0b6402b82fa039c00f827d00563c0c0548b750a0e014c09a402b803e01cc228806d00720112012c0070432038c0038101078600d401283e1088602f40e4802b008e09c403784e10116042403d91d322a6021a045c5df01d9021e1e1810108063aac8988639011501ee1a080a302a21d3c6e58ef90bbe058a037c157018a01bc1ea80190081011e7d98131008e0ac40bf8e6300f500ae2218116804b0f0c6aa8e070202001c0218025025e00ac27980770682138451182150906)) (q (ReplayFast.packedGroup 2 0x26862814c800f000c00081870012001c00980048013000c000801d030d001e0018001023a45340a640038006001c004813f000a002c03180670199002e0038009027e001400581671e261e94396801102b6005409180ed222e015c007867f001900460028007001204fc78987a50e5a1e846f987a30e42) (ReplayFast.packedGroup 0 0xc000800b023a002400383a30009002e003830b0009))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27597 : (runProg 6 (evenMask 217) (s27597,get4 s27597 0) p27597).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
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
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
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
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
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
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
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
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h18 h21 h34 h36 h38 h44 h56 h70 h71 h74 h82 h85 h98 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u18 (R u1 Z45 1) 18) 34)
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u10 := (R u74 Z459 74)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s27597 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3841,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1148,Z5165,Z1148,Z1148⟩,⟨(R u34 Z2134 34),Z6855,(R u34 Z2134 34),(R u34 Z2134 34)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u74 Z504 74),Z4180,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1390 91),Z5521,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2377,Z7394,Z2377,Z2377⟩,Z3167⟩,⟨⟨(R u74 (R u70 Z715 70) 74),Z4544,(R u74 (R u70 Z715 70) 74),(R u74 (R u70 Z715 70) 74)⟩,⟨Z1541,Z6270,Z1541,Z1541⟩,⟨(R u121 Z2532 121),(R Z7664 u104 104),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3294⟩,⟨⟨(R u18 Z894 18),(R Z4800 u8 8),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1765,(R Z6614 u104 104),Z1765,Z1765⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z7806 u104 104),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1206,(R Z5248 u36 36),Z1206,Z1206⟩,⟨(R u44 Z2226 44),Z6879,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u57 Z2950 57)⟩,⟨⟨Z560,(R Z4276 u36 36),Z560,Z560⟩,⟨(R u91 Z1423 91),Z5677,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2414,Z7440,Z2414,Z2414⟩,Z3195⟩,⟨⟨Z753,Z4616,Z753,Z753⟩,⟨(R u91 Z1580 91),Z6341,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2593 u82 82) u98 98),Z7686,(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,Z3326⟩,⟨⟨(R u91 Z979 91),(R (R Z4861 u8 8) u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z6681,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R Z2800 u120 120),Z7837,(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3637⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4024 u8 8),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1241,(R Z5330 u36 36),Z1241,Z1241⟩,⟨Z2299,(R Z7335 u104 104),Z2299,Z2299⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z640 u5 5),Z4360,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1499 u85 85),(R Z5774 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2438,(R Z7467 u104 104),Z2438,Z2438⟩,Z3219⟩,⟨⟨Z783,Z4700,Z783,Z783⟩,⟨Z1626,Z6482,Z1626,Z1626⟩,⟨Z2647,Z7719,Z2647,Z2647⟩,Z3443⟩,⟨⟨Z1032,Z4980,Z1032,Z1032⟩,⟨(R u101 Z1939 101),Z6778,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R Z2857 u120 120),Z3692⟩⟩,⟨⟨⟨(R u7 (R Z326 u5 5) 7),Z4096,(R u7 (R Z326 u5 5) 7),(R u7 (R Z326 u5 5) 7)⟩,⟨(R Z1355 u82 82),Z5405,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2341,Z7368,Z2341,Z2341⟩,(R Z3103 u108 108)⟩,⟨⟨(R u70 Z699 70),Z4468,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨Z1516,Z6014,Z1516,Z1516⟩,⟨(R u44 Z2454 44),(R Z7635 u104 104),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3264⟩,⟨⟨Z815,(R Z4771 u8 8),Z815,Z815⟩,⟨Z1650,(R Z6503 u104 104),Z1650,Z1650⟩,⟨Z2683,(R Z7774 u104 104),Z2683,Z2683⟩,Z3496⟩,⟨⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),Z5104,(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨(R u101 Z1998 101),Z6826,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u56 Z2875 56),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3860,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 (R u7 Z1164 7) 21),Z5190,(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,⟨Z2170,(R Z6860 u104 104),Z2170,Z2170⟩,(R u121 Z2938 121)⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4196,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1394,Z5591,Z1394,Z1394⟩,⟨Z2381,Z7425,Z2381,Z2381⟩,Z3178⟩,⟨⟨(R u7 Z726 7),(R Z4560 u36 36),(R u7 Z726 7),(R u7 Z726 7)⟩,⟨Z1546,Z6306,Z1546,Z1546⟩,⟨(R u34 (R u18 Z2551 18) 34),Z7674,(R u34 (R u18 Z2551 18) 34),(R u34 (R u18 Z2551 18) 34)⟩,Z3302⟩,⟨⟨(R u18 (R (R Z904 u2 2) u17 17) 18),(R (R Z4816 u8 8) u36 36),(R u18 (R (R Z904 u2 2) u17 17) 18),(R u18 (R (R Z904 u2 2) u17 17) 18)⟩,⟨Z1801,(R Z6621 u104 104),Z1801,Z1801⟩,⟨(R u101 Z2738 101),(R Z7810 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3589⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),(R Z3976 u8 8),(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R u56 Z1214 56),(R Z5270 u36 36),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u44 Z2233 44),Z6883,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u74 Z593 74),Z4292,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1427 91),(R Z5714 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2418,(R Z7453 u104 104),Z2418,Z2418⟩,Z3199⟩,⟨⟨Z763,Z4632,Z763,Z763⟩,⟨(R u91 Z1590 91),Z6452,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2616,Z7700,Z2616,Z2616⟩,Z3352⟩,⟨⟨(R u18 Z992 18),(R Z4874 u8 8),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z6706,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨(R Z2805 u120 120),Z7842,(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3644⟩⟩,⟨⟨⟨(R u70 Z287 70),(R Z4044 u8 8),(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R Z1252 u120 120),Z5352,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u101 Z2311 101),Z7341,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z665 u69 69),(R Z4384 u36 36),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1503,Z5854,Z1503,Z1503⟩,⟨(R u44 Z2442 44),Z7477,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3239⟩,⟨⟨Z793,Z4728,Z793,Z793⟩,⟨Z1631,Z6486,Z1631,Z1631⟩,⟨(R u56 Z2652 56),Z7723,(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3449⟩,⟨⟨(R Z1036 u82 82),Z4991,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u37 Z1959 37),Z6787,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u56 Z2862 56),Z3742⟩⟩,⟨⟨⟨Z396,Z4116,Z396,Z396⟩,⟨(R u27 Z1377 27),Z5424,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2350 u38 38),(R Z7373 u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u74 Z703 74),Z4484,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1521,Z6022,Z1521,Z1521⟩,⟨Z2471,Z7641,Z2471,Z2471⟩,(R u56 Z3269 56)⟩,⟨⟨Z820,(R Z4777 u8 8),Z820,Z820⟩,⟨Z1654,Z6522,Z1654,Z1654⟩,⟨Z2693,Z7784,Z2693,Z2693⟩,Z3517⟩,⟨⟨(R u21 Z1099 21),Z5127,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u57 Z2074 57),(R Z6831 u104 104),(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u56 Z2879 56),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3866,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1196 u85 85),Z5210,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2211,Z6870,Z2211,Z2211⟩,(R u121 Z2942 121)⟩,⟨⟨(R u27 Z528 27),Z4224,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u27 Z1399 27),Z5605,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2389,Z7430,Z2389,Z2389⟩,Z3182⟩,⟨⟨(R u7 Z733 7),(R Z4580 u36 36),(R u7 Z733 7),(R u7 Z733 7)⟩,⟨(R u27 Z1554 27),(R Z6317 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u34 (R u18 Z2560 18) 34),Z7678,(R u34 (R u18 Z2560 18) 34),(R u34 (R u18 Z2560 18) 34)⟩,(R Z3311 u120 120)⟩,⟨⟨(R u27 Z945 27),(R Z4835 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1814,Z6661,Z1814,Z1814⟩,⟨(R u56 Z2754 56),(R Z7814 u104 104),(R u56 Z2754 56),(R u56 Z2754 56)⟩,Z3614⟩⟩,⟨⟨⟨Z174,(R Z3992 u8 8),Z174,Z174⟩,⟨Z1228,Z5285,Z1228,Z1228⟩,⟨(R u44 Z2242 44),(R Z7299 u104 104),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u74 Z605 74),Z4312,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1447,Z5737,Z1447,Z1447⟩,⟨Z2430,Z7458,Z2430,Z2430⟩,Z3203⟩,⟨⟨Z773,Z4652,Z773,Z773⟩,⟨(R u91 Z1597 91),Z6460,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2627,Z7704,Z2627,Z2627⟩,Z3384⟩,⟨⟨(R u18 Z1002 18),(R Z4883 u8 8),(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R u101 Z1892 101),Z6768,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u56 Z2813 56),Z7847,(R u56 Z2813 56),(R u56 Z2813 56)⟩,Z3661⟩⟩,⟨⟨⟨(R u70 (R (R Z296 u66 66) u69 69) 70),Z4060,(R u70 (R (R Z296 u66 66) u69 69) 70),(R u70 (R (R Z296 u66 66) u69 69) 70)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5366,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2320 101),Z7348,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3052⟩,⟨⟨(R Z670 u69 69),Z4428,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1507,Z5984,Z1507,Z1507⟩,⟨(R u44 Z2446 44),Z7481,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3246⟩,⟨⟨(R Z802 u8 8),(R Z4755 u8 8),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1636,Z6490,Z1636,Z1636⟩,⟨(R u56 Z2660 56),Z7727,(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3470⟩,⟨⟨Z1040,Z5061,Z1040,Z1040⟩,⟨(R u37 Z1969 37),Z6791,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u56 Z2867 56),Z3747⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),Z4136,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1381 91),Z5447,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2355 u38 38),Z7383,(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u121 Z3138 121)⟩,⟨⟨Z707,Z4504,Z707,Z707⟩,⟨Z1530,Z6234,Z1530,Z1530⟩,⟨(R Z2485 u104 104),Z7655,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3276⟩,⟨⟨Z824,(R Z4783 u8 8),Z824,Z824⟩,⟨Z1658,(R Z6570 u104 104),Z1658,Z1658⟩,⟨Z2697,Z7789,Z2697,Z2697⟩,Z3524⟩,⟨⟨(R u18 Z1106 18),Z5141,(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R u121 Z2106 121),Z6836,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2915 57),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3875,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1201,Z5223,Z1201,Z1201⟩,⟨(R Z2220 u108 108),Z6875,(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z2946⟩,⟨⟨(R u91 Z548 91),Z4256,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1403 27),Z5656,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2403,Z7435,Z2403,Z2403⟩,Z3188⟩,⟨⟨(R u7 Z742 7),Z4596,(R u7 Z742 7),(R u7 Z742 7)⟩,⟨(R u27 Z1565 27),Z6326,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2588 u98 98),Z7682,(R Z2588 u98 98),(R Z2588 u98 98)⟩,(R Z3316 u120 120)⟩,⟨⟨(R u91 Z970 91),(R Z4846 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z6665,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u56 Z2768 56),Z7833,(R u56 Z2768 56),(R u56 Z2768 56)⟩,Z3620⟩⟩,⟨⟨⟨Z185,(R Z4008 u8 8),Z185,Z185⟩,⟨Z1233,Z5315,Z1233,Z1233⟩,⟨(R u37 Z2284 37),Z7305,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z2979 121)⟩,⟨⟨Z621,Z4328,Z621,Z621⟩,⟨(R Z1494 u85 85),(R Z5759 u36 36),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2434,(R Z7463 u104 104),Z2434,Z2434⟩,Z3208⟩,⟨⟨Z777,Z4676,Z777,Z777⟩,⟨Z1617,Z6474,Z1617,Z1617⟩,⟨Z2641,(R Z7709 u104 104),Z2641,Z2641⟩,Z3390⟩,⟨⟨Z1014,(R Z4901 u8 8),Z1014,Z1014⟩,⟨(R u101 Z1898 101),Z6774,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R Z2853 u120 120),Z3670⟩⟩,⟨⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z4080,(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨Z1307,(R Z5377 u36 36),Z1307,Z1307⟩,⟨Z2332,Z7352,Z2332,Z2332⟩,(R Z3099 u108 108)⟩,⟨⟨Z681,Z4448,Z681,Z681⟩,⟨Z1511,(R Z6000 u104 104),Z1511,Z1511⟩,⟨Z2450,Z7486,Z2450,Z2450⟩,Z3258⟩,⟨⟨Z809,(R Z4762 u8 8),Z809,Z809⟩,⟨Z1646,Z6498,Z1646,Z1646⟩,⟨Z2676,(R Z7770 u104 104),Z2676,Z2676⟩,Z3488⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z5077,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u37 (R u7 Z1973 7) 37),(R Z6821 u104 104),(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,(R u56 Z2871 56),Z3754⟩⟩,⟨⟨⟨(R u74 Z488 74),(R Z4152 u36 36),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1385 91),Z5462,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2369,Z7387,Z2369,Z2369⟩,(R u121 Z3149 121)⟩,⟨⟨(R u70 Z711 70),Z4520,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1537,(R Z6261 u104 104),Z1537,Z1537⟩,⟨(R u57 Z2499 57),Z7659,(R u57 Z2499 57),(R u57 Z2499 57)⟩,(R u56 Z3282 56)⟩,⟨⟨Z828,(R Z4787 u8 8),Z828,Z828⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),Z6593,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨(R u37 Z2703 37),Z7796,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3547⟩,⟨⟨(R u70 Z1135 70),(R Z5151 u36 36),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨(R u44 (R u34 Z2119 34) 44),Z6850,(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,(R u121 Z2930 121),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),Z3854,(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,⟨(R u21 (R u7 Z1151 7) 21),Z5175,(R u21 (R u7 Z1151 7) 21),(R u21 (R u7 Z1151 7) 21)⟩,⟨(R u74 Z2150 74),(R Z6857 u104 104),(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4184,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u91 Z1391 91),Z5535,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2378,Z7395,Z2378,Z2378⟩,Z3172⟩,⟨⟨(R u74 Z716 74),Z4548,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1542,Z6282,Z1542,Z1542⟩,⟨Z2537,(R Z7665 u104 104),Z2537,Z2537⟩,Z3296⟩,⟨⟨(R u18 Z896 18),(R Z4802 u8 8),(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z6616 u104 104),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u101 Z2729 101),(R Z7807 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u56 Z1208 56),Z5261,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u44 Z2227 44),Z6880,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u57 Z2951 57)⟩,⟨⟨Z565,Z4280,Z565,Z565⟩,⟨(R u91 Z1424 91),Z5691,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2415,Z7441,Z2415,Z2415⟩,Z3196⟩,⟨⟨Z754,Z4620,Z754,Z754⟩,⟨(R u91 Z1584 91),Z6342,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2594,Z7687,Z2594,Z2594⟩,Z3339⟩,⟨⟨(R u91 Z980 91),(R (R Z4862 u8 8) u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1879 37),Z6693,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2801 u120 120),Z7839,(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3639⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4028 u8 8),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1244,Z5333,Z1244,Z1244⟩,⟨(R u101 Z2304 101),Z7337,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z642 u5 5),Z4364,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1500,(R Z5776 u36 36),Z1500,Z1500⟩,⟨Z2439,Z7474,Z2439,Z2439⟩,Z3233⟩,⟨⟨Z784,Z4704,Z784,Z784⟩,⟨Z1628,Z6483,Z1628,Z1628⟩,⟨(R u56 Z2648 56),Z7720,(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3445⟩,⟨⟨Z1033,(R Z4981 u36 36),Z1033,Z1033⟩,⟨(R u101 (R u70 Z1940 70) 101),Z6782,(R u101 (R u70 Z1940 70) 101),(R u101 (R u70 Z1940 70) 101)⟩,Z2858,Z3694⟩⟩,⟨⟨⟨(R u70 Z390 70),Z4100,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R u27 Z1363 27),Z5409,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2342,Z7369,Z2342,Z2342⟩,Z3105⟩,⟨⟨Z700,Z4472,Z700,Z700⟩,⟨Z1517,Z6016,Z1517,Z1517⟩,⟨Z2455,Z7637,Z2455,Z2455⟩,Z3265⟩,⟨⟨Z817,(R Z4772 u8 8),Z817,Z817⟩,⟨Z1651,(R Z6504 u104 104),Z1651,Z1651⟩,⟨Z2687,(R Z7775 u104 104),Z2687,Z2687⟩,Z3509⟩,⟨⟨Z1095,Z5108,Z1095,Z1095⟩,⟨(R (R Z2009 u71 71) u104 104),Z6827,(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,(R u56 Z2876 56),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3861,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1181,Z5196,Z1181,Z1181⟩,⟨(R u44 Z2172 44),(R Z6861 u104 104),(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4204,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u27 Z1395 27),Z5595,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2382,(R Z7426 u104 104),Z2382,Z2382⟩,Z3179⟩,⟨⟨Z728,(R Z4564 u36 36),Z728,Z728⟩,⟨Z1547,Z6313,Z1547,Z1547⟩,⟨(R u34 Z2553 34),Z7675,(R u34 Z2553 34),(R u34 Z2553 34)⟩,Z3303⟩,⟨⟨(R u18 (R (R Z906 u2 2) u17 17) 18),(R Z4819 u8 8),(R u18 (R (R Z906 u2 2) u17 17) 18),(R u18 (R (R Z906 u2 2) u17 17) 18)⟩,⟨Z1811,(R Z6626 u104 104),Z1811,Z1811⟩,⟨(R u101 Z2740 101),(R Z7811 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3591⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),(R Z3980 u8 8),(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨(R u56 Z1216 56),(R Z5271 u36 36),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u44 Z2235 44),Z7295,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u57 Z2956 57)⟩,⟨⟨Z596,Z4296,Z596,Z596⟩,⟨(R u91 Z1428 91),Z5725,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2420,Z7455,Z2420,Z2420⟩,Z3200⟩,⟨⟨Z766,Z4640,Z766,Z766⟩,⟨(R u91 Z1591 91),Z6457,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2621,Z7701,Z2621,Z2621⟩,Z3353⟩,⟨⟨Z995,(R Z4875 u8 8),Z995,Z995⟩,⟨(R u101 Z1889 101),Z6712,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2806,Z7843,Z2806,Z2806⟩,Z3645⟩⟩,⟨⟨⟨(R u70 Z289 70),(R Z4048 u8 8),(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5353 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2313 101),Z7342,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z666 u69 69),Z4412,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1504,Z5966,Z1504,Z1504⟩,⟨Z2443,Z7478,Z2443,Z2443⟩,Z3240⟩,⟨⟨Z796,Z4732,Z796,Z796⟩,⟨Z1632,Z6487,Z1632,Z1632⟩,⟨(R u56 Z2654 56),Z7724,(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3458⟩,⟨⟨(R Z1037 u82 82),Z5005,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u37 Z1960 37),Z6788,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u56 Z2863 56),Z3743⟩⟩,⟨⟨⟨(R (R Z404 u71 71) u104 104),Z4120,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨(R u91 Z1378 91),Z5436,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2351 u38 38),(R Z7374 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u74 Z704 74),Z4488,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1527,Z6024,Z1527,Z1527⟩,⟨Z2477,Z7642,Z2477,Z2477⟩,(R u56 Z3272 56)⟩,⟨⟨Z821,(R Z4778 u8 8),Z821,Z821⟩,⟨Z1655,Z6523,Z1655,Z1655⟩,⟨(R Z2694 u120 120),Z7785,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3519⟩,⟨⟨(R u21 (R u18 Z1100 18) 21),Z5131,(R u21 (R u18 Z1100 18) 21),(R u21 (R u18 Z1100 18) 21)⟩,⟨(R u121 Z2093 121),Z6833,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u56 Z2880 56),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3868,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1197 u71 71) u85 85),(R Z5212 u36 36),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨Z2214,Z6871,Z2214,Z2214⟩,(R u121 Z2943 121)⟩,⟨⟨(R u27 Z531 27),Z4228,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1400 27),(R Z5608 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2392,Z7431,Z2392,Z2392⟩,Z3184⟩,⟨⟨Z737,(R Z4584 u36 36),Z737,Z737⟩,⟨(R u27 Z1558 27),(R Z6318 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u34 (R u18 Z2561 18) 34),Z7679,(R u34 (R u18 Z2561 18) 34),(R u34 (R u18 Z2561 18) 34)⟩,(R Z3312 u120 120)⟩,⟨⟨(R u27 Z954 27),(R Z4838 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1815,Z6662,Z1815,Z1815⟩,⟨(R u56 Z2755 56),(R Z7815 u104 104),(R u56 Z2755 56),(R u56 Z2755 56)⟩,Z3615⟩⟩,⟨⟨⟨Z175,(R Z3996 u8 8),Z175,Z175⟩,⟨Z1229,Z5295,Z1229,Z1229⟩,⟨Z2276,Z7302,Z2276,Z2276⟩,(R u121 Z2976 121)⟩,⟨⟨Z608,Z4316,Z608,Z608⟩,⟨(R u21 Z1455 21),Z5751,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2431,Z7459,Z2431,Z2431⟩,Z3204⟩,⟨⟨(R Z774 u71 71),Z4664,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u91 Z1598 91),(R Z6462 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2630,(R Z7706 u104 104),Z2630,Z2630⟩,Z3385⟩,⟨⟨(R u18 Z1003 18),(R Z4886 u8 8),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u101 Z1894 101),Z6770,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u56 Z2815 56),Z7849,(R u56 Z2815 56),(R u56 Z2815 56)⟩,Z3663⟩⟩,⟨⟨⟨(R u70 (R Z297 u69 69) 70),Z4064,(R u70 (R Z297 u69 69) 70),(R u70 (R Z297 u69 69) 70)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5374 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2322 101),Z7349,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u44 Z3069 44)⟩,⟨⟨Z671,(R Z4432 u36 36),Z671,Z671⟩,⟨Z1508,Z5986,Z1508,Z1508⟩,⟨(R u44 Z2447 44),Z7482,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3247⟩,⟨⟨(R Z803 u8 8),(R (R Z4758 u8 8) u36 36),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1640,Z6491,Z1640,Z1640⟩,⟨Z2662,Z7730,Z2662,Z2662⟩,Z3471⟩,⟨⟨(R Z1041 u82 82),Z5062,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u37 Z1970 37),Z6792,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u56 Z2868 56),Z3749⟩⟩,⟨⟨⟨(R u74 (R u65 Z437 65) 74),Z4140,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1382 91),Z5448,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2358,Z7384,Z2358,Z2358⟩,(R u121 Z3142 121)⟩,⟨⟨(R u74 (R u70 Z708 70) 74),Z4508,(R u74 (R u70 Z708 70) 74),(R u74 (R u70 Z708 70) 74)⟩,⟨Z1531,Z6235,Z1531,Z1531⟩,⟨(R (R Z2486 u104 104) u108 108),Z7656,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,(R u56 Z3278 56)⟩,⟨⟨Z825,(R Z4784 u8 8),Z825,Z825⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6572 u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2698 u120 120),Z7792,(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3525⟩,⟨⟨(R u18 Z1108 18),Z5146,(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u121 Z2109 121),Z6837,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z2916 57),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3876,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1202,(R Z5225 u36 36),Z1202,Z1202⟩,⟨(R Z2221 u108 108),Z6876,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u91 Z554 91),Z4264,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1404 27),Z5660,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2404,(R Z7436 u104 104),Z2404,Z2404⟩,Z3192⟩,⟨⟨(R u7 Z744 7),Z4600,(R u7 Z744 7),(R u7 Z744 7)⟩,⟨(R u27 Z1570 27),Z6330,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2590 u82 82) u98 98),Z7683,(R (R Z2590 u82 82) u98 98),(R (R Z2590 u82 82) u98 98)⟩,Z3317⟩,⟨⟨(R u91 Z971 91),(R Z4852 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z6677,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R Z2778 u38 38),Z7834,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3632⟩⟩,⟨⟨⟨Z186,(R (R Z4012 u8 8) u36 36),Z186,Z186⟩,⟨Z1235,Z5316,Z1235,Z1235⟩,⟨(R u37 Z2285 37),Z7306,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z2980 121)⟩,⟨⟨Z624,(R Z4332 u36 36),Z624,Z624⟩,⟨(R Z1495 u85 85),(R Z5761 u36 36),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2435,(R Z7464 u104 104),Z2435,Z2435⟩,Z3209⟩,⟨⟨Z778,Z4684,Z778,Z778⟩,⟨Z1620,Z6476,Z1620,Z1620⟩,⟨Z2642,(R Z7710 u104 104),Z2642,Z2642⟩,Z3403⟩,⟨⟨Z1021,(R Z4902 u8 8),Z1021,Z1021⟩,⟨(R u101 Z1899 101),Z6775,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R Z2854 u120 120),Z3689⟩⟩,⟨⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),(R Z4084 u36 36),(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨(R Z1330 u10 10),(R Z5379 u36 36),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2333,(R Z7362 u104 104),Z2333,Z2333⟩,Z3100⟩,⟨⟨Z687,Z4452,Z687,Z687⟩,⟨Z1512,Z6006,Z1512,Z1512⟩,⟨Z2451,Z7487,Z2451,Z2451⟩,Z3259⟩,⟨⟨Z810,(R Z4765 u8 8),Z810,Z810⟩,⟨Z1647,Z6499,Z1647,Z1647⟩,⟨Z2677,(R Z7771 u104 104),Z2677,Z2677⟩,Z3489⟩,⟨⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),(R Z5078 u36 36),(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨(R u37 (R u7 Z1974 7) 37),Z6823,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,(R u56 Z2872 56),Z3756⟩⟩,⟨⟨⟨(R u74 Z497 74),Z4156,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1387 91),(R Z5467 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2371,Z7388,Z2371,Z2371⟩,(R u121 Z3150 121)⟩,⟨⟨(R u70 Z712 70),Z4524,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1538,(R Z6262 u104 104),Z1538,Z1538⟩,⟨(R u121 Z2516 121),(R Z7661 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R u56 Z3284 56)⟩,⟨⟨Z829,(R Z4788 u8 8),Z829,Z829⟩,⟨(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R Z6605 u104 104),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7803 u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3563⟩,⟨⟨(R u70 Z1137 70),(R Z5154 u36 36),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u34 Z2122 34),Z6851,(R u34 Z2122 34),(R u34 Z2122 34)⟩,(R u121 Z2931 121),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1152 21),Z5176,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u74 Z2162 74),(R Z6858 u104 104),(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4188,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u91 Z1392 91),(R Z5544 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2379,Z7396,Z2379,Z2379⟩,Z3174⟩,⟨⟨(R u70 Z717 70),Z4552,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1544,Z6285,Z1544,Z1544⟩,⟨Z2541,(R Z7666 u104 104),Z2541,Z2541⟩,Z3297⟩,⟨⟨(R u18 Z898 18),(R Z4807 u8 8),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z6618 u104 104),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u101 Z2732 101),(R Z7808 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3575⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3883,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u56 Z1210 56),Z5265,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u44 Z2229 44),Z6881,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u44 Z583 44),Z4284,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1425 91),(R Z5710 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2416,Z7442,Z2416,Z2416⟩,Z3197⟩,⟨⟨Z757,Z4624,Z757,Z757⟩,⟨(R u91 Z1585 91),Z6343,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2600,(R Z7697 u104 104),Z2600,Z2600⟩,Z3341⟩,⟨⟨(R u91 Z982 91),(R (R Z4863 u8 8) u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1880 37),Z6696,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2802 u120 120),Z7840,(R Z2802 u120 120),(R Z2802 u120 120)⟩,Z3641⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4032 u8 8),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R Z1249 u120 120),Z5341,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u101 Z2307 101),Z7339,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z644 u5 5),Z4372,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1501,(R Z5777 u36 36),Z1501,Z1501⟩,⟨(R u44 Z2440 44),Z7475,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3234⟩,⟨⟨Z787,Z4708,Z787,Z787⟩,⟨Z1629,Z6484,Z1629,Z1629⟩,⟨Z2649,Z7721,Z2649,Z2649⟩,Z3446⟩,⟨⟨Z1034,Z4982,Z1034,Z1034⟩,⟨(R u101 (R u70 Z1941 70) 101),Z6784,(R u101 (R u70 Z1941 70) 101),(R u101 (R u70 Z1941 70) 101)⟩,(R u56 Z2860 56),Z3696⟩⟩,⟨⟨⟨(R u70 Z391 70),Z4104,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u27 Z1368 27),Z5420,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2345,(R Z7371 u104 104),Z2345,Z2345⟩,(R u57 Z3106 57)⟩,⟨⟨Z701,(R Z4476 u36 36),Z701,Z701⟩,⟨Z1518,Z6018,Z1518,Z1518⟩,⟨Z2464,Z7638,Z2464,Z2464⟩,(R u56 Z3266 56)⟩,⟨⟨Z818,(R Z4775 u8 8),Z818,Z818⟩,⟨Z1652,Z6510,Z1652,Z1652⟩,⟨Z2688,Z7782,Z2688,Z2688⟩,Z3510⟩,⟨⟨(R u21 (R u18 Z1096 18) 21),(R Z5117 u36 36),(R u21 (R u18 Z1096 18) 21),(R u21 (R u18 Z1096 18) 21)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6828,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u56 Z2877 56),Z3787⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3862,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1183,Z5199,Z1183,Z1183⟩,⟨(R u44 Z2175 44),(R Z6862 u104 104),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u27 Z518 27),Z4212,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1397 27),(R Z5598 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2386,Z7428,Z2386,Z2386⟩,Z3180⟩,⟨⟨(R u7 Z729 7),(R Z4568 u36 36),(R u7 Z729 7),(R u7 Z729 7)⟩,⟨Z1549,Z6314,Z1549,Z1549⟩,⟨(R u18 Z2554 18),Z7676,(R u18 Z2554 18),(R u18 Z2554 18)⟩,Z3306⟩,⟨⟨(R u18 (R (R Z908 u2 2) u17 17) 18),(R Z4827 u8 8),(R u18 (R (R Z908 u2 2) u17 17) 18),(R u18 (R (R Z908 u2 2) u17 17) 18)⟩,⟨Z1812,(R Z6628 u104 104),Z1812,Z1812⟩,⟨(R Z2748 u85 85),(R Z7812 u104 104),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3603⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),(R Z3984 u8 8),(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨(R u56 Z1219 56),Z5278,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u44 Z2236 44),Z7296,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u74 Z602 74),Z4304,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1429 91),Z5735,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2427,Z7456,Z2427,Z2427⟩,Z3201⟩,⟨⟨(R Z771 u71 71),Z4644,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u91 Z1592 91),Z6458,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2623,Z7702,Z2623,Z2623⟩,Z3359⟩,⟨⟨(R u18 Z1000 18),(R Z4876 u8 8),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R u101 Z1890 101),Z6764,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 Z2810 56),Z7844,(R u56 Z2810 56),(R u56 Z2810 56)⟩,Z3647⟩⟩,⟨⟨⟨(R u70 (R (R Z294 u66 66) u69 69) 70),Z4052,(R u70 (R (R Z294 u66 66) u69 69) 70),(R u70 (R (R Z294 u66 66) u69 69) 70)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5354,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2316 101),(R Z7345 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z668 u69 69),Z4416,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1505,Z5970,Z1505,Z1505⟩,⟨Z2444,Z7479,Z2444,Z2444⟩,Z3241⟩,⟨⟨(R Z799 u8 8),(R Z4752 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1634,Z6488,Z1634,Z1634⟩,⟨Z2656,Z7725,Z2656,Z2656⟩,Z3463⟩,⟨⟨(R Z1038 u82 82),Z5010,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u37 Z1961 37),Z6789,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u56 Z2865 56),Z3745⟩⟩,⟨⟨⟨Z406,Z4124,Z406,Z406⟩,⟨(R u91 Z1379 91),Z5437,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2353 u38 38),(R Z7375 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u70 Z705 70),Z4492,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1528,Z6026,Z1528,Z1528⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z7652 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,(R u56 Z3273 56)⟩,⟨⟨Z822,(R Z4781 u8 8),Z822,Z822⟩,⟨Z1656,Z6525,Z1656,Z1656⟩,⟨(R Z2695 u120 120),Z7786,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3521⟩,⟨⟨(R u21 (R u18 Z1102 18) 21),Z5132,(R u21 (R u18 Z1102 18) 21),(R u21 (R u18 Z1102 18) 21)⟩,⟨(R u121 Z2096 121),Z6834,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u56 Z2881 56),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3873,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1198 u71 71) u85 85),Z5215,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R Z2217 u108 108),Z6872,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u91 Z541 91),Z4244,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1401 27),Z5635,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2395,Z7432,Z2395,Z2395⟩,Z3186⟩,⟨⟨(R u7 Z739 7),(R Z4588 u36 36),(R u7 Z739 7),(R u7 Z739 7)⟩,⟨(R u27 Z1559 27),(R Z6319 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2568,Z7680,Z2568,Z2568⟩,(R Z3314 u120 120)⟩,⟨⟨(R u91 Z964 91),(R Z4840 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1817,Z6663,Z1817,Z1817⟩,⟨(R u56 Z2764 56),(R Z7816 u104 104),(R u56 Z2764 56),(R u56 Z2764 56)⟩,Z3616⟩⟩,⟨⟨⟨Z176,(R Z4000 u8 8),Z176,Z176⟩,⟨Z1230,Z5296,Z1230,Z1230⟩,⟨(R u37 Z2278 37),Z7303,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z616 u108 108),Z4320,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1470,(R Z5754 u36 36),Z1470,Z1470⟩,⟨Z2432,Z7460,Z2432,Z2432⟩,Z3206⟩,⟨⟨(R Z775 u71 71),Z4668,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1603,(R Z6464 u104 104),Z1603,Z1603⟩,⟨Z2632,(R Z7707 u104 104),Z2632,Z2632⟩,Z3386⟩,⟨⟨(R u18 Z1005 18),(R Z4887 u8 8),(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R u101 Z1895 101),(R Z6771 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2824,Z7850,Z2824,Z2824⟩,Z3665⟩⟩,⟨⟨⟨(R u70 (R (R Z298 u66 66) u69 69) 70),Z4072,(R u70 (R (R Z298 u66 66) u69 69) 70),(R u70 (R (R Z298 u66 66) u69 69) 70)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5375 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2325,Z7350,Z2325,Z2325⟩,Z3074⟩,⟨⟨Z674,Z4436,Z674,Z674⟩,⟨Z1509,Z5994,Z1509,Z1509⟩,⟨(R u44 Z2448 44),Z7483,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3251⟩,⟨⟨Z806,(R Z4759 u8 8),Z806,Z806⟩,⟨Z1641,Z6492,Z1641,Z1641⟩,⟨(R u56 Z2665 56),Z7731,(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3472⟩,⟨⟨(R u21 Z1044 21),Z5066,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 (R u7 Z1971 7) 37),Z6818,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,(R u56 Z2869 56),Z3750⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),Z4144,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1383 91),Z5451,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2367,Z7385,Z2367,Z2367⟩,(R u121 Z3143 121)⟩,⟨⟨(R u74 Z709 74),Z4512,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1533,Z6246,Z1533,Z1533⟩,⟨(R (R Z2487 u104 104) u108 108),Z7657,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,(R u56 Z3279 56)⟩,⟨⟨Z826,(R Z4785 u8 8),Z826,Z826⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6586,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2699 u120 120),Z7794,(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3545⟩,⟨⟨Z1110,(R Z5148 u36 36),Z1110,Z1110⟩,⟨Z2112,Z6838,Z2112,Z2112⟩,(R u57 Z2923 57),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3879,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1203,(R Z5237 u36 36),Z1203,Z1203⟩,⟨Z2222,Z6877,Z2222,Z2222⟩,(R u57 Z2948 57)⟩,⟨⟨(R u91 Z557 91),Z4268,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1421 91),(R Z5670 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2406,Z7438,Z2406,Z2406⟩,Z3193⟩,⟨⟨Z747,Z4604,Z747,Z747⟩,⟨(R u27 Z1571 27),Z6338,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2591 u82 82) u98 98),Z7684,(R (R Z2591 u82 82) u98 98),(R (R Z2591 u82 82) u98 98)⟩,Z3319⟩,⟨⟨(R u91 Z973 91),(R Z4853 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z1867 u98 98) u104 104),Z6678,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2788,Z7835,Z2788,Z2788⟩,Z3633⟩⟩,⟨⟨⟨Z187,(R Z4016 u8 8),Z187,Z187⟩,⟨Z1238,(R Z5317 u36 36),Z1238,Z1238⟩,⟨(R u37 Z2291 37),Z7332,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z2981 121)⟩,⟨⟨Z637,Z4336,Z637,Z637⟩,⟨Z1496,(R Z5771 u36 36),Z1496,Z1496⟩,⟨(R u44 Z2436 44),(R Z7465 u104 104),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3210⟩,⟨⟨Z780,Z4688,Z780,Z780⟩,⟨Z1621,Z6478,Z1621,Z1621⟩,⟨Z2644,(R Z7711 u104 104),Z2644,Z2644⟩,Z3408⟩,⟨⟨Z1022,Z4910,Z1022,Z1022⟩,⟨(R u101 Z1901 101),Z6776,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R Z2855 u120 120),Z3690⟩⟩,⟨⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),Z4088,(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨(R u74 Z1345 74),(R Z5381 u36 36),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2335,Z7365,Z2335,Z2335⟩,(R Z3101 u108 108)⟩,⟨⟨(R Z694 u10 10),Z4460,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1513,Z6010,Z1513,Z1513⟩,⟨(R u44 Z2452 44),Z7488,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3260⟩,⟨⟨Z811,(R Z4766 u8 8),Z811,Z811⟩,⟨Z1648,(R Z6501 u104 104),Z1648,Z1648⟩,⟨Z2681,(R Z7772 u104 104),Z2681,Z2681⟩,Z3491⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R Z5092 u36 36),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1995 101),Z6824,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u56 Z2873 56),Z3757⟩⟩,⟨⟨⟨(R u74 Z498 74),Z4160,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1388 91),Z5491,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2374,Z7390,Z2374,Z2374⟩,Z3155⟩,⟨⟨Z713,Z4528,Z713,Z713⟩,⟨Z1539,(R Z6263 u104 104),Z1539,Z1539⟩,⟨(R u121 Z2523 121),(R Z7662 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3291⟩,⟨⟨(R u65 Z872 65),(R (R Z4789 u8 8) u36 36),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R Z6606 u104 104),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7804 u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3564⟩,⟨⟨(R u70 Z1141 70),(R Z5155 u36 36),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u44 (R u34 Z2128 34) 44),Z6853,(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,(R u121 Z2932 121),Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3859,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1158 7),Z5177,(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6859 u104 104),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4192,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u91 Z1393 91),Z5571,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2380,Z7423,Z2380,Z2380⟩,Z3176⟩,⟨⟨Z724,(R Z4556 u36 36),Z724,Z724⟩,⟨Z1545,Z6302,Z1545,Z1545⟩,⟨(R u34 Z2547 34),Z7673,(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3300⟩,⟨⟨(R u18 Z901 18),(R Z4815 u8 8),(R u18 Z901 18),(R u18 Z901 18)⟩,⟨Z1799,(R Z6620 u104 104),Z1799,Z1799⟩,⟨(R u101 Z2734 101),(R Z7809 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3579⟩⟩,⟨⟨⟨Z141,Z3884,Z141,Z141⟩,⟨Z1212,(R Z5269 u36 36),Z1212,Z1212⟩,⟨(R u44 Z2230 44),Z6882,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u74 Z592 74),Z4288,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1426 91),(R Z5711 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2417,Z7443,Z2417,Z2417⟩,Z3198⟩,⟨⟨Z760,Z4628,Z760,Z760⟩,⟨(R u91 Z1586 91),Z6450,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2606,Z7699,Z2606,Z2606⟩,Z3351⟩,⟨⟨Z989,(R Z4869 u8 8),Z989,Z989⟩,⟨(R u37 Z1885 37),Z6701,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2803 u120 120),Z7841,(R Z2803 u120 120),(R Z2803 u120 120)⟩,Z3642⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z4040 u8 8),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R Z1250 u120 120),Z5350,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u101 Z2310 101),Z7340,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z647,Z4380,Z647,Z647⟩,⟨Z1502,Z5829,Z1502,Z1502⟩,⟨(R u44 Z2441 44),Z7476,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3236⟩,⟨⟨Z789,Z4724,Z789,Z789⟩,⟨Z1630,Z6485,Z1630,Z1630⟩,⟨Z2651,Z7722,Z2651,Z2651⟩,Z3447⟩,⟨⟨Z1035,Z4988,Z1035,Z1035⟩,⟨Z1958,(R Z6785 u104 104),Z1958,Z1958⟩,(R u56 Z2861 56),Z3739⟩⟩,⟨⟨⟨(R u70 Z393 70),Z4112,(R u70 Z393 70),(R u70 Z393 70)⟩,⟨(R u27 Z1371 27),(R Z5421 u36 36),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2348,(R Z7372 u104 104),Z2348,Z2348⟩,(R u57 Z3112 57)⟩,⟨⟨(R u74 (R u70 Z702 70) 74),Z4480,(R u74 (R u70 Z702 70) 74),(R u74 (R u70 Z702 70) 74)⟩,⟨Z1519,Z6021,Z1519,Z1519⟩,⟨Z2465,Z7640,Z2465,Z2465⟩,Z3268⟩,⟨⟨Z819,(R Z4776 u8 8),Z819,Z819⟩,⟨Z1653,Z6521,Z1653,Z1653⟩,⟨Z2689,Z7783,Z2689,Z2689⟩,Z3512⟩,⟨⟨(R u21 Z1097 21),Z5120,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u57 Z2067 57),Z6830,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u56 Z2878 56),Z3792⟩⟩⟩,⟨⟨⟨⟨Z88,Z3864,Z88,Z88⟩,⟨(R (R Z1195 u71 71) u85 85),Z5208,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨Z2207,Z6869,Z2207,Z2207⟩,(R u121 Z2941 121)⟩,⟨⟨(R u27 Z522 27),(R Z4216 u36 36),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1398 27),Z5601,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2388,Z7429,Z2388,Z2388⟩,Z3181⟩,⟨⟨(R u7 Z732 7),(R Z4572 u36 36),(R u7 Z732 7),(R u7 Z732 7)⟩,⟨Z1551,Z6315,Z1551,Z1551⟩,⟨(R u34 (R u18 Z2557 18) 34),Z7677,(R u34 (R u18 Z2557 18) 34),(R u34 (R u18 Z2557 18) 34)⟩,Z3309⟩,⟨⟨(R u27 Z941 27),(R Z4829 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1813,Z6654,Z1813,Z1813⟩,⟨Z2753,(R Z7813 u104 104),Z2753,Z2753⟩,Z3613⟩⟩,⟨⟨⟨Z172,(R Z3988 u8 8),Z172,Z172⟩,⟨(R Z1222 u8 8),Z5282,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 Z2239 44),Z7298,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u74 Z603 74),Z4308,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1430 91),Z5736,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2429,Z7457,Z2429,Z2429⟩,Z3202⟩,⟨⟨(R Z772 u71 71),Z4648,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u91 Z1596 91),Z6459,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2626,Z7703,Z2626,Z2626⟩,Z3382⟩,⟨⟨(R u18 Z1001 18),(R Z4882 u8 8),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u101 Z1891 101),Z6767,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 Z2811 56),Z7846,(R u56 Z2811 56),(R u56 Z2811 56)⟩,Z3651⟩⟩,⟨⟨⟨(R u70 (R (R Z295 u66 66) u69 69) 70),Z4056,(R u70 (R (R Z295 u66 66) u69 69) 70),(R u70 (R (R Z295 u66 66) u69 69) 70)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5363 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2317 101),Z7347,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z669 u69 69),Z4424,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1506,Z5982,Z1506,Z1506⟩,⟨Z2445,Z7480,Z2445,Z2445⟩,Z3245⟩,⟨⟨(R Z801 u8 8),(R Z4754 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1635,Z6489,Z1635,Z1635⟩,⟨(R u56 Z2658 56),Z7726,(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3469⟩,⟨⟨(R Z1039 u82 82),Z5059,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u37 (R u7 Z1962 7) 37),Z6790,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,(R u56 Z2866 56),Z3746⟩⟩,⟨⟨⟨(R Z429 u10 10),Z4128,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u91 Z1380 91),Z5440,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2354 u38 38),(R Z7376 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u70 Z706 70),Z4496,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1529,Z6233,Z1529,Z1529⟩,⟨(R (R Z2483 u104 104) u108 108),Z7654,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,(R u56 Z3275 56)⟩,⟨⟨Z823,(R Z4782 u8 8),Z823,Z823⟩,⟨Z1657,Z6526,Z1657,Z1657⟩,⟨(R Z2696 u120 120),Z7788,(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3522⟩,⟨⟨(R u21 Z1104 21),(R Z5138 u36 36),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u121 Z2102 121),Z6835,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u56 Z2884 56),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3874,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1199 u71 71),Z5216,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R Z2219 u108 108),Z6874,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u91 Z544 91),Z4252,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1402 27),Z5636,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2401,Z7433,Z2401,Z2401⟩,Z3187⟩,⟨⟨Z740,Z4592,Z740,Z740⟩,⟨(R u27 Z1560 27),(R Z6320 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2578,Z7681,Z2578,Z2578⟩,(R Z3315 u120 120)⟩,⟨⟨(R u91 Z967 91),(R Z4842 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1854,Z6664,Z1854,Z1854⟩,⟨(R u56 Z2766 56),(R Z7817 u104 104),(R u56 Z2766 56),(R u56 Z2766 56)⟩,Z3619⟩⟩,⟨⟨⟨Z184,(R Z4004 u8 8),Z184,Z184⟩,⟨Z1232,Z5297,Z1232,Z1232⟩,⟨(R u37 Z2281 37),Z7304,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z2978 121)⟩,⟨⟨Z618,Z4324,Z618,Z618⟩,⟨Z1483,(R Z5755 u36 36),Z1483,Z1483⟩,⟨Z2433,(R Z7462 u104 104),Z2433,Z2433⟩,Z3207⟩,⟨⟨(R Z776 u71 71),Z4672,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1606,Z6470,Z1606,Z1606⟩,⟨Z2639,(R Z7708 u104 104),Z2639,Z2639⟩,Z3388⟩,⟨⟨Z1008,(R Z4888 u8 8),Z1008,Z1008⟩,⟨(R u101 Z1896 101),Z6773,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2850,Z7852,Z2850,Z2850⟩,Z3668⟩⟩,⟨⟨⟨(R u7 Z319 7),Z4076,(R u7 Z319 7),(R u7 Z319 7)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5376 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2329,Z7351,Z2329,Z2329⟩,Z3089⟩,⟨⟨Z675,Z4440,Z675,Z675⟩,⟨Z1510,(R Z5998 u104 104),Z1510,Z1510⟩,⟨Z2449,Z7484,Z2449,Z2449⟩,Z3257⟩,⟨⟨Z808,(R Z4761 u8 8),Z808,Z808⟩,⟨Z1642,Z6497,Z1642,Z1642⟩,⟨Z2675,Z7732,Z2675,Z2675⟩,Z3475⟩,⟨⟨(R u21 Z1057 21),Z5076,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u37 Z1972 37),Z6820,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u56 Z2870 56),Z3752⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4148,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1384 91),Z5457,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2368,Z7386,Z2368,Z2368⟩,(R u121 Z3144 121)⟩,⟨⟨(R u74 Z710 74),(R Z4516 u36 36),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1535,Z6250,Z1535,Z1535⟩,⟨(R u57 Z2490 57),Z7658,(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R u56 Z3281 56)⟩,⟨⟨Z827,(R Z4786 u8 8),Z827,Z827⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6590,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2700,Z7795,Z2700,Z2700⟩,Z3546⟩,⟨⟨(R u18 Z1113 18),(R Z5150 u36 36),(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨Z2117,(R Z6848 u104 104),Z2117,Z2117⟩,(R u57 Z2929 57),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3880,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u56 Z1205 56),Z5247,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u44 Z2224 44),Z6878,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u91 Z558 91),Z4272,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1422 91),Z5675,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2411,Z7439,Z2411,Z2411⟩,Z3194⟩,⟨⟨Z751,Z4612,Z751,Z751⟩,⟨(R u27 Z1572 27),Z6340,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2592 u82 82) u98 98),Z7685,(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,Z3321⟩,⟨⟨(R u91 Z977 91),(R Z4857 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1868 u98 98) u108 108),Z6680,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2797,Z7836,Z2797,Z2797⟩,Z3635⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4020 u8 8),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1239,Z5328,Z1239,Z1239⟩,⟨(R u37 Z2296 37),Z7334,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z639 u5 5),Z4348,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1498 u85 85),(R Z5772 u36 36),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2437,(R Z7466 u104 104),Z2437,Z2437⟩,Z3211⟩,⟨⟨Z781,Z4692,Z781,Z781⟩,⟨Z1622,Z6481,Z1622,Z1622⟩,⟨Z2646,Z7718,Z2646,Z2646⟩,Z3441⟩,⟨⟨Z1025,Z4914,Z1025,Z1025⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6777,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R Z2856 u120 120),Z3691⟩⟩,⟨⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),Z4092,(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨(R u74 Z1352 74),Z5403,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2336,Z7366,Z2336,Z2336⟩,(R Z3102 u108 108)⟩,⟨⟨(R u74 Z698 74),Z4464,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1515,Z6012,Z1515,Z1515⟩,⟨(R u44 Z2453 44),Z7634,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3263⟩,⟨⟨Z812,(R Z4770 u8 8),Z812,Z812⟩,⟨Z1649,(R Z6502 u104 104),Z1649,Z1649⟩,⟨Z2682,(R Z7773 u104 104),Z2682,Z2682⟩,Z3495⟩,⟨⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z5096,(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R u101 Z1996 101),Z6825,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u56 Z2874 56),Z3763⟩⟩,⟨⟨⟨(R u74 Z501 74),Z4164,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1389 91),Z5510,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2376,Z7392,Z2376,Z2376⟩,Z3158⟩,⟨⟨(R u74 (R u70 Z714 70) 74),Z4532,(R u74 (R u70 Z714 70) 74),(R u74 (R u70 Z714 70) 74)⟩,⟨Z1540,(R Z6264 u104 104),Z1540,Z1540⟩,⟨(R u121 Z2529 121),(R Z7663 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3293⟩,⟨⟨(R (R Z878 u82 82) u85 85),(R Z4792 u8 8),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R Z6607 u104 104),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z7805 u104 104),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3570⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z5158,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u44 (R u34 Z2131 34) 44),Z6854,(R u44 (R u34 Z2131 34) 44),(R u44 (R u34 Z2131 34) 44)⟩,(R u121 Z2933 121),Z3840⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27597 ok27597)
