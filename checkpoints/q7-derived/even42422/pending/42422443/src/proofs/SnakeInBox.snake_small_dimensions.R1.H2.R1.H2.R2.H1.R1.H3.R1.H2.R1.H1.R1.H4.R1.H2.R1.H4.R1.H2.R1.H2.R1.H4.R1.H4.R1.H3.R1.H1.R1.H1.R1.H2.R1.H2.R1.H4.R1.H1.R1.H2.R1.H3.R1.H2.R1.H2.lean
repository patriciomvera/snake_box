import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s28605 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342703) (lf 57349) (lf 57349)) (node (lf 15503532199) (lf 6862972508620426952734) (lf 15503532199) (lf 15503532199)) (node (lf 1925315) (lf 7674737322161552801800) (lf 1925315) (lf 1925315)) (lf 1974481)) (node (node (lf 1417373) (lf 1135014318951071772) (lf 1417373) (lf 1417373)) (node (lf 1098981675520925874) (lf 7822230230848925761582) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14832803989) (lf 87970862596116) (lf 14832803989) (lf 14832803989)) (lf 9372081034554964132026)) (node (node (lf 14429659287) (lf 1008913530995081268) (lf 14429659287) (lf 14429659287)) (node (lf 68723570810909) (lf 806232304161914900) (lf 68723570810909) (lf 68723570810909)) (node (lf 9298154428528259072156) (lf 8707854082677108604960) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3293449)) (node (node (lf 121508719730837) (lf 1135033563021803622) (lf 121508719730837) (lf 121508719730837)) (node (lf 1728707) (lf 1062957276212330564) (lf 1728707) (lf 1728707)) (lf 131956832010408) (lf 3375425))) (node (node (node (lf 873787397950718084) (lf 3187075) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 19999309870) (lf 9297969753449839362088) (lf 19999309870) (lf 19999309870)) (node (lf 5436465167) (lf 7305577264003856629774) (lf 5436465167) (lf 5436465167)) (lf 2056371)) (node (node (lf 1319055) (lf 1135014319085289502) (lf 1319055) (lf 1319055)) (node (lf 1564851) (lf 806229004821676040) (lf 1564851) (lf 1564851)) (node (lf 14430150809) (lf 8707800032884510294036) (lf 14430150809) (lf 14430150809)) (lf 16980549869)) (node (node (lf 10805780629) (lf 1135014320964337722) (lf 10805780629) (lf 10805780629)) (node (lf 139101174472861) (lf 806232304564568090) (lf 139101174472861) (lf 139101174472861)) (node (lf 7181475939) (lf 8117459212916736180292) (lf 7181475939) (lf 7181475939)) (lf 3408153)) (node (node (lf 855771900802187414) (lf 6420178592157042720796) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 56630687899719) (lf 1112510068198965328) (lf 56630687899719) (lf 56630687899719)) (lf 1941613) (lf 3162443))) (node (node (node (lf 1543577607) (lf 878294296514854936) (lf 1543577607) (lf 1543577607)) (node (lf 131403384938639) (lf 900815594529030190) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513262256791076936) (lf 87970459942926) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16980549845)) (node (node (lf 10403111059) (lf 1134999473396146216) (lf 10403111059) (lf 10403111059)) (node (lf 8120705081) (lf 9127223304) (lf 8120705081) (lf 8120705081)) (node (lf 6241869851) (lf 107762474844186) (lf 6241869851) (lf 6241869851)) (lf 17114816751)) (node (node (lf 102815008792731) (lf 1035937878545055816) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341791) (lf 1112503467907874848) (lf 4228341791) (lf 4228341791)) (node (lf 16443613413) (lf 8707800060372300988486) (lf 16443613413) (lf 16443613413)) (lf 3178789)) (node (node (lf 10625756967207516209176) (lf 94568469954588) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1477220814650114056) (lf 7305550239107557474312) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 9298240007368015970476) (lf 3473751))) (node (node (node (lf 9740061028098481635332) (lf 1144021517937393688) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1466419) (lf 1144016571477246010) (lf 1466419) (lf 1466419)) (node (lf 8043744303020015894674) (lf 8781541969884674048014) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2056315)) (node (node (lf 99516071190661) (lf 139651064365182) (lf 99516071190661) (lf 99516071190661)) (node (lf 138001394393243) (lf 1112477078420455438) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332555767837) (lf 8781496943784004911136) (lf 53332555767837) (lf 53332555767837)) (lf 139654889996480)) (node (node (lf 51131384569877) (lf 117660831383638) (lf 51131384569877) (lf 51131384569877)) (node (lf 4362592317) (lf 1112510066856788028) (lf 4362592317) (lf 4362592317)) (lf 131407143297191) (lf 3326257)) (node (node (lf 8265006124671624773784) (lf 7822320292945868685340) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1646729) (lf 8707556831907562078216) (lf 1646729) (lf 1646729)) (lf 8855513644349823500462) (lf 3359079)))) (node (node (node (node (lf 548883) (lf 3391859) (lf 548883) (lf 548883)) (node (lf 15503515783) (lf 837764099965665320) (lf 15503515783) (lf 15503515783)) (node (lf 14832771277) (lf 8117504215927661133832) (lf 14832771277) (lf 14832771277)) (lf 1007699)) (node (node (lf 1215997190170861574) (lf 878297595452440606) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 516153) (lf 8855274923874838855732) (lf 516153) (lf 516153)) (node (lf 134705007206597) (lf 8117414150532183326740) (lf 134705007206597) (lf 134705007206597)) (lf 68726792364093)) (node (node (lf 13745439023113) (lf 107214464286772) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115557187765) (lf 891811142442729492) (lf 106115557187765) (lf 106115557187765)) (node (lf 193520556802128) (lf 8781713116566119088160) (lf 193520556802128) (lf 193520556802128)) (lf 3244303)) (node (node (lf 18144022454295) (lf 1144046259834699888) (lf 18144022454295) (lf 18144022454295)) (node (lf 46734143692805) (lf 1112503470458011718) (lf 46734143692805) (lf 46734143692805)) (lf 7315742819) (lf 3522881))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 15839232173) (lf 837761897721184296) (lf 15839232173) (lf 15839232173)) (node (lf 14027448519) (lf 5903651735997144842254) (lf 14027448519) (lf 14027448519)) (lf 2007157)) (node (node (lf 1712265) (lf 878297596123529256) (lf 1712265) (lf 1712265)) (node (lf 1564823) (lf 846775145363636232) (lf 1564823) (lf 1564823)) (node (lf 15101239497) (lf 8781641052375011262484) (lf 15101239497) (lf 15101239497)) (lf 16980484285)) (node (node (lf 10805780617) (lf 963877535526600768) (lf 10805780617) (lf 10805780617)) (node (lf 139100905906333) (lf 936847139119169562) (lf 139100905906333) (lf 139100905906333)) (node (lf 15504007331) (lf 8117504248913009967172) (lf 15504007331) (lf 15504007331)) (lf 3195163)) (node (node (lf 1318945) (lf 6641584557038233780252) (lf 1318945) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 16577593424) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1639378441399517284) (lf 3342667))) (node (node (node (lf 2617368583) (lf 878300893584719896) (lf 2617368583) (lf 2617368583)) (node (lf 130853629116558) (lf 864790096044884020) (lf 130853629116558) (lf 130853629116558)) (node (lf 16174948559) (lf 8117414147233648443406) (lf 16174948559) (lf 16174948559)) (lf 16443416757)) (node (node (lf 46732801122323) (lf 107214464712756) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953526453) (lf 1062947927477813256) (lf 12953526453) (lf 12953526453)) (node (lf 14832853203) (lf 8117504225823265783834) (lf 14832853203) (lf 14832853203)) (lf 17114833137)) (node (node (lf 981886983818403986) (lf 1144024269602144328) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8523341855) (lf 12013797408) (lf 8523341855) (lf 8523341855)) (node (lf 1892455) (lf 8781641079862801956934) (lf 1892455) (lf 1892455)) (lf 3309861)) (node (node (lf 10805829785) (lf 7084333436405832597532) (lf 10805829785) (lf 10805829785)) (node (lf 110514274869385) (lf 8707502788712033533960) (lf 110514274869385) (lf 110514274869385)) (lf 69826572574823) (lf 3178845))) (node (node (node (lf 9740205152083657170948) (lf 878297595318222876) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1482931) (lf 1135017068803883080) (lf 1482931) (lf 1482931)) (node (lf 51132995510293) (lf 120955809267726) (lf 51132995510293) (lf 51132995510293)) (lf 8389615675)) (node (node (lf 7822122132367603810436) (lf 954870335063883822) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1126003273486450842) (lf 891811142040076302) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 12839366271999406669852) (lf 107762877497376) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3195139)) (node (node (lf 103914386186389) (lf 1035951072684589152) (lf 103914386186389) (lf 103914386186389)) (node (lf 11806208975238779568160) (lf 16577429564) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 15504023721) (lf 3522869)) (node (node (lf 160532187643908) (lf 9298113862040845713436) (lf 160532187643908) (lf 160532187643908)) (node (lf 745539) (lf 7674566185375712411656) (lf 745539) (lf 745539)) (lf 62129856946257) (lf 3506535)))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 1335429) (lf 1335429)) (node (lf 466985) (lf 1144008874627416104) (lf 466985) (lf 466985)) (node (lf 15906480325) (lf 120955406614536) (lf 15906480325) (lf 15906480325)) (lf 2056437)) (node (node (lf 9961593105864873598982) (lf 900827138461597726) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 516119) (lf 1035945570093285462) (lf 516119) (lf 516119)) (node (lf 1761367) (lf 8117450179329202356244) (lf 1761367) (lf 1761367)) (lf 14020088513050138345532)) (node (node (lf 10330428900450345598996) (lf 900827140340645946) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 103916399599773) (lf 990890334245060628) (lf 103916399599773) (lf 103916399599773)) (node (lf 15101305041) (lf 8781532987974186729532) (lf 15101305041) (lf 15101305041)) (lf 3391763)) (node (node (lf 17044242358287) (lf 6198808653873847435288) (lf 17044242358287) (lf 17044242358287)) (node (lf 11953940565910645915652) (lf 13288128563) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 909419) (lf 3227973))) (node (node (node (lf 1122437) (lf 3383707) (lf 1122437) (lf 1122437)) (node (lf 385039) (lf 9298023796645367906344) (lf 385039) (lf 385039)) (node (lf 13893165199) (lf 8117261024846317568014) (lf 13893165199) (lf 13893165199)) (lf 8121131061)) (node (node (lf 1812111379) (lf 900827139132686376) (lf 1812111379) (lf 1812111379)) (node (lf 2023575) (lf 891787497708085256) (lf 2023575) (lf 2023575)) (node (lf 123159665344712) (lf 7231844337501482516506) (lf 123159665344712) (lf 123159665344712)) (lf 139104664395965)) (node (node (lf 1269787) (lf 1080971125838446656) (lf 1269787) (lf 1269787)) (node (lf 9298010295745849426076) (lf 1071955127940530202) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6778806341) (lf 120959433146436) (lf 6778806341) (lf 6778806341)) (lf 3326235)) (node (node (lf 35736342749209) (lf 8264898035527627112476) (lf 35736342749209) (lf 35736342749209)) (node (lf 8486430125394151096454) (lf 15839158380) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 139104396091621) (lf 3293521))) (node (node (node (lf 9597689991) (lf 954870333587488792) (lf 9597689991) (lf 9597689991)) (node (lf 7583686697) (lf 1135006073687605300) (lf 7583686697) (lf 7583686697)) (node (lf 8855446076609906966728) (lf 8117450176030667472910) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 974951)) (node (node (lf 46732801187861) (lf 116561320181844) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526425) (lf 1071931486091722760) (lf 12953526425) (lf 12953526425)) (node (lf 16846119067) (lf 8707854079378573721626) (lf 16846119067) (lf 16846119067)) (lf 17114734785)) (node (node (lf 33537319477275) (lf 1080980471888609364) (lf 33537319477275) (lf 33537319477275)) (node (lf 17114341567) (lf 1062947929088426016) (lf 17114341567) (lf 17114341567)) (node (lf 13208400238163494748198) (lf 120960238452816) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3244331)) (node (node (lf 15100813471) (lf 7822230220953321111580) (lf 15100813471) (lf 15100813471)) (node (lf 13490512009) (lf 7674512142180183867400) (lf 13490512009) (lf 13490512009)) (lf 61029808201775) (lf 3293533))) (node (node (node (lf 13490004101) (lf 900827138327379996) (lf 13490004101) (lf 13490004101)) (node (lf 1482805) (lf 1026943871886327904) (lf 1482805) (lf 1482805)) (node (lf 12544308434414017740820) (lf 130851414065166) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16980599019)) (node (node (lf 7822230220957885309060) (lf 1035935128356700206) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35738222026781) (lf 16577052686) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103322218709) (lf 8117459193125526880288) (lf 139103322218709) (lf 139103322218709)) (lf 3318163)) (node (node (lf 121508719730843) (lf 1144037463741677664) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953559201) (lf 1112497972765573188) (lf 12953559201) (lf 12953559201)) (lf 16175112393) (lf 3522871)) (node (node (lf 1368103) (lf 9371954881531346681884) (lf 1368103) (lf 1368103)) (node (lf 1695949) (lf 103363220307976) (lf 1695949) (lf 1695949)) (lf 1657386792662171728) (lf 3244397)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 12416524425) (lf 7379508369780556333096) (lf 12416524425) (lf 12416524425)) (node (lf 1941709) (lf 130851011411976) (lf 1941709) (lf 1941709)) (lf 2056439)) (node (node (lf 11745353871) (lf 1026927928028200990) (lf 11745353871) (lf 11745353871)) (node (lf 1564857) (lf 1112467182413004808) (lf 1564857) (lf 1564857)) (node (lf 14430036119) (lf 108861583835156) (lf 14430036119) (lf 14430036119)) (lf 16980598973)) (node (node (lf 84122774184073) (lf 1026927929907249210) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115557138589) (lf 1062947928283119636) (lf 106115557138589) (lf 106115557138589)) (node (lf 15101304993) (lf 120958896275516) (lf 15101304993) (lf 15101304993)) (lf 3277077)) (node (node (lf 10551816850933027127310) (lf 783720903363379224) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 8412670170696942895236) (lf 1062958375723958342) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906726115) (lf 3162439))) (node (node (node (lf 1613957) (lf 3506559) (lf 1613957) (lf 1613957)) (node (lf 7449468943) (lf 1144006672785539112) (lf 7449468943) (lf 7449468943)) (node (lf 53331750412361) (lf 6936696425724523053070) (lf 53331750412361) (lf 53331750412361)) (lf 7852564565)) (node (node (lf 82814444134824463330082835) (lf 1026927928699289640) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3825639449) (lf 1112503466297262088) (lf 3825639449) (lf 3825639449)) (node (lf 123159531028632) (lf 7231970438291049119770) (lf 123159531028632) (lf 123159531028632)) (lf 1720444884832141422)) (node (node (lf 32437673615379) (lf 954873085252239432) (lf 32437673615379) (lf 32437673615379)) (node (lf 4362592303) (lf 1112496870838009888) (lf 4362592303) (lf 4362592303)) (node (lf 7852564549) (lf 130855037943876) (lf 7852564549) (lf 7852564549)) (lf 3211553)) (node (node (lf 53328528777241) (lf 837764099160358940) (lf 53328528777241) (lf 53328528777241)) (node (lf 44535120453701) (lf 5460875831733246869512) (lf 44535120453701) (lf 44535120453701)) (lf 130307497500845) (lf 3539285))) (node (node (node (lf 13355901063) (lf 1035935126880305176) (lf 13355901063) (lf 13355901063)) (node (lf 1369155863667130408) (lf 1026922981165400122) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 5839151123) (lf 7674737325460087685134) (lf 5839151123) (lf 5839151123)) (lf 2023639)) (node (node (lf 83418980840616371656237060) (lf 126456924831846) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4094124059) (lf 1112473779885522958) (lf 4094124059) (lf 4094124059)) (node (lf 68725987057755) (lf 7231970441589584003104) (lf 68725987057755) (lf 68725987057755)) (lf 16980385985)) (node (node (lf 51131384569883) (lf 1008923977362178134) (lf 51131384569883) (lf 51131384569883)) (node (lf 12819226783) (lf 882808893070671932) (lf 12819226783) (lf 12819226783)) (node (lf 16040911047) (lf 8781713142954398154832) (lf 16040911047) (lf 16040911047)) (lf 3178801)) (node (node (lf 12953329817) (lf 8264979100320919928860) (lf 12953329817) (lf 12953329817)) (node (lf 1646789) (lf 8781316786604770230280) (lf 1646789) (lf 1646789)) (lf 132507192058031) (lf 3440993))) (node (node (node (lf 13490266249) (lf 1026927927893983260) (lf 13490266249) (lf 13490266249)) (node (lf 93091568025198314593337364) (lf 138550008840312) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330785989) (lf 8117261028144852451348) (lf 121510330785989) (lf 121510330785989)) (lf 17114816731)) (node (node (lf 5838659603) (lf 878304193998700596) (lf 5838659603) (lf 5838659603)) (node (lf 68723570860061) (lf 1071934784626606094) (lf 68723570860061) (lf 68723570860061)) (node (lf 9298167940976811344076) (lf 8117504229121800667168) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3383707)) (node (node (lf 14832378013) (lf 1135032463510175844) (lf 14832378013) (lf 14832378013)) (node (lf 565315) (lf 990899682174271556) (lf 565315) (lf 565315)) (lf 131956832239816) (lf 3195197)) (node (node (lf 6912532487) (lf 774711505487986718) (lf 6912532487) (lf 6912532487)) (node (lf 1695939) (lf 8117450172732132589576) (lf 1695939) (lf 1695939)) (lf 16175194321) (lf 3162479))))) (node (node (node (node (node (lf 155653) (lf 3441009) (lf 155653) (lf 155653)) (node (lf 15503515811) (lf 8855220868584682405918) (lf 15503515811) (lf 15503515811)) (node (lf 1925339) (lf 108860778528776) (lf 1925339) (lf 1925339)) (lf 1007733)) (node (node (lf 112161730035844) (lf 1144021518205829148) (lf 112161730035844) (lf 112161730035844)) (node (lf 9002857885867424759956) (lf 7084387489496965791790) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443416773) (lf 8707583860102396117012) (lf 16443416773) (lf 16443416773)) (lf 2072701)) (node (node (lf 14429708439) (lf 1026927929504596020) (lf 14429708439) (lf 14429708439)) (node (lf 11658900736126696767540) (lf 846775146168942612) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 9298167940976408625308) (lf 8781641058972081029152) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3326217)) (node (node (lf 14832607389) (lf 1144040762276560998) (lf 14832607389) (lf 14832607389)) (node (lf 1859779) (lf 1071964475467087940) (lf 1859779) (lf 1859779)) (lf 131956697792680) (lf 3408193))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 163834346553390) (lf 9371756729744811786280) (lf 163834346553390) (lf 163834346553390)) (node (lf 7449731143) (lf 8117234003248553295886) (lf 7449731143) (lf 7449731143)) (lf 1859763)) (node (node (lf 1712271) (lf 1144021518340046878) (lf 1712271) (lf 1712271)) (node (lf 1466535) (lf 1112473779482869768) (lf 1466535) (lf 1466535)) (node (lf 15101255881) (lf 8781587009179482718228) (lf 15101255881) (lf 15101255881)) (lf 16980549853)) (node (node (lf 101715094446217) (lf 1144021520219095098) (lf 101715094446217) (lf 101715094446217)) (node (lf 103915996946589) (lf 846775146571595802) (lf 103915996946589) (lf 103915996946589)) (node (lf 15504023779) (lf 108864805060676) (lf 15504023779) (lf 15504023779)) (lf 3424537)) (node (node (lf 855771900802187406) (lf 9297870667660967264284) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 56629748359175) (lf 13959299123) (lf 56629748359175) (lf 56629748359175)) (lf 68727060930661) (lf 3195211))) (node (node (node (lf 2617319431) (lf 94568201084952) (lf 2617319431) (lf 2617319431)) (node (lf 131404458745999) (lf 954858790057574446) (lf 131404458745999) (lf 131404458745999)) (node (lf 1513271052884099144) (lf 8707583856803861233678) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 16980549813)) (node (node (lf 1220629) (lf 1135014319756378152) (lf 1220629) (lf 1220629)) (node (lf 3825541145) (lf 12013600776) (lf 3825541145) (lf 3825541145)) (node (lf 6107586587) (lf 8707745992987516633114) (lf 6107586587) (lf 6107586587)) (lf 17114816703)) (node (node (lf 837756402579759250) (lf 1080973874818842696) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8523341883) (lf 990879885126164512) (lf 8523341883) (lf 8523341883)) (node (lf 15906676933) (lf 8781587036667273412678) (lf 15906676933) (lf 15906676933)) (lf 3195173)) (node (node (lf 10805829789) (lf 1135001674567352348) (lf 10805829789) (lf 10805829789)) (node (lf 1477224663142137864) (lf 7674485120582419595272) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 9298226494919463764140) (lf 3490135))) (node (node (node (lf 9740205143286557491204) (lf 878288799225069596) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 434227) (lf 900825490133680192) (lf 434227) (lf 434227)) (node (lf 1744981) (lf 8117504219226196017166) (lf 1744981) (lf 1744981)) (lf 8523849851)) (node (node (lf 117110136316053) (lf 878300895061114926) (lf 117110136316053) (lf 117110136316053)) (node (lf 855787295844221082) (lf 846775145766289422) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 68725987057693) (lf 7305793446681575456800) (lf 68725987057693) (lf 68725987057693)) (lf 139654084690112)) (node (node (lf 88521223397525) (lf 1135024766928781398) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362592289) (lf 12616958003) (lf 4362592289) (lf 4362592289)) (lf 9076870067985174806694) (lf 3391797)) (node (node (lf 15235080355) (lf 8265042150715703230492) (lf 15235080355) (lf 15235080355)) (node (lf 647235) (lf 8781343808202534502408) (lf 647235) (lf 647235)) (lf 9372026984762365821102) (lf 3408231)))) (node (node (node (node (lf 1161964988953313284) (lf 3424627) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 8486285992611741450374) (lf 864785697729937448) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15906513101) (lf 114358336749576) (lf 15906513101) (lf 15906513101)) (lf 811091)) (node (node (lf 1216014782356905990) (lf 878300893987373086) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 466983) (lf 8412580087702768582708) (lf 466983) (lf 466983)) (node (lf 121510330671253) (lf 103364025614356) (lf 121510330671253) (lf 121510330671253)) (lf 14020088513050675347548)) (node (node (lf 18143619768329) (lf 1135014320561684532) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115557187757) (lf 936847138716516372) (lf 106115557187757) (lf 106115557187757)) (node (lf 1585320401323032608) (lf 7305793462074738245692) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3260687)) (node (node (lf 18144022454287) (lf 138551552344184) (lf 18144022454287) (lf 18144022454287)) (node (lf 11953868501719538221060) (lf 990900775847247923) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 8255283307) (lf 3547567))) (node (node (node (lf 172037) (lf 3441021) (lf 172037) (lf 172037)) (node (lf 1433647) (lf 9297996775047603634216) (lf 1433647) (lf 1433647)) (node (lf 16040730831) (lf 6936669404126758780942) (lf 16040730831) (lf 16040730831)) (lf 8389599349)) (node (node (lf 1712289) (lf 878300894658461736) (lf 1712289) (lf 1712289)) (node (lf 2023615) (lf 882780298319126536) (lf 2023615) (lf 2023615)) (node (lf 15101239449) (lf 129752305074196) (lf 15101239449) (lf 15101239449)) (lf 16980353213)) (node (node (lf 12416458905) (lf 1008913531800387648) (lf 12416458905) (lf 12416458905)) (node (lf 9298023808194401697964) (lf 1112503467505221658) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8634112179769926238370) (lf 114362363281476) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3244315)) (node (node (lf 18144022470681) (lf 6862945485923151052828) (lf 18144022470681) (lf 18144022470681)) (node (lf 98531217785703672605851654) (lf 1062963873282097232) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1639378441600868452) (lf 3178833))) (node (node (node (lf 4764852231) (lf 878304192119652376) (lf 4764852231) (lf 4764852231)) (node (lf 130854635823246) (lf 954862088592457780) (lf 130854635823246) (lf 130854635823246)) (node (lf 15101206729) (lf 103363622961166) (lf 15101206729) (lf 15101206729)) (lf 1135041811574325428)) (node (node (lf 29139004497941) (lf 107214867365946) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622761) (lf 1112518859460280328) (lf 12416622761) (lf 12416622761)) (node (lf 16846135515) (lf 114359544709146) (lf 16846135515) (lf 16846135515)) (lf 17114833121)) (node (node (lf 981886983952621714) (lf 1008922877850550356) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953575611) (lf 10738393120) (lf 12953575611) (lf 12953575611)) (node (lf 61029808365639) (lf 129755660517446) (lf 61029808365639) (lf 61029808365639)) (lf 3326245)) (node (node (lf 106113677910169) (lf 7822203199355556839452) (lf 106113677910169) (lf 106113677910169)) (node (lf 14027399367) (lf 8781289765007005958152) (lf 14027399367) (lf 14027399367)) (lf 62129856897071) (lf 3195229))) (node (node (node (lf 10268778631) (lf 878300893853155356) (lf 10268778631) (lf 10268778631)) (node (lf 1532083) (lf 1008922876307046484) (lf 1532083) (lf 1532083)) (node (lf 64327135043605) (lf 8707854072781503954958) (lf 64327135043605) (lf 64327135043605)) (lf 8523833435)) (node (node (lf 7822230220957885309074) (lf 963877534318641198) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1126004372998078618) (lf 1112497969141694478) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12839492374438441861148) (lf 8707745996286051516448) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3227907)) (node (node (lf 121506572230805) (lf 1080987068958376032) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953575613) (lf 1062952878165819452) (lf 12953575613) (lf 12953575613)) (lf 16175128777) (lf 3359031)) (node (node (lf 160535408967720) (lf 9298122869240100470812) (lf 160535408967720) (lf 160535408967720)) (node (lf 876611) (lf 87970057289736) (lf 876611) (lf 876611)) (lf 7584211053) (lf 3539303)))) (node (node (node (node (lf 1597573) (lf 3375481) (lf 1597573) (lf 1597573)) (node (lf 335881) (lf 6641611585233067819048) (lf 335881) (lf 335881)) (node (lf 1679557) (lf 8707854069482969071624) (lf 1679557) (lf 1679557)) (lf 2007267)) (node (node (lf 10671480967) (lf 954870333990141982) (lf 10671480967) (lf 10671480967)) (node (lf 319511) (lf 114361222750288) (lf 319511) (lf 319511)) (node (lf 1540295949585891350) (lf 107762072190996) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 14020088509751603462204)) (node (node (lf 10330428896601853558792) (lf 954870335869190202) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 139100906021037) (lf 990873289868673044) (lf 139100906021037) (lf 139100906021037)) (node (lf 1843421) (lf 8117459208518689669180) (lf 1843421) (lf 1843421)) (lf 3490067)) (node (node (lf 34636696870927) (lf 774711505085333528) (lf 34636696870927) (lf 34636696870927)) (node (lf 8412670172896167502018) (lf 13289021510) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 876643) (lf 3260741))) (node (node (node (lf 10000343173) (lf 3408255) (lf 10000343173) (lf 10000343173)) (node (lf 909359) (lf 9371810772940340330536) (lf 909359) (lf 909359)) (node (lf 16040714383) (lf 84671925010446) (lf 16040714383) (lf 16040714383)) (lf 8389566565)) (node (node (lf 5570207763) (lf 954870334661230632) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361316282518) (lf 891811141637423112) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123159665344664) (lf 7674566195271317061658) (lf 123159665344664) (lf 123159665344664)) (lf 139104127525053)) (node (node (lf 32437673631771) (lf 107215269593152) (lf 32437673631771) (lf 32437673631771)) (node (lf 9298023808193998979228) (lf 1112519960179884058) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 64328745918533) (lf 8707854102468317904964) (lf 64328745918533) (lf 64328745918533)) (lf 3359007)) (node (node (lf 53328528793625) (lf 756690507358601244) (lf 53328528793625) (lf 53328528793625)) (node (lf 8486466154191170060422) (lf 16577822828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 132507057823917) (lf 3342673))) (node (node (node (lf 13355786375) (lf 963877532842246168) (lf 13355786375) (lf 13355786375)) (node (lf 7583834159) (lf 864793394579767354) (lf 7583834159) (lf 7583834159)) (node (lf 5839167571) (lf 107761669537806) (lf 5839167571) (lf 5839167571)) (lf 974935)) (node (node (lf 83417800140907063963435012) (lf 117660831809622) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416524441) (lf 806225706689396750) (lf 12416524441) (lf 12416524441)) (node (lf 1126020867820241050) (lf 8781641055673546145818) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 17114603713)) (node (node (lf 51129505521691) (lf 116561319755860) (lf 51129505521691) (lf 51129505521691)) (node (lf 12819325103) (lf 1062937480976498720) (lf 12819325103) (lf 12819325103)) (node (lf 13208400242012120989734) (lf 8707854109065387671632) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3260715)) (node (node (lf 10805813401) (lf 8855247889082935050268) (lf 10805813401) (lf 10805813401)) (node (lf 13490512009) (lf 8117233999950018412552) (lf 13490512009) (lf 13490512009)) (lf 110621361578709332567834702) (lf 3342685))) (node (node (node (lf 110511187370117) (lf 954870333855924252) (lf 110511187370117) (lf 110511187370117)) (node (lf 4094107701) (lf 1135030262943416416) (lf 4094107701) (lf 4094107701)) (node (lf 12544308438262509764628) (lf 8781713106670514438158) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 16980599003)) (node (node (lf 1237015) (lf 1080971124630487086) (lf 1237015) (lf 1237015)) (node (lf 68723839311931) (lf 1062947927880466446) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709890928797) (lf 108862389141536) (lf 123709890928797) (lf 123709890928797)) (lf 3326211)) (node (node (lf 10805813397) (lf 1035953271707844708) (lf 10805813397) (lf 10805813397)) (node (lf 12953526433) (lf 936856486645727300) (lf 12953526433) (lf 12953526433)) (lf 16175112361) (lf 3359035)) (node (node (lf 3154452519) (lf 9298185919634883772444) (lf 3154452519) (lf 3154452519)) (node (lf 1679555) (lf 8781496930589865377800) (lf 1679555) (lf 1679555)) (lf 16175194349) (lf 3260781)))) (node (node (node (node (lf 1335443) (lf 3473785) (lf 1335443) (lf 1335443)) (node (lf 101166412513416) (lf 8264952085320225423400) (lf 101166412513416) (lf 101166412513416)) (node (lf 1695823) (lf 8781713103371979554824) (lf 1695823) (lf 1695823)) (lf 2023651)) (node (node (lf 13892837519) (lf 1035935127282958366) (lf 13892837519) (lf 13892837519)) (node (lf 1515687) (lf 806225706286743560) (lf 1515687) (lf 1515687)) (node (lf 1108003719927611542) (lf 8707754996888236507156) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 139105067180253)) (node (node (lf 10268893333) (lf 1035935129162006586) (lf 10268893333) (lf 10268893333)) (node (lf 139101174472885) (lf 1112518860265586708) (lf 139101174472885) (lf 139101174472885)) (node (lf 1843409) (lf 129754989428796) (lf 1843409) (lf 1843409)) (lf 3293461)) (node (node (lf 105014032031887) (lf 837764098891923480) (lf 105014032031887) (lf 105014032031887)) (node (lf 8412670172895966150788) (lf 1071965574978715718) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16846266603) (lf 3227975))) (node (node (node (lf 13221666949) (lf 878287699444989976) (lf 13221666949) (lf 13221666949)) (node (lf 3154436111) (lf 9372080988917983051816) (lf 3154436111) (lf 3154436111)) (node (lf 62128917192783) (lf 7231844330904412749838) (lf 62128917192783) (lf 62128917192783)) (lf 7852564533)) (node (node (lf 10134659219) (lf 1035935127954047016) (lf 10134659219) (lf 10134659219)) (node (lf 8120639541) (lf 990866690986631176) (lf 8120639541) (lf 8120639541)) (node (lf 1794139) (lf 7305793443383040573466) (lf 1794139) (lf 1794139)) (lf 14093884496544902529086)) (node (node (lf 10404368998033204142098) (lf 963880284506996808) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4362592287) (lf 891800691847618592) (lf 4362592287) (lf 4362592287)) (node (lf 13134604257418382426180) (lf 8781713136357328388164) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3244321)) (node (node (lf 53330676293661) (lf 864785696924631068) (lf 53330676293661) (lf 53330676293661)) (node (lf 40136939708425) (lf 5682236760618164142088) (lf 40136939708425) (lf 40136939708425)) (lf 9298240007368016167116) (lf 3359063))) (node (node (node (lf 13356032135) (lf 1080971123154092056) (lf 13356032135) (lf 13356032135)) (node (lf 167133283991592) (lf 1080966176693944378) (lf 167133283991592) (lf 167133283991592)) (node (lf 14430150867) (lf 8117459183229922230286) (lf 14430150867) (lf 14430150867)) (lf 206716307161204)) (node (node (lf 99516071190675) (lf 131954482970736) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228341787) (lf 720654009127665678) (lf 4228341787) (lf 4228341787)) (node (lf 53332555816989) (lf 7305757417884556427296) (lf 53332555816989) (lf 53332555816989)) (lf 16175079617)) (node (node (lf 33537319477269) (lf 1026938375871692886) (lf 33537319477269) (lf 33537319477269)) (node (lf 17114325167) (lf 1112496872717058108) (lf 17114325167) (lf 17114325167)) (node (lf 16040911015) (lf 129757136912476) (lf 16040911015) (lf 16040911015)) (lf 3211569)) (node (node (lf 15100813465) (lf 8855274910680699322396) (lf 15100813465) (lf 15100813465)) (node (lf 13490495625) (lf 6936669400828223897608) (lf 13490495625) (lf 13490495625)) (lf 140203907735727) (lf 3490145))) (node (node (node (lf 7379454317793297612932) (lf 1035935127148740636) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 103916265447573) (lf 139649520484472) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510330785941) (lf 84672327663636) (lf 121510330785941) (lf 121510330785941)) (lf 17114816699)) (node (node (lf 2080563207) (lf 878307492533633076) (lf 2080563207) (lf 2080563207)) (node (lf 35738221977629) (lf 693635709898276884) (lf 35738221977629) (lf 35738221977629)) (node (lf 8265136760400524181660) (lf 114359947362336) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3178761)) (node (node (lf 121508719763613) (lf 1144039662764933220) (lf 121508719763613) (lf 121508719763613)) (node (lf 581699) (lf 13153894451) (lf 581699) (lf 581699)) (lf 131956832239784) (lf 3277117)) (node (node (lf 11342766243) (lf 6641584558137745408030) (lf 11342766243) (lf 11342766243)) (node (lf 1794255) (lf 107761266884616) (lf 1794255) (lf 1794255)) (lf 1974509) (lf 3211631))))) (node (node (node (node (node (lf 155655) (lf 3457393) (lf 155655) (lf 155655)) (node (lf 11745419399) (lf 783720904437121064) (lf 11745419399) (lf 11745419399)) (node (lf 1053962173398220994) (lf 8707754990291166740488) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 958547)) (node (node (lf 1171471) (lf 878294296917508126) (lf 1171471) (lf 1171471)) (node (lf 1098979476296319124) (lf 8412670156396781273134) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14295802005) (lf 8781370836397368541204) (lf 14295802005) (lf 14295802005)) (lf 68727732019293)) (node (node (lf 7895918115861830975622) (lf 1035935128759353396) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11658900736126696767516) (lf 882803943187972116) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1843297) (lf 129753110380576) (lf 1843297) (lf 1843297)) (lf 3162383)) (node (node (lf 8117414157133615939732) (lf 131954482544752) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1613893) (lf 1112519962998456388) (lf 1613893) (lf 1613893)) (lf 1925227) (lf 3440961))) (node (node (node (lf 1409359877) (lf 3375485) (lf 1409359877) (lf 1409359877)) (node (lf 19999309882) (lf 7084387486198430908456) (lf 19999309882) (lf 19999309882)) (node (lf 5302181903) (lf 81373390077966) (lf 5302181903) (lf 5302181903)) (lf 1728691)) (node (node (lf 14026924169) (lf 94569274826792) (lf 14026924169) (lf 14026924169)) (node (lf 1466519) (lf 806232303356608520) (lf 1466519) (lf 1466519)) (node (lf 15101255833) (lf 120956211920916) (lf 15101255833) (lf 15101255833)) (lf 16980549821)) (node (node (lf 10268876937) (lf 900827140743299136) (lf 10268876937) (lf 10268876937)) (node (lf 139100905971885) (lf 882803943590625306) (lf 139100905971885) (lf 139100905971885)) (node (lf 15772459235) (lf 8707755023276515573828) (lf 15772459235) (lf 15772459235)) (lf 3490073)) (node (node (lf 855771900802154638) (lf 774711505353768988) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 56630151012359) (lf 13960110160) (lf 56630151012359) (lf 56630151012359)) (lf 1639371844329750628) (lf 3244363))) (node (node (node (lf 4764803079) (lf 107213927677976) (lf 4764803079) (lf 4764803079)) (node (lf 104465350049934) (lf 1080959579624177710) (lf 104465350049934) (lf 104465350049934)) (node (lf 1513271053890756686) (lf 8781370833098833657870) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16443547861)) (node (node (lf 29138736029715) (lf 1144021519011135528) (lf 29138736029715) (lf 29138736029715)) (node (lf 8120639529) (lf 9127780360) (lf 8120639529) (lf 8120639529)) (node (lf 8255135771) (lf 8781532969282489057306) (lf 8255135771) (lf 8255135771)) (lf 17114718399)) (node (node (lf 981871590655615122) (lf 109964249989192) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4228243487) (lf 990890335050367008) (lf 4228243487) (lf 4228243487)) (node (lf 16443547845) (lf 120959567364166) (lf 16443547845) (lf 16443547845)) (lf 3227941)) (node (node (lf 106113677910173) (lf 1144008873822109724) (lf 106113677910173) (lf 106113677910173)) (node (lf 13490512069) (lf 8117206978352254140424) (lf 13490512069) (lf 13490512069)) (lf 9298240007367613317292) (lf 3490139))) (node (node (node (lf 9740205152082650513412) (lf 878294296783290396) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 483379) (lf 1008911881190768704) (lf 483379) (lf 483379)) (node (lf 51132995625029) (lf 114358739402766) (lf 51132995625029) (lf 51132995625029)) (lf 8389615723)) (node (node (lf 117110136348821) (lf 878307492130979886) (lf 117110136348821) (lf 117110136348821)) (node (lf 1126004373065261234) (lf 882803942785318926) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 68725718556701) (lf 7674728328156437577760) (lf 68725718556701) (lf 68725718556701)) (lf 138554573062336)) (node (node (lf 10805813403) (lf 1144031966183538774) (lf 10805813403) (lf 10805813403)) (node (lf 4362575929) (lf 12617932860) (lf 4362575929) (lf 4362575929)) (lf 16175128805) (lf 3424565)) (node (node (lf 124256760676515) (lf 9298059818845317169180) (lf 124256760676515) (lf 124256760676515)) (node (lf 745551) (lf 7231844327605877866504) (lf 745551) (lf 745551)) (lf 9372022478413690945710) (lf 3424615)))) (node (node (node (node (lf 1106053) (lf 3506547) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 1008900885806055464) (lf 1384489) (lf 1384489)) (node (lf 1712333) (lf 8707800026287440527368) (lf 1712333) (lf 1712333)) (lf 111830139851395718072385586)) (node (node (lf 1216014783430647814) (lf 878304192522305566) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 466967) (lf 8855446071655795523656) (lf 466967) (lf 466967)) (node (lf 134705007206549) (lf 7305793440084505690132) (lf 134705007206549) (lf 134705007206549)) (lf 14020088513050675347516)) (node (node (lf 18143619751945) (lf 1144021519816441908) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115557187741) (lf 1112503467102568468) (lf 106115557187741) (lf 106115557187741)) (node (lf 193520556802080) (lf 8117450201319434911804) (lf 193520556802080) (lf 193520556802080)) (lf 3293455)) (node (node (lf 34636831121435) (lf 139651063988344) (lf 34636831121435) (lf 34636831121435)) (node (lf 11953940559313576148996) (lf 990900781685899334) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 893035) (lf 3178821))) (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (node (lf 385063) (lf 9371783751342576058408) (lf 385063) (lf 385063)) (node (lf 14027448463) (lf 7231817309306648477710) (lf 14027448463) (lf 14027448463)) (lf 8121131109)) (node (node (lf 114359947870344) (lf 878304193193394216) (lf 114359947870344) (lf 114359947870344)) (node (lf 1368215) (lf 882803942382665736) (lf 1368215) (lf 1368215)) (node (lf 14295834777) (lf 130851816718356) (lf 14295834777) (lf 14295834777)) (lf 139104664527069)) (node (node (lf 12416393353) (lf 1026927930309902400) (lf 12416393353) (lf 12416393353)) (node (lf 9298023808194401697948) (lf 990890334647713818) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1876069) (lf 8707800059272789360708) (lf 1876069) (lf 1876069)) (lf 3277083)) (node (node (lf 35736342749213) (lf 7084306414808068325404) (lf 35736342749213) (lf 35736342749213)) (node (lf 8486466157489772093634) (lf 1071971072536854608) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 139104396091627) (lf 3211601))) (node (node (node (lf 4764917767) (lf 878307490654584856) (lf 4764917767) (lf 4764917767)) (node (lf 1071961176664227982) (lf 1008905284121002036) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16174948553) (lf 8781496933888400261134) (lf 16174948553) (lf 16174948553)) (lf 991351)) (node (node (lf 46731190542357) (lf 107215270019136) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622745) (lf 1071931485487259656) (lf 12416622745) (lf 12416622745)) (node (lf 14832853147) (lf 8781587012478017601562) (lf 14832853147) (lf 14832853147)) (lf 17114833089)) (node (node (lf 1286173) (lf 1026937276360065108) (lf 1286173) (lf 1286173)) (node (lf 12953575599) (lf 16577200160) (lf 12953575599) (lf 12953575599)) (node (lf 13208400242012121219142) (lf 130855172161606) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3162411)) (node (node (lf 123705863954585) (lf 8264925057125391384604) (lf 123705863954585) (lf 123705863954585)) (node (lf 14027399367) (lf 6936642379230459625480) (lf 14027399367) (lf 14027399367)) (lf 69826572574767) (lf 3244381))) (node (node (node (lf 11342520455) (lf 878304192388087836) (lf 11342520455) (lf 11342520455)) (node (lf 1466531) (lf 1026937274816561236) (lf 1466531) (lf 1466531)) (node (lf 12544308438262509879364) (lf 8781641049076476379150) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 8523833403)) (node (node (lf 7822230218758660702340) (lf 1008913530592428078) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1548349) (lf 936847138313863182) (lf 1548349) (lf 1548349)) (node (lf 12839492372788973043740) (lf 8781532972581023940640) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3260675)) (node (node (lf 12684861595) (lf 123158389522528) (lf 12684861595) (lf 12684861595)) (node (lf 12953575585) (lf 1071960077420576828) (lf 12953575585) (lf 12953575585)) (lf 16175128745) (lf 3408183)) (node (node (lf 160535408869380) (lf 8855446047466539712540) (lf 160535408869380) (lf 160535408869380)) (node (lf 876635) (lf 7231970428395444469768) (lf 876635) (lf 876635)) (lf 7584211025) (lf 3178861)))) (node (node (node (node (lf 1204359) (lf 3408249) (lf 1204359) (lf 1204359)) (node (lf 3825541129) (lf 6862999535715749363752) (lf 3825541129) (lf 3825541129)) (node (lf 15906611405) (lf 8781641045777941495816) (lf 15906611405) (lf 15906611405)) (lf 2007251)) (node (node (lf 11745222791) (lf 963877533244899358) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123072213014) (lf 129754385539180) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12618104419007622332438) (lf 8707745989688981749780) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16980599021)) (node (node (lf 10330428900450345598984) (lf 963877535123947578) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 139100906021021) (lf 12013699092) (lf 139100906021021) (lf 139100906021021)) (node (lf 15101304993) (lf 108864268189756) (lf 15101304993) (lf 15101304993)) (lf 3195157)) (node (node (lf 86440483642843358226989070) (lf 6641584554839210524696) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 7822338331541218279556) (lf 13288529990) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1007723) (lf 3293509))) (node (node (node (lf 13221568645) (lf 3441023) (lf 13221568645) (lf 13221568645)) (node (lf 3154436111) (lf 1008898683561574440) (lf 3154436111) (lf 3154436111)) (node (lf 1071971074416623758) (lf 8707556835206096961550) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 8389566549)) (node (node (lf 1812127763) (lf 963877533915988008) (lf 1812127763) (lf 1812127763)) (node (lf 4362543157) (lf 1112497968739041288) (lf 4362543157) (lf 4362543157)) (node (lf 117661972889752) (lf 87971265249306) (lf 117661972889752) (lf 117661972889752)) (lf 9335178535360133824700)) (node (node (lf 32437539397651) (lf 1135014321366990912) (lf 32437539397651) (lf 32437539397651)) (node (lf 1564735) (lf 846775146974248992) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 8781641078763290329156) (lf 7852630117) (lf 7852630117)) (lf 3490079)) (node (node (lf 53330676293663) (lf 9297915703657241051164) (lf 53330676293663) (lf 53330676293663)) (node (lf 8486466157489704943750) (lf 15972810803) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 139104396091565) (lf 3391829))) (node (node (node (lf 11208351879) (lf 1008913529116033048) (lf 11208351879) (lf 11208351879)) (node (lf 7583834153) (lf 900822191598796858) (lf 7583834153) (lf 7583834153)) (node (lf 6107603027) (lf 8707745986390446866446) (lf 6107603027) (lf 6107603027)) (lf 2089207)) (node (node (lf 83418980732527781374738436) (lf 123158389948512) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 864792845361676440) (lf 1112470481350590478) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1810525) (lf 129752707727386) (lf 1810525) (lf 1810525)) (lf 16980517089)) (node (node (lf 33537051025429) (lf 1135023667417153620) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819325087) (lf 1112518861070893088) (lf 12819325087) (lf 12819325087)) (node (lf 16040911075) (lf 129756331606096) (lf 16040911075) (lf 16040911075)) (lf 3309867)) (node (node (lf 12953329821) (lf 7084387479601361141788) (lf 12953329821) (lf 12953329821)) (node (lf 14027399365) (lf 81372987424776) (lf 14027399365) (lf 14027399365)) (lf 110620845065368920025317422) (lf 3318163))) (node (node (node (lf 11342651529) (lf 963877533110681628) (lf 11342651529) (lf 11342651529)) (node (lf 4094074901) (lf 125355869274212) (lf 4094074901) (lf 4094074901)) (node (lf 14832804051) (lf 7231817312605183361044) (lf 14832804051) (lf 14832804051)) (lf 16980598971)) (node (node (lf 2080579607) (lf 107214061633582) (lf 2080579607) (lf 2080579607)) (node (lf 33539064504349) (lf 1112518859862933518) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103322218653) (lf 8707755003485306273824) (lf 139103322218653) (lf 139103322218653)) (lf 3514795)) (node (node (lf 121506840682645) (lf 1080989267981631588) (lf 121506840682645) (lf 121506840682645)) (node (lf 869299194305118368) (lf 1112503470323793988) (lf 869299194305118368) (lf 869299194305118368)) (lf 15369576617) (lf 3506491)) (node (node (lf 6912548903) (lf 1134992876326813724) (lf 6912548903) (lf 6912548903)) (node (lf 1794253) (lf 7305793433487435923464) (lf 1794253) (lf 1794253)) (lf 16175194349) (lf 3309933)))) (node (node (node (node (lf 1597587) (lf 3506553) (lf 1597587) (lf 1597587)) (node (lf 7181131823) (lf 8855247895680004816936) (lf 7181131823) (lf 7181131823)) (node (lf 5436465223) (lf 5682263785514463297550) (lf 5436465223) (lf 5436465223)) (lf 2056419)) (node (node (lf 927837191354310790) (lf 1080971123556745246) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1515671) (lf 666607519627640840) (lf 1515671) (lf 1515671)) (node (lf 15101255893) (lf 8117504222524730900500) (lf 15101255893) (lf 15101255893)) (lf 139105067180221)) (node (node (lf 10805780631) (lf 1080971125435793466) (lf 10805780631) (lf 10805780631)) (node (lf 106115557073053) (lf 1071955127537877012) (lf 106115557073053) (lf 106115557073053)) (node (lf 1843361) (lf 130854501072956) (lf 1843361) (lf 1843361)) (lf 3326229)) (node (node (lf 7010483411371519295630) (lf 864785696656195608) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1630279) (lf 1112519963132674118) (lf 1630279) (lf 1630279)) (lf 16040943843) (lf 3342663))) (node (node (node (lf 1105927) (lf 878288798956634136) (lf 1105927) (lf 1105927)) (node (lf 4228243471) (lf 810743601981456430) (lf 4228243471) (lf 4228243471)) (node (lf 62128917192777) (lf 7305631307199385174030) (lf 62128917192777) (lf 62128917192777)) (lf 7852433461)) (node (node (lf 10403094675) (lf 1080971124227833896) (lf 10403094675) (lf 10403094675)) (node (lf 4362543145) (lf 990890333439754248) (lf 4362543145) (lf 4362543145)) (node (lf 6241869907) (lf 7674728324857902694426) (lf 6241869907) (lf 6241869907)) (lf 1720444884832141374)) (node (node (lf 10404369013426501156891) (lf 1008916280780783688) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8523358271) (lf 891811143248035872) (lf 8523358271) (lf 8523358271)) (node (lf 15906676963) (lf 8117504250012521594950) (lf 15906676963) (lf 15906676963)) (lf 3277089)) (node (node (lf 53330676293657) (lf 954857689472204828) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535120453641) (lf 6936615357632695353352) (lf 44535120453641) (lf 44535120453641)) (lf 9298240007368016167084) (lf 3408215))) (node (node (node (lf 1122313) (lf 107212585238552) (lf 1122313) (lf 1122313)) (node (lf 167133284139054) (lf 102266125090874) (lf 167133284139054) (lf 167133284139054)) (node (lf 14698586323) (lf 108861181181966) (lf 14698586323) (lf 14698586323)) (lf 1693419988264583224)) (node (node (lf 99516339658901) (lf 13087637624) (lf 99516339658901) (lf 99516339658901)) (node (lf 8254873627) (lf 806232303759261710) (lf 8254873627) (lf 8254873627)) (node (lf 68725718605909) (lf 8117414157129253093408) (lf 68725718605909) (lf 68725718605909)) (lf 139654890127584)) (node (node (lf 51129505521685) (lf 1035945575126450262) (lf 51129505521685) (lf 51129505521685)) (node (lf 17114325151) (lf 891816092325429308) (lf 17114325151) (lf 17114325151)) (node (lf 15503777959) (lf 130856648556636) (lf 15503777959) (lf 15503777959)) (lf 3244337)) (node (node (lf 123708011454617) (lf 9297996768450533867548) (lf 123708011454617) (lf 123708011454617)) (node (lf 13490495625) (lf 7231817306008113594376) (lf 13490495625) (lf 13490495625)) (lf 140203773452463) (lf 3514795))) (node (node (node (lf 1286277) (lf 1080971123422527516) (lf 1286277) (lf 1286277)) (node (lf 134702859460757) (lf 1144052855360962684) (lf 134702859460757) (lf 134702859460757)) (node (lf 14832804037) (lf 8707556838504631844884) (lf 14832804037) (lf 14832804037)) (lf 16846250171)) (node (node (lf 5838725143) (lf 900827139937992756) (lf 5838725143) (lf 5838725143)) (node (lf 68723839311925) (lf 806229005626982420) (lf 68723839311925) (lf 68723839311925)) (node (lf 9298167940976811344028) (lf 8707800039481580060704) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3211529)) (node (node (lf 12684861589) (lf 1080990367493259366) (lf 12684861589) (lf 12684861589)) (node (lf 1614019) (lf 13154803780) (lf 1614019) (lf 1614019)) (lf 1080990369708572840) (lf 3309885)) (node (node (lf 11745435815) (lf 783720903766032414) (lf 11745435815) (lf 11745435815)) (node (lf 1925327) (lf 8707745983091911983112) (lf 1925327) (lf 1925327)) (lf 16175177937) (lf 3285391))))) (node (node (node (node (node (lf 548871) (lf 3482023) (lf 548871) (lf 548871)) (node (lf 15503581351) (lf 810742502201393192) (lf 15503581351) (lf 15503581351)) (node (lf 14027432133) (lf 8781541966586139164680) (lf 14027432133) (lf 14027432133)) (lf 1007715)) (node (node (lf 25840603750407) (lf 107213927727134) (lf 25840603750407) (lf 25840603750407)) (node (lf 1098981675319574676) (lf 8855446057362144362542) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16443416725) (lf 7305757411287486660628) (lf 16443416725) (lf 16443416725)) (lf 68727329235005)) (node (node (lf 1253401) (lf 1080971125033140276) (lf 1253401) (lf 1253401)) (node (lf 11658900736126696718364) (lf 1112496870032703508) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 53332555735073) (lf 130852622024736) (lf 53332555735073) (lf 53332555735073)) (lf 3211535)) (node (node (lf 1302559) (lf 1135039060579942512) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 936857586157355078) (lf 55531042054213) (lf 55531042054213)) (lf 7449976939) (lf 3506497))) (node (node (node (lf 73733) (lf 3391869) (lf 73733) (lf 73733)) (node (lf 15906349229) (lf 8264979106917989695528) (lf 15906349229) (lf 15906349229)) (node (lf 7449731087) (lf 8707529813608332689422) (lf 7449731087) (lf 7449731087)) (lf 9224480056518695862450)) (node (node (lf 1319049) (lf 107213927809064) (lf 1319049) (lf 1319049)) (node (lf 1564839) (lf 1112477078017802248) (lf 1564839) (lf 1564839)) (node (lf 14430052505) (lf 8707854076080038838292) (lf 14430052505) (lf 14430052505)) (lf 16980484317)) (node (node (lf 12416393365) (lf 954870336271843392) (lf 12416393365) (lf 12416393365)) (node (lf 139100905971869) (lf 891811142845382682) (lf 139100905971869) (lf 139100905971869)) (node (lf 15369789603) (lf 8781541999571487998020) (lf 15369789603) (lf 15369789603)) (lf 3162395)) (node (node (lf 855771350710796430) (lf 6420223628153316507676) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 98531217821735768226848834) (lf 13959618640) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 1639378441600868458) (lf 3293515))) (node (node (node (lf 1543626759) (lf 878297595049787416) (lf 1543626759) (lf 1543626759)) (node (lf 130854635823270) (lf 837768498280611892) (lf 130854635823270) (lf 130854635823270)) (node (lf 1513271053890756680) (lf 7231970431693979353102) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 16443547829)) (node (node (lf 29139004465171) (lf 107214062059566) (lf 29139004465171) (lf 29139004465171)) (node (lf 8120639513) (lf 16577003528) (lf 8120639513) (lf 8120639513)) (node (lf 12765696388745191374874) (lf 108861986488346) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 1148555360443678910)) (node (node (lf 981886983952629915) (lf 1135017070347386952) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8523341871) (lf 10737836064) (lf 8523341871) (lf 8523341871)) (node (lf 1099008066820260036) (lf 8707854103567829532742) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3260709)) (node (node (lf 123705863954589) (lf 6641611578635998052380) (lf 123705863954589) (lf 123705863954589)) (node (lf 13490512069) (lf 78074452492296) (lf 13490512069) (lf 13490512069)) (lf 1957999) (lf 3539291))) (node (node (node (lf 9740205152083657170950) (lf 107213927710748) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 417811) (lf 1135012670757371968) (lf 417811) (lf 417811)) (node (lf 64327672045637) (lf 8781587005880947834894) (lf 64327672045637) (lf 64327672045637)) (lf 8389615707)) (node (node (lf 6641530511650192507012) (lf 900827139535339566) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9224227824150620029082) (lf 882783600276701198) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839492374438441861204) (lf 8117450185926272122912) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3162371)) (node (node (lf 10537361557) (lf 1026943873429831776) (lf 10537361557) (lf 10537361557)) (node (lf 4362575905) (lf 12617441340) (lf 4362575905) (lf 4362575905)) (lf 15504023753) (lf 3506485)) (node (node (lf 6778429481) (lf 8265096193911231774748) (lf 6778429481) (lf 6778429481)) (node (lf 876623) (lf 7305631303900850290696) (lf 876623) (lf 876623)) (lf 1974385) (lf 3457383)))) (node (node (node (node (lf 1204357) (lf 3539315) (lf 1204357) (lf 1204357)) (node (lf 335911) (lf 1026915284315570216) (lf 335911) (lf 335911)) (node (lf 14832738501) (lf 8781587002582412951560) (lf 14832738501) (lf 14832738501)) (lf 2023669)) (node (node (lf 1216014783430770703) (lf 878307491057238046) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 516135) (lf 8855473093253559795784) (lf 516135) (lf 516135)) (node (lf 9003002017000365523092) (lf 7674728321559367811092) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 14020088513050675216444)) (node (node (lf 10330320810210796666888) (lf 878307492936286266) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 103916399665325) (lf 990873288056397844) (lf 103916399665325) (lf 103916399665325)) (node (lf 1585320401323032608) (lf 107764756545596) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3326223)) (node (node (lf 18144022421519) (lf 1144052856904466556) (lf 18144022421519) (lf 18144022421519)) (node (lf 97926681115941660810297348) (lf 1112510067527876678) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 8255299691) (lf 3195205))) (node (node (node (lf 565253) (lf 3359103) (lf 565253) (lf 565253)) (node (lf 516143) (lf 864783495485456424) (lf 516143) (lf 516143)) (node (lf 16040714439) (lf 7305604285601620901902) (lf 16040714439) (lf 16040714439)) (lf 8121131093)) (node (node (lf 1204243) (lf 878307491728326696) (lf 1204243) (lf 1204243)) (node (lf 2023591) (lf 1112496869227397128) (lf 2023591) (lf 2023591)) (node (lf 15101141145) (lf 8781713109969049321492) (lf 15101141145) (lf 15101141145)) (lf 139104664527037)) (node (node (lf 6789122479188201341064) (lf 1035935129564659776) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9298023808194401632412) (lf 1062947928685772826) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7315693667) (lf 8781587035567761784900) (lf 7315693667) (lf 7315693667)) (lf 3293467)) (node (node (lf 53328528793629) (lf 7379454319987958022172) (lf 53328528793629) (lf 53328528793629)) (node (lf 7896134315035445444742) (lf 14764703795) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 139104127639725) (lf 3244369))) (node (node (node (lf 4765048839) (lf 900827138058944536) (lf 4765048839) (lf 4765048839)) (node (lf 4362461225) (lf 1080962878159061044) (lf 4362461225) (lf 4362461225)) (node (lf 16175079633) (lf 7674728318260832927758) (lf 16175079633) (lf 16175079633)) (lf 1040503)) (node (node (lf 46732801155093) (lf 109964250415176) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526441) (lf 1071955126732570632) (lf 12953526441) (lf 12953526441)) (node (lf 14698569883) (lf 120956614574106) (lf 14698569883) (lf 14698569883)) (lf 17114734817)) (node (node (lf 18143888236565) (lf 1035944475614822484) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575583) (lf 1062937480237834272) (lf 12953575583) (lf 12953575583)) (node (lf 13208400242012121219110) (lf 8781713137456840015942) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3195179)) (node (node (lf 12953329823) (lf 8855220867485170778140) (lf 12953329823) (lf 12953329823)) (node (lf 1646791) (lf 7231790284410349322248) (lf 1646791) (lf 1646791)) (lf 69826438291503) (lf 3277149))) (node (node (node (lf 13490004103) (lf 878307490923020316) (lf 13490004103) (lf 13490004103)) (node (lf 1466515) (lf 1135023665873649748) (lf 1466515) (lf 1466515)) (node (lf 12544308438262509879316) (lf 129751902421006) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 17114833147)) (node (node (lf 7822230220957683957892) (lf 1026927929101942830) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35738222026805) (lf 990890333842407438) (lf 35738222026805) (lf 35738222026805)) (node (lf 12839492374438441811996) (lf 7674737335355692335136) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3293443)) (node (node (lf 14832345243) (lf 1135030264486920288) (lf 14832345243) (lf 14832345243)) (node (lf 12953559225) (lf 891820490371940420) (lf 12953559225) (lf 12953559225)) (lf 15503794345) (lf 3424567)) (node (node (lf 160535408967684) (lf 1008892086491807772) (lf 160535408967684) (lf 160535408967684)) (node (lf 1486246157188972610) (lf 8117414143935113560072) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 7584194641) (lf 3195245)))) (node (node (node (node (lf 1335431) (lf 3424633) (lf 1335431) (lf 1335431)) (node (lf 11342766217) (lf 7084360464600666636328) (lf 11342766217) (lf 11342766217)) (node (lf 1810637) (lf 129751499767816) (lf 1810637) (lf 1810637)) (lf 2007219)) (node (node (lf 13892706439) (lf 1008913529518686238) (lf 13892706439) (lf 13892706439)) (node (lf 1515699) (lf 806222407751811080) (lf 1515699) (lf 1515699)) (node (lf 14430134471) (lf 8117459186528457113620) (lf 14430134471) (lf 14430134471)) (lf 16980599005)) (node (node (lf 10330428900450345582600) (lf 1008913531397734458) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 106115557138605) (lf 16577101844) (lf 106115557138605) (lf 106115557138605)) (node (lf 15101305041) (lf 114361826410556) (lf 15101305041) (lf 15101305041)) (lf 3227925)) (node (node (lf 10551816850933027127318) (lf 8264898033328603856920) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 8412634141899923931268) (lf 16577511494) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040960235) (lf 3342661))) (node (node (node (lf 1220741) (lf 3473791) (lf 1220741) (lf 1220741)) (node (lf 7449600047) (lf 1134999473396580392) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 8781343811501069385742) (lf 1712209) (lf 1712209)) (lf 8389566517)) (node (node (lf 5570256915) (lf 1008913530189774888) (lf 5570256915) (lf 5570256915)) (node (lf 3825639465) (lf 936847137911209992) (lf 3825639465) (lf 3825639465)) (node (lf 123159665246360) (lf 8707583863400931000346) (lf 123159665246360) (lf 123159665246360)) (lf 2089087)) (node (node (lf 50031738724379) (lf 1144021520621748288) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362592315) (lf 882803943993278496) (lf 4362592315) (lf 4362592315)) (node (lf 7315693637) (lf 129755526299716) (lf 7315693637) (lf 7315693637)) (lf 3178785)) (node (node (lf 35736342732825) (lf 810742501396086812) (lf 35736342732825) (lf 35736342732825)) (node (lf 1646665) (lf 16577839214) (lf 1646665) (lf 1646665)) (lf 139104127590573) (lf 3490133))) (node (node (node (lf 13355835527) (lf 1026927927625547800) (lf 13355835527) (lf 13355835527)) (node (lf 167130062766120) (lf 954865387127341114) (lf 167130062766120) (lf 167130062766120)) (node (lf 5704933395) (lf 8781532962685419290638) (lf 5704933395) (lf 5704933395)) (lf 2023655)) (node (node (lf 83418980840616371454885892) (lf 125357413204068) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1531963) (lf 806229005224329230) (lf 1531963) (lf 1531963)) (node (lf 53332555817045) (lf 130852219371546) (lf 53332555817045) (lf 53332555817045)) (lf 16980517057)) (node (node (lf 51129237069845) (lf 1144030866671910996) (lf 51129237069845) (lf 51129237069845)) (node (lf 17114325179) (lf 1071955128343183392) (lf 17114325179) (lf 17114325179)) (node (lf 15504007367) (lf 130855843250256) (lf 15504007367) (lf 15504007367)) (lf 3326251)) (node (node (lf 15100813469) (lf 7379535384781250838556) (lf 15100813469) (lf 15100813469)) (node (lf 14027399365) (lf 8707529810309797806088) (lf 14027399365) (lf 14027399365)) (lf 110621361578709332567638062) (lf 3375457))) (node (node (node (lf 13490135177) (lf 1008913529384468508) (lf 13490135177) (lf 13490135177)) (node (lf 7852236853) (lf 1135032461966671972) (lf 7852236853) (lf 7852236853)) (node (lf 14295916741) (lf 7674539170375017906196) (lf 14295916741) (lf 14295916741)) (lf 17114816747)) (node (node (lf 5838675991) (lf 1135014320159031342) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860085) (lf 1071955127135223822) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103053717661) (lf 8781541979780278698016) (lf 139103053717661) (lf 139103053717661)) (lf 3547567)) (node (node (lf 12684894365) (lf 125357412778084) (lf 12684894365) (lf 12684894365)) (node (lf 1597507) (lf 990899676335603763) (lf 1597507) (lf 1597507)) (lf 16174882985) (lf 3522875)) (node (node (lf 6912598055) (lf 9372080982320913285148) (lf 6912598055) (lf 6912598055)) (node (lf 1925325) (lf 7674728314962298044424) (lf 1925325) (lf 1925325)) (lf 1974511) (lf 3342701)))) (node (node (node (node (lf 1597603) (lf 3539321) (lf 1597603) (lf 1597603)) (node (lf 19998916654) (lf 810740299956912168) (lf 19998916654) (lf 19998916654)) (node (lf 7449747535) (lf 5903624714399380570126) (lf 7449747535) (lf 7449747535)) (lf 2056403)) (node (node (lf 1171593) (lf 107212987891742) (lf 1171593) (lf 1171593)) (node (lf 2023609) (lf 1112470480947937288) (lf 2023609) (lf 2023609)) (node (lf 14430150857) (lf 114359142055956) (lf 14430150857) (lf 14430150857)) (lf 139105067049149)) (node (node (lf 10268893321) (lf 107214866939962) (lf 10268893321) (lf 10268893321)) (node (lf 139101174472877) (lf 1112519959777230868) (lf 139101174472877) (lf 139101174472877)) (node (lf 6913040483) (lf 7674737355146901635140) (lf 6913040483) (lf 6913040483)) (lf 3375385)) (node (node (lf 720663361889681550) (lf 810731503863889944) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 56630151028807) (lf 990906279244038224) (lf 56630151028807) (lf 56630151028807)) (lf 16846282987) (lf 3457353))) (node (node (node (lf 1006706695) (lf 756688304778575896) (lf 1006706695) (lf 1006706695)) (node (lf 7449468943) (lf 864786797510000686) (lf 7449468943) (lf 7449468943)) (node (lf 12396716473473078771784) (lf 8117288046444081840142) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 16980549861)) (node (node (lf 14161191059) (lf 107213658980392) (lf 14161191059) (lf 14161191059)) (node (lf 4362543129) (lf 1112510063367127048) (lf 4362543129) (lf 4362543129)) (node (lf 8255152219) (lf 8117450182627737239578) (lf 8255152219) (lf 8255152219)) (lf 1720444884563640382)) (node (node (lf 10404369013426366930962) (lf 1026930679290298440) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4228341807) (lf 936847139521822752) (lf 4228341807) (lf 4228341807)) (node (lf 15369789637) (lf 114362497499206) (lf 15369789637) (lf 15369789637)) (lf 3326241)) (node (node (lf 10625756967207516225564) (lf 1008900885000749084) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 44535120437257) (lf 7231763262812585050120) (lf 44535120437257) (lf 44535120437257)) (lf 8855504637150434525356) (lf 3424599))) (node (node (node (lf 40134926082057) (lf 1135014318682636312) (lf 40134926082057) (lf 40134926082057)) (node (lf 167133284139048) (lf 1135009372222488634) (lf 167133284139048) (lf 167133284139048)) (node (lf 14698602707) (lf 8707754993589701623822) (lf 14698602707) (lf 14698602707)) (lf 206716307161144)) (node (node (lf 117108525703317) (lf 138551552737404) (lf 117108525703317) (lf 117108525703317)) (node (lf 94905178124558541550665754) (lf 720654013691068430) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057749) (lf 103364830920736) (lf 68725987057749) (lf 68725987057749)) (lf 139654890127552)) (node (node (lf 51131384602653) (lf 1080981571400237142) (lf 51131384602653) (lf 51131384602653)) (node (lf 1581121) (lf 990895284127760444) (lf 1581121) (lf 1581121)) (node (lf 131407143526599) (lf 130857722298476) (lf 131407143526599) (lf 131407143526599)) (lf 3309873)) (node (node (lf 15101075617) (lf 7379562406379015110684) (lf 15101075617) (lf 15101075617)) (node (lf 1712329) (lf 84671522357256) (lf 1712329) (lf 1712329)) (lf 9372026984762366017742) (lf 3457381))) (node (node (node (lf 1417349) (lf 107212853674012) (lf 1417349) (lf 1417349)) (node (lf 846777897163571348) (lf 7084360467899201519662) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 16443482325) (lf 7231844334202947633172) (lf 16443482325) (lf 16443482325)) (lf 16846119099)) (node (node (lf 10671562903) (lf 954870335466537012) (lf 10671562903) (lf 10671562903)) (node (lf 68723839311901) (lf 693635714461679636) (lf 68723839311901) (lf 68723839311901)) (node (lf 9298167940976811278492) (lf 120957017227296) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3227913)) (node (node (lf 14832345237) (lf 126456924405862) (lf 14832345237) (lf 14832345237)) (node (lf 1630403) (lf 16577495108) (lf 1630403) (lf 1630403)) (lf 126459139653800) (lf 3350935)) (node (node (lf 11342766215) (lf 864785697058848798) (lf 11342766215) (lf 11342766215)) (node (lf 1794243) (lf 8781532959386884407304) (lf 1794243) (lf 1794243)) (lf 16175177937) (lf 3309935))))))
set_option maxRecDepth 524288 in
private def p28605 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf9c1f18d511aaa319467d86890b4e1fbc411875b08351cd601b8167017a03ba38ac7dd0e690f8e28983e288f3054472a43e3860610746aa8303084a10741f18c6507ce169c3f788230eb6107467d841b86ce027c7238c0a87c70c0c212841d18ca1a0c181841d19f6107420b89db06ce2ea45d284231aae106c1f18d2b08f2100c2668ccb1c8a17dc6658ba50e290f8e20e841713b6108c6ab85f707c5276e0a6815109fe133466543e3883a106c04f8c0b06ce2e942118d5707c6100c2668ccb1c8a1c562f18d6d13b50f8e20b841d09fe13e40bf816f08c6327c66580b1005a0f8c08683bb1b550c0e1818d1480d31fbc41187ac80cf208c38a400180d2000403343038606377c7344e5f85520dd223cc37d08f213e26efce5f0a22397c204841b091318046ef4479891211e4733471790221c5a739c0b1027d39c640b87d89cdf20843c647bf90321efa736c1fd048d0b9613582e49cd718042284e5f9a7e0c0c72f8e699a8a1a246a54a5b8bee1b724edc2d914b6276a72fc4211cbe028462e4e5f860633cc20b86831cbe331c0b784cd1cc7144c27f4e5f8842317420b86831cbe32640bf85131cc51cfe3bf873e9cbf054404f8c03016204340128e5f10221c5c069c27501a5397e3958e5e9ccf10142cec59f0b3a189a732c367037d398e24085029cbf0f9405882d9027d392e16483749c930df401a83db072d38fe29b85a4985f34fc3dac41f1a991c8639087b48607345418180ab1c9634fa2fcc863039e21ba181c5f919e6057c0ad815106ce05347248303046238fa610c67505c91fce1c1862686070f9c62f8c2f18420c0c62d45f99c92392c67983e71cc6397c2d387f30ffa1f3c1188e65081a106c1f2823318c217e41ef84510a0a14442758c5a9ccb08c462c4e6386ce38fa730c23104b9397e1188c5e8ef3208c3bc4e5d94560bbc5104e5b85a20dd272ccd9d0fd91dee1f28df68607169c01b80bd099a1fcc0a487fd05ae1dec1818271034538fe12e875b10461fbc71f4e578ffa1dea72ac2d90609394e2108c5c9ca3027c6014e4f8bee1b042f1473d8ffa1cf2722c22b1c8a0974726c74d10421d623e5c8230f95296e0408a5a9c97108462e8e499a2a028404f8c0319e60d9c71f87ef10461d6c723c21304bd39161f3822b05b2088a721c15f09d5390605e8da89c7f0f9c2d38d4a9c7b1d7c3d84e3b815e03a271cc3710dc138de074831901d91cb63fe872c9c6b00d403d4e338d321a943134e3180a60f241d84e2f890a03a2716c5f70dc938ae3fa87d09c530db41b982b29c4f09bc13680209c4b15641e383b09c471b942ed86e08ebf1f543af4e218f661f4c22083e509d1387e0078e1d8832020a091c219024601ea70dc1f51ac1386628384468feb1f543fa4e178826020a140c26b061e0a0270ac03507b60e62709c6630c9e173435d4e1184d2037416682829c1f147437247058e0a208437d4e0d853a0a640d347a98f520fba705c78f0f59382628a84fe8dff204437f4e078bf616ea6e9c2cf00f520be6e9882e9c0b1c1c701c8230fdd38063b5827885bf099409982de9bff054c6fec26505bd37ee14e8299033937e6418882e9bef02c409d4df58e0e1e3e411878e9be711f41ca4df18bf211426f7c37b084a012c1d5808b1bdb1e6c40887088ecb20643b24deb819e09e23b9c8310ee5197e326865e9bd30d641224de781fa1da26f2c51f0a7537861a68de09bc714f43134dc79b8e09e26e1cdc304f137860fe82449bbf0f7c2284ddd88ea189a6edc12101cd1eee1ad85e08ed319343178d710cba374c3dd46f78dee1da213cc26304f1376641487b49baf055c6584dd59b9a044a392c26906360b2432182828deb193439286f5103a19726e9c831102531e606884e1026631e26e8c785102f206440b4dcf822a37366da881c850f09a41434dcb8bb609226e4c26905920a0a6e3c7631029068e24080ee833f067c15481a28f131bdc3c4472390321c8a6e2c7c10fcf201c3f34dc39b820442390c8290e4137063b187208ed71e0c3b1c8290ec51be637c876b05291f8641887e0900b201c4024dbf8c420aca6dec647050936ee1f0812900f536e61dc8ab29b6f194c2e583a10aa536d637a87249b6709ac32a867b0c4d36c61348280850b09a41424daf824a01ea6d6c58d0b4d092e41887ba84930924153824a9b570e2c06a87930e331ff438c4da9899a051213fc26904fd369e4d68a1705ea28926d2c26b0cea0ba26d1c2c10576285a171c26b05c5368632086b49b3f1fc43c8c8110f2135a601c8d6887630dfc1d84d9d90421d326cdc7fd0f9d1d561bc8537005e0e32378c6f10ea936662cb84049b2f00bc1bc838d03de36563ca87498faa1d223a7c8230e9d364e11c808c9b2335dc3a04d8f811a35d66ba874e9b1b17f42df4d8b805e084c1dd8d89808a01926c3c591046608826c2c4930c1a1ef46c1c82910111e6641087989b031d0c41186fc9aff17ac2d24d7d8b1a16926bdc04b011935e604683e7044135de41087048e4f20843934d7590461c1a3a2c8110e8935ce26f86350d1d1f6e3ee87da9ae3114c2494d6f8cae08041594d6d86ae19ec1734d6b886602726b4c413072d359e32a85dd1acb081c2b14a8b85760b045454d638936040425c4a918ca2194c5484d618a3e153a32dc64d0cb5267e15a82bf133d) (q (ReplayFast.packedGroup 6 0x3cba6c9c4271b253d3e15d865c9e9b0ab41234e559caa0e327a3c7930f2e1c6438180d59e8e03527a1c02d008a0eec7a14f4b89fe13ec32086710c4d3d261e788269e8f00140314f4588c60e2a7a1cf0d1e833a347744f3f86aa05226c7cd8f1d353ba60168ee89e7b1f143464f3b9c0635fa79cc5d50ffe1c3279bc47d1e6b0f141ca4ec586f6012c0c586e91d893cce01c841308fa0f641ca4529840614a40f24f318a6e35fa797c3d3104d3cb613881e89aff161c6bf4e7b842e39ea795c12d023e0aca794c2cd05053c9e1c3892c8487090412182b29e4b11ec7834f23817a052233ec405029219f4172453f872a0e5c29f8ed08eef37f43bb860c9e43144c27c4f1f8b22088278ec14903361ed278dc7b70f491ef6229849308de37643de4f1988223c5e24283949e2b13040c5872d027517962f185650bc93c4e6ba808e9d170dfc7454daf806636ba3bdc05b05651ab60c5877b0115123620a86ad091a1402788c3550f693c3e01f80629e1b04340314827885e209a6bcc5431ad10b761188d7885b70b6c16e8d829e1707a406286ea9d17165c7454eeb88223baa784c0e70c9203a2783c59b0b32189a782c0e701d219246d84f03875608ac2a485e09d37164474d4f019cfa189c2cd84049dff14b41c64efd8b221dba717c03b1c5d38962cb842f0be6389277dced50e0a018277cc8210df503c61d58ded1af503ae078800f01d53bde26786269deb126c2594ef3882a150429e8e7d09fe13ec34d8ddc9de30d4c3da4eef882a3bb635385ba9dd7150c7474ee988d20e2a773c5431dcb0f646b44ee38d0616ea770c3c7072d3b7e37286e30cde1b1a76ec3570cf61b1a6f1c5411bc53b6e1f883fd0b7d3b66242839a9daf0f641cb4ed5884e35c2769c5970be616fa768c4770906189a75cc035090a3ae2767c71510721af2766c03701dd3a8e0168ea28ddf1fd43774ecb8a3a12e2764c0b102ae04ea763cd7701151cb6396870b01153b16383808a81230244761cd7504413b06322848e9d7f19142a34ebd8ab20eb275dc78d09821c4a75cc3db07293ade02980209d6b08c4759870701193ace3a78eb18b1a08c41104eaf8b1a1bcc3d44ead8b1a1dba755ce8d07193aa632382cd1b61358e1188d8f1ac53a9e38987ec9d4b3a841104ea38b4a367c74a4ea18eae1ea274fc51d096d3a7620d87e282c7058c7274e9b847e088274cc78506d104f6260813c9d2f169c1f684ea9d2b11a41c84e938a9215e2748c7ff0ba93a162608e729c9f02f40a24e47885e38962ac85e09c3700fc0454d71807e364a6b1c58d0462088a6b0c67b06ae0b92617c2391af53086002808a9063161c11c85d690530f3c1d848278ab20ec2411c0570f1520866bb8819846235ea285c7db0a15204601f880f84620232406c6591ac5202e20e8e84900f10cc72344898a3612223fcc59f1c9d048e01981228fbf194470d47dd8ca235822a8c6510aa1154e32885528a9b19442a6454f8ca2153a1c5c37907150e3e1bc838e87230de41c8438d86f20e32249c65309251f563298d708cbb193432e44958ca6125235ec64f0d791afe32786be8d73193c35c46bb8c9e1aea1d3c37b074d0eae1bd83aa87530dec1d447b584d630823d1cc2f083a1ed23c5c42f1c491dde3c587768eff20643d1429590320a52379c77f0de51d5e3bf87568e971dfc3a547318efe1cc238ec77f0e391c3e3bf870e8edf208c3b746e990461ba23a1c8230e851e863ee87a081731f7405c47c38fba1f0a3dbc7dd0f6d1f1e40387de8f3f201c3cf441b9052106a376c8290dd91f1641488268e6720c4399477d8faa1df2375c8110dd51e6e408879a8e27208438946e790421b9a3d3c8210ff11836407860c8f4b203430647a390161832263c7c7098d1e863e284c687df1e941f7476f8f460fba3b6c7a707dd1c4e3d083ee852b1dbc14a47118eda0a5205cc71301711bb638880b880171bb400546e98dd2002a379c6f300151bbe377800a8dd71bac00546e78dce002a6bdc4251af53a3e01a83969c2b0df470a4e13868e384a6d1c2c51b450ed61bf83b4875b0dfc1d6499f8582267a175c26b05d50ba613582e88d8f19543634461870211821cac37d07290a0e13482829acb195c6b245638cae158a1d9c37f07650ebe1bf83ae8a570e0c295439386fa0e4a1cdc37d07350e661be8398872f0df41cb41e584da079224dc65909352a463268a909ad30df46b44e8d8f1e1bf2745c42f080939f62658e7c8fff1f543ff4e898a7e15143134e879b3e1692381c77f0e053a161de84429b070a543068d830ed93a0e31f86b49d030b2416880e68e9b1fb4410874d044139fe6a886891aa939f62648626985f30bc2118d569cf708641594e798de21cba3b8c2950f161dc2394c8230e5132ce73c815902be32ca73cccf902a2332273bc2cf06e939d641a88170cb539be2c185810a46158a6f9c37d081e0f7401a8df2880f0df4203839496c32d7c5b082b29adb09ac6b647fd839e1b8a3e7c7cf0ffa1e4a734c6890b4d3956737874c9c8f1b1412185e285cf09ac1aa82e69c8b229c466824f118d377e4378081119936ae13582e693b7120427c43e386ce0972181c303084a107463280a107c51f9640c87e48ec31dfc3b0480988b6189a3f7c5f70dbd0f8e181841d07c6345a20dc8090c190f8e1818425083a) (ReplayFast.packedGroup 6 0x429631b8278a1470b24850c6431b6130a661c82d918511bbe2c686ef0b49427e33186bc86a70d4c1754f4f86a6178a6e8cdd11e9d3e360158f8ca13b054c044509b9bf21af284ccd9d043d425e32e90958d1e424e3e288149e27109c7898e9aa0cf109c8334fc78c563f1a848c6ab09fd423e1658dbc852b19b435e4049808e012414a4f03884a3c0a846c64901ca372273cc6b30b8104ee26082d9027639e4111508b890212e2047c08f1efa0972844c25b057a0972843c16f010542163588626a107015c010507b9daa08e483d5081901e40566bb9014a0ff08c483ec80f20f73df412d50798a0e1112111c591044541de169821aa0e701141de9072a0eb0ab410d5073827e202a838c2cd04fd41be0868fcaa0cf419c046506d820e0702835c00f01053e3e7c7843ea0d3011c0c7808a9d8f3b1c03150678e1a1ffc2eb47378baa1cbe3ab880087d7014c1d8413f9f0e0192004c3e900120fac09d82d90e5e1bc4112413b85b2056409f4089831606fc39c87370e5235dc047808907ca001409d5065859609fa831c15f1cc9418602b8826a0bf107c69c4fa587ea3e9282ec3490d7d416e28f8550a0b3107c2f48444a0af107c2215055906a1af2781c04b1aee1e64781808ca0a7163416c876d0de2106a828c36704bd413e2608153027541362f7858d088a412e03485a4a09300a41df838aa0470f6423e90228b5b105420185ad0a01411e02283aa89cf0e2c3e784e69f97084c0004f85882a3e123bdc41f195911ce15c8fca851b03f43ea411789be18d4239410f822e0a3408746b98cc61ae202cc0590ef5411620983949f4305bc7d0504380ea0b4c097439b80720e6a095c03f084204ac0315041901a12c281fc0450776018a81ec45308dd40ee02b8431075d3af62178ebca07310946374e618ebe398281bc1e7060d40d61df8440a067107c2f68442a0630edc221502f881e0e6a816cf83088540ae28a8fdaa0530cdc7ad5027884a3fa2812c17f01d5408e2078392949306040754a478c5e19724ddc4170306020a4dbca47149226dc17789ba9493291c17882f51491408601f8ec700c9068e134826f0345294e2ac85e1048a20a602b8828948f26e452382fb14a5405e1358269202d299e35186e494a340845338a5105de297a810d02114a60bdc524502185e60bf4523501f80523aac80e500d81c6403280ec3bf0052018a80dc42101193b36134826f1d99406635584fca02f05ec1b886ab065940563d58442a02717d47de46f5858e033c37a50118a7a39f2807c40307f617dc2aa85e0a01b1924142500b8cc63f4c34788338f8a20ca3ebcdf90fad4026016838aa00f110c0168fe2a00b18c47a750038ee62092800c3e1096d3ffe20e84429ffb100c1fd8ffb8cae19542ef4ff9804e3fde01f80649feb01641d84e8d9d1a362a6facdf51af53e0612e83030ebe3e027f9c1551a2d37c62158df09fe3161c20f87129fdf17bc2224fed8e220ee47f5c7ad0f1e3ba2281c04b075513f627e83f50a053fa602583a89d0b3a1406b82f709d93b262608ec89fcf1f3c27647318e621f4a7f2c38b0f9e13a2388c3b91f1109ee13d80e68837163411242c3808a0ea20c8c02906f213043d687ab0f5e1e3c3b78d770dfe0e2c2c4858b0116018c032846708ca106c0c88193058607cc3884fe39c160e2a339c00d002a13340b781491b52020c27f835506261ed22e2c62d0cb516f62de83f70b89045607a81b3022919c6338867308093f860e4809903493f7e1a386ba844708cc1114fdd877211027edc41702f213ea7ecc66d1bf93f5e1a58daa9fab18d4272868e9fa7198c35d4fd18c6a0afc17e8dea8deb18bc37a81109f9f0cf41b44fcd86760da2708c3271c213f2e067811085cf05041734fc986763f1e160865d1f8b37441b44fc38a3a12ca1f3c3e70f5e110a7e0c5ef10153efe21084431f2602327dec5970b813eee20584509f733e0c4054fb78b0a17027c2c5131f093ed62cb8eec9f671f7c7d8c7e91f5f1f0c3ea4fad89f6140c25d86831f571c4c3f685a69d3b3a743ef4f55808a3d527d4c4910a0a12ca7d3cf3f1c9d3e9620185be9f4714b42a4820d0af53e8626684fa9f3f100c27d4f9d806e05fc0414f0d804a3c327cdc47508fe3c1a7ccc1671c9d04ae7c38440823b04ac08e82b29d8f3b1c37d4f978d4e146427f84030b753e5676387aa9f271c3c3d94f9189823e3e38987aa9f1b02c42608eae9f1702c47624f898a0e11023a5c74b0fed3e1e38187b28ddb1bb43884f858d4e13e27c1c79b0f5d3e063d884429eff13043b74f7d9aee1d627bdc75f04bd3de61188f779b3a3d42733c37f1ccd3dd63a78d869ee70a7414c81a49ac710946b147f18fe21d140f64f71805210941dd8e1b1bea0e327b7c3fb0136393a7b6c6471b613a46748876c9b2b36541c64f63877600a47b14f6b8cea36aa78cc03707b23c627b4c52d1ad13a9e2c38ea71e6136566ca81ec9ecf108c77e4f658e0601927b1cd8b0a6e3aaa7b0c21313253d7e3a782209e2f00dc2098f169ebb163475385a49eb71dc440f4f59805e14dc1c84f5780961094045449989320eba7aac4bf097a00a41dd83a900c603dc1c5838d07520eac233851f1b093bae1ee8eea9e2f0f6478b4f35890a3cd2733c42f1ccd3d4e11c808e9ea316341104f1182923c440a24f2f80a6))) (q (q (ReplayFast.packedGroup 6 0x2845244e398a3a38e2111c2d904453b26090817301cd17762ed85dd0af51cc68bb87311d9117562c385d49c5738ac2d547cf9dd21f3c8bbc4c108d2055c274517584661644752502da05a0b0a8b9c17501d13ece022802900ca0b0c1d590e701ee3eca8b8c4c121b34364221516fa1720a0c32184fca2db187c3634e51a14203aa524ce51013e29248b545a9871a367c2d4516b9816458c6aa51698ace0ed28b3c58708461c4a8b2c58708461dba8b1c53722bf084c6ca515d8f860a328adc46708ca36127e5c7c309253d1e014810d1dd211a40ae8f469c7b1a247d54a49813e39445244c9b8bd238f23d0c7a10f4929261f38d0522b629241f38c9a995f17dc2bd4c9b993640cc657915f1a95326e3d68c9b073a1d3c6c3915c99371ebc37f8fca94930f9c8ad8a49206632bc64d515da2ba357a657cd5f073a457264dcc9b0f2e1c0c7e54c9b995e00a41bc904908c63f2c37e86fb0e86084c64d82291f3a32aa64dc1e904e2060c655803701de02bc64d4fcb9b16352a657c02906f204347e586fd0df61d0c3c79049042632ba812c27503d132be0f480c919371b9c0228d4a94931ec43af8a490bda08cc109825a94931eb43c7904908c61ebc37f87430052292410981e9000209c4083810d204a32ba524d1630fe600a43d6878f2092118c3d786ff0e86326c7ce821303d200041388107149208a264dcd8b1935458e3d786ff20dd458621883cf225744ac2a483b0a2bf1c446ad49d585b205444ea515d8fe6352a8adc3e7182d3c6e2298f1b2079456634491578b0e169a74bc68902be3a5a8aac36704660972791c1671e45454e85a91518fce206a414c43110513d361548f4ca29f0d3c18e8374a29313047524e3d8a6e452208cce3d04b502ee0198119017603a28a6c5492255452e1f08daea1c305a40a44e878a5a35f23aac3e121c10f9e2f78755005e14dc3c883e71d0d45262c38e86a28f1304829512b8b2244aa8a2c35b069a1b825c4cab515720eec5c44ab5877e0ee455a511d886244723f8c7f11af9450e3fa858d227e35f26fbc14f1bed44fe378874903da09441105061898244fa728d0611ca2027c89d51418b1a07b43a585a89f57161c2f58faaa27f054c274513d802a05bc0498da8a27734fc1dd8c0aa10f105c84351398fb614223a6c58d0e993cae79584b89d4f0de4753513784ea0c1a89acff10f550306060814a8e9b1d3471f4e5187720efc8308e50a24b05bc2668500a0c3449404f90609cb308cc72c5061a0c2355286ace030eb5418683090d5181544ce1b382d904ba42643ac50d5805217ac109853721a941861db90611aad44c605e816701d144be28991209cb33c7c72c8f30a24b027c1df83b7182e418460c8587083e17bc2188057076215248924f4b9e961012805c469201544b62c882330e6f1cdc6c3512584664494798512b84661752894c34f06e9449e0b390c0a24b17543d387ec8d63448427d86b11cf9448e89086a31cf9448627f84fd08fe39f288fc3f50806170288ec6570cb2015c1da45ad882a16f42d685c2a23713045ef5119883a300a88bc41f083a33da88ac65707693c0620a8f00a1f310542dd840309f13c761f890f89c9f02f478e8e4ea227041c1068000a2231304665510f84d209ac198510d84de09ac0a4510b8772110a771c5851dc53ffe1dc8ffea21317ec2df4ef78a3611426c6c40b1b19382e2688ef6888f0e2c7058446a20f0fd420185c2a20b0fc41fe85c2a207196408182b2a2030cac0a08332a1ff195c2bd4d95805e36527c5c4251f1514fe1ec853e8d5b053c3564f1582a63c52762c4251d8942ee31e90ba9e2708fc7894673882e19ca388c41d0e21407e1df901e9f2f10547cb4fc98c563f226b1c04b1ac520c62f588309fd310947f450fd8c5a19727f0c3591fc102e613380b89d2b00b474a4db783ee36da87dc33d213d140e21285029fb30d0c7ec4f3580763cd2743ce8707193e7620b8f9ca11b0c6484650a38636428a822c03920890e6e209839aa01b0b348064e118c86384287cc3fd0b8143de28284fea1eb43c42214e79882a39e2879c6e70df60192878ce0b071943be1f08582a1db0d3412650eb8dd61c2213dc12704f51eee3dd85de9c2f00e470b4e4182d63902747c3c91d1d43a62098e48a1cf011480e4feb9fd63e22872c41d077a411a871c5970bc14386795807aa1bf20843d550dd87721d52759ceb30f59436e3a28750a1b33ab43d64e2181b600823f9c0571e911c761c087f281ab141c1df802908d204340ae8e210e061c7406a504ba096202a86bc7cb1c0613a41f685a4a1ab08cc0f6825b0e8a1d72869c41f0bd2110a76cc03b1db1434601c90cea047150c81150cf88220f5c2a18396872710441e2854307253cde0868990881f103c79b408d8f1a1e5c3c88d770e061ebc046806504a2110a7d0c4171f4136066c081e8a19b084c01f802721893fa61dd8fe8a19700e423e9044a19310847c450c7806e020a862c06521871bec6bb86fd0e9e0b727b2cf650f2d3bc61898ef0a18302f40a150bf8cd21a3a85ec63b04f142ee06884e1207942e632480e31e5142de0fb85cb0fb942d631690b3858a1972858c2c7148d42be3c288170cbd42b6160865e852b0d0c14a50ab9bf2427a4edc51313b5426e84d8812a15303dc0884dd18c623742853c62b0cb9) (ReplayFast.packedGroup 6 0x2b4c57e858d083a08c40c58090907f0a8c1508297054a2c6c5cc8af31f162cba377c16d23e508768fb80511d6e00f410e8ae908423ad2245cd751ea108768fb8051007a104c8fc841d0bde450c826870d0f62141c4078ae4827f47dc06380511d6e01c4005822723f62c045a88b3d15ba00ac40c91430e19031e038800b044e10dc8fb899923ee10dc038800b044e087409f82970546086c01e80c7157a2a6c5649185005617bc55080b1015a015c559837b083a1bbc375852d0f5e40c46b440c7854a0a5c038821d025e089c21b91f70916009c1098843004e00f4134810d00c220fc4ca80810dfa264406386e8827f01c410e800b044e10dc8fb813f13332a945a88213004e17bc8398b3d0917015c056421d82fa122a09fc2970546086c038800b044e10dc8fb803d054a09ac137812f027e02b402b809302860874109802709ea210e58c8b090bde41ca27ac15d1e6d08765508a9b15922acc1bd841d1f1904fe040800b886e01c48fb803d0072104c15182971c2e26ec0a6816d02fa13d410d80ad00ae02544ce82a5052e04bc0058aa5167a2c84580802504260dec1de80b121e5002e283821d00162a6c5848213004e10741de813f1f11002e283802b021a2a8455984c101620dec20e800b0dce1bac7578d9b0f560fbc56484eb20f2161434185e70b81087614b82a3043609ac4cd89931086266410e821323fe0944550841d1f2211124cec2a5052e04bc5a28b11157a04347b044f580e2385c0be816d029a00e44dd91f7007a0df415182a1054a3adc028806f00d60674122904508c6267427a8b2d16222e347c58aee933b2cf456e8b2116020dec40c80b10d5b00ac87544f58a0e13d457e8ad3031608c44fe44f584d200ac27a8ad7164e08c41bd8819133228f438380c50dd113d631186210c2e189426080b109d21f246bb87270dce1ab41bd91b480e347dc21b8b491dce01c45b585ef09ea3adc028830315c63acc83c8f3316bd13d60388aa916923b9c5b5858d0bde104c8fb8437015a015c5ae904b077a14b48ea8ed9160501c68cd8b4906ce3b9c150829706ea47dc21b80ad012608a43108617052e0a9413582691c2e29444ff86b509ea01c4532812f03662672901c0811391466e773822905420a5c1ba837d0c42185c13582691c2e2944037919b20892b965728442a403084c56751ff84262aca8fec26b04d2282c0408da6a3f714b4874448b890a3b32038c48b00e147e62968e4895cb2b9457751f786fa00e471351f5890a41128e4c02b23913ade0188eb69f1700ac7c54ae5877237cc57251f385420a94135826f23e306940a151ef877e2b0a8f6c6f11d3547ae6dc8aad077a2dba6dcc3bf1b7120d641a87bf09293ade136826f06fe3ada8c2c16f23c500ce240803280e305fc766403580a200d2019c033024a4612037c06f00e2389a8f4c637217d479e1138e1ca3cb02c478a51e3899a4432887c1830d66089c88751e18bda2b3a8efc5411e014776296918e9fe3001c7f850e1817a0b8487051db8c8e189a8ecd1910fea1ec440544c78ee2131a8ebc4630a5a40f2808c5412021060628981808e971d2c0f74ee58a5a3b928eac04510163e1c78651d39e662ff28e8c3bd17c9473e1dc8bfa81b303641c5516f859a45ba7d1c04507721eb43d587af0f1e1e6437f838d21ca3e8c03250f98a5a3e6e28986a7082a43e47cd85ba82e310540b851cd81f2456a376c0f90dd902e607c80b8a3970b6465e4a71817a438201ac37d006a389a39bc5910e6d293646481e711ad034e015815b01a528365268a0d03ce29c28e4c27503dd1ce63a1873880d301a48c74b1b96362c641594c9b805e326a8e3c52d1db547161f085809cab00bc72a8f1ea32f03fc782508581fe06820b8c6b302e11a7e34f90849cdf195c307861b232d36fe30c8dbe88f7469473740bf88f602fc074504f864603b2610c18b1842413a71dc4631c75470e1c6838b0a5a118c2d651c1883a3f728dfcc711e5e31728dec275149d4676214919ca377102c8dcc429091146de09083cf1d9540f635390f88e4340f407b8720a36b2ba45758626a367100c28051b1883e31c2390c72102213aae2968eaaa35f0f4c1d751a3a34645728d6c6950c4d46ae35984150b85457628190271eae35ec0fb87dd22ba1fa28d4c3510bc5469e029914aa30b09bc8c251a58cae16028d1cd7b0b96140a8d0c52d1cd70f7c735519f8d060c1a3dec0f70f7945de1349176a33b0f34228519b89ee1ad28ccd0db03d90f2e1e583b08b5314dc2d44b33854e158a598cb3116660aca751c5371d4503663c9871901b1465e2a3857ea32b014c1d94ebb9d763ba2763c03f1d8d44d689a90d29ca304840ba84811ca2462a8c9c6550dc546462c385e90b4d463e2c385e90b493f8e7f18442a033148c31f85829bbb15642c045238b06160429185468c9f11fc6ee45d38c9e19442e94171899a05c427f4e6b8c02160a28bcbd908d23052204c4090a2e39aa0c0c1812031463628e86e2a317145424084fc817302e43d25189824214540ba84fd03c2428c0755173824212048b95187893612d28c2c26901d93cb679680eca30718fc2a35181905e1aea3ebc6bd0fae14322eac41f0ba945fe1dc83bf1805422e092908aa22712e48898582a2fb1524872517b85e609728bcc11d03c145de16482b29493)) (q (ReplayFast.packedGroup 6 0x20bc8024ab38a0e17bc83c87ad0f96380c74b4aa5844e1aa48094aa18bda107c2224a9b83163d5a54ac1b11f992a0e328851f1d3929fe2cc852a94cb1054353901294c70efc6ca4a538a2642423abc757044929460058b7294333ee487249ad820e26b24ffc05708620ec2075c175024203aa4e8cd751e3d268610989d08c4726843118b7c81d7120407547a5a1e240d2311cbb11342269c31187a493a300fc862462384de188a421c3cf1bb9188e4e883bf052e0a8c10d85e7001609ac1348623079e17b42c0855924022c7450c827510862db2311c9d1052e0a8c10d89ff0c460a8c2b18029077e179c2f68b9b1b163aac2bd49ff8b2e274430b862513fe123c005851d052e0a8c10d8625054a126c259810717260114873901f0df614b43cc917d195d27fe1df85e70016105480b86a70b7614b4014838d0f2e1c0c6cb89ff04ea362c58449ff9b162d724e8c2970546086c2f3800b0c4a0a948f0859714a227fc1378a9b0a3a2744716837109362aa413a8a53082a16ec2968d9694a7185c312848f1497076425949d19536185c31282690d4e1aa42478abd155211a40b08275149602044e84a51876e37748f547a584de1e9250ec7b120ad09be005826904de00dc76447a5934e1e9450e4a418142002a50ec00b014247bc50383790016287454d8acf2066107c2c887ad0f561c4c3c784bb07163ba4231902b1579287650e8a0915ed28761bc800b083e415c3d687ab0f1e35dc1c584631ae22b4c774859115de1c4c28a8a0d89763f6a502c3bf20663e4c76a47a5934e281c5d887a514092826210803f2101281e014802d153528165d8800b04d609a4502884382ee089c4214a05934e2ec414b82a3043636e41348a05161247fc5ae85f304ea2872502c5c7134e002c20e910b0f5635dc502881901422a5a502c41d22161eb43c7838b071a28063d786ff0f561e647d949ff8b2e0a8c15089f98fe6091472347a5885e165c15182a10f4909b6136826f06fe420a4e4c4150a5a3bb2094c1291d9526de0948e9e935b118c76549a7814e002a4d0cee71761267620885431dc1266e2f689998426361c1198e4d04b52656152849a9323205432e48a59056205c802483f80523e8a3e7cf7d04ad1e962fa8a528ddf141c0168feb08d20f947f2421d8bf61b9207cc90705de2472063c3b907cd01f620e8fec80df0ee402580c6801701f404f800b00fa2df40178eb700de2cf456e841d0772206438387091aee1e3c3cd87ab0716409c7ee8463092214141f084b080df0a8c1508245001601f407c8b7d005e3adc14b821d06ea1bbc11887a5010228fc463836700de2d741dc8a408f4b0a8414b8375054a09ac13491f3033a1e941b38a8314fe0bd44e447a584d62d74591818b1d8a280409a89a08ddf0a8414b80f9001601f45be821d06ea3adc31186210c2e18948da8ae307720d9c377808104d647cc4ea8ad68ddf298c466806e843b0a8c1508245083201f475b80310c46188430b8625054a1bbc113910f033a020c0be821d236a2b5c5778ad30772141c3e7421d8462231c4fe806f031629041dc8b2681f301f475b800b16fa10dc1308379005e292410e8a9517322bcc02583b9103208c438387090e9e1e3c374879b04420e2c1c68457204e16542c986390f4a03e47d7421d8bde0f9c3a683b904622ba209cc2310e99031e2f7809584623efa048c3bf07cd01fe2db854680fb002c21b82a1052e09ac056807d00fe0204049809515422a945568a49044e0dd40488aa8812b10dc056807d010201fc04982970546086c1508213018e089c1ba809516462c841b391fc818f10dc00580ad00fa020403f8213004e09a41378a49170208742f78ecd01ce41cc2508b6f095a40ea04ac437015a01f4040807f0426009c14b82a304360a84136826f06ea031c09c88650042015c04a89a7135a2d74129907282732cd40a781531606068c5af40c784d609a416c91fd1356025e17d8a14812709ac1378143221a024c1ff8e2680fb10dc056826d04de01f441f8021012a025c049800b018e1064136826f107e008401e80571322009c8f582970546086c10980650dfa1bec37f87430f5e28144fc826d04de031c70e883f0042015c00582970546086c1358a09114a00f420c82a1054a07b411986e70a5a04e47698b8316622d5c5cd913d02ce1c444ce4991a3d60a5c151821b155a2acc4c88d95140a14b41198ed3159d264620e89910bce17cc885920113273dd43d64991883a00bc1348991071a14b40f38ed323c2293a4c8c7950f1a1bc43cc8d8707562b3c2a490e2907f0a5c151821b158613d610988a680fb10dc05680c705420a5c1358269006e01f44c88375107e13d44db8b34932309ac13488438d520cc241fc2a1052e09ac1348375136e2aa227ac213001608741df82a5052e04bc151821b04d609a44c9810d1b2a282450389a50a5a0bd40dc81b71606283450586d9066108761528297025e0a8c10d8b37155a2c1410984f5021a2de44c89185029e2c92063c2970546086c005843704da0a941378a49166e2e0455685ef0426009c453907316de015c0108037025e2c14086899281230d9c4ea40718a0e4132005c071007247dc0638091001504fe04089a0812309a4137817d00d6039a005c07123ee031c02886ef1d6e002c113803d027e20fc10e802b1612) (ReplayFast.packedGroup 6 0x15fa79acf53029a42e479e89c31c2a0d3c79b90c11e6a3b341668f609ecf29240564f61829a13f40568f6d073632c45248cb98bf61b72658ccb91962339c0a88cbe9973343465c815319b13d4e79e8ecd0c021b7279ec2cd214132c60af815919613cde79a814d22de3cf479b833a9e7b0cec0b0815f19013cde67f815b19493cd61b68e149e1f3fcc6644c779a2e05840ac8c769c2b0b3470a4f07859a0d3470ac3751c2a45da77ec2cd20e236c40ff861303c9072e0e5834f03413bb606e90709dc30fcc1ff84fa9857054c6154ed98db613f24f2c3f72365278e32a86dc93c327844f284df13c5118623086810c4d3b3632a835122ed06768f8819c9c2b183c0908282841338540974203840608224e1c2cd0696270c6d84ec989ca138c4a54209841207fa762c4af0b053abe1a582e49d5719d47eb49c38c220b924dfc5ef0bd634ba3b4c0fd058a1da24dec9bf1386137c4de4e21894e0ec424d41ff81c238820fdc1ff03f50d660fe809906b13a76169904300ea41d274cc66d1d2f37e4743c2331fbd176e2ed82469ccf0fec24440f1809610940784e6388423acc7f741fb83f60082713c0cb21791afe32e882f0d7d38662fd8d96872300bc1c84d9988663662704c5190d4e13f22aac5550af1380673d807a9be30fdc7cf4ded8c6240146eecf3d1029371e013875b1b731d0c0f44d979b2e3c1c35085410b79365e2df85c10a8214f48d64d91804e01826c4c2d91961361619d82d9196d16a601785a89aeb184430e85469a3b0dfc68e452983ca14a429385789ae319b435d4d1d88521012625c17d1895346e17182e5017a134433e4d19854e0a6410d4997804e265a0c8c03f0842110c0c88fbe9a2b3d5c7c991c09a1f01a482c4cdf81ee3612657c55714fd2c861fb8b20991713442678e889897106411390c6984319a434690031bf92fc630e861f09360ab42b14bb1859642823e7c1fd0f9d1a4634886030d252eae15a8e011f9d2e6e0ef8374973318c45c6cdc720092e0e1bd8045077a43ca5bcc5ed20e52dbe01382131b112ba620a8ae896d70bdc8f44a95857e2a525b4c48123112d9e0e2914e96cb0dec7b34831884e20c25b1c0a314912d7e05e8fa6954b1064552417582ea462a5abc2c5214d2d4607f8fe0967f002c59f4b458c462eaa59ec4371f012cde2d08f80966b00ac37342db84ca0b6a598c51b1be1265e40c8d91132d2cbe36085de95af107456b8c2e8bcb35dc3cc915c8bab062c210803f1f2a40d2078c5e30bbe08ac2a480f0881f17a42ea43d786f6459a19dc40f0676027c625433b87ae345c2f282390bda107c5b18b671e263a6c3788d9d0e1a1ec43ac8d93088a097484481b50676012474c4ad38f5a2b4c3d545e5881e2cbc68e840f1e5e34541eb8d17083a2cc4687841300620f741ca84631c9214b42f28d1b0bde103c1eb8d171be63ae468c8c8b0a0e057483c90d70f592cc61eb8d170bca346c2078f2f018e34522f2c40f0bca2cbe0538cde8bcb0f5c68b89a1189610842f28d0f081e3cbc68a85f321be3f742828b6916ca1c4468c8a099f363bcc0408a649343027c20745e59dd6103e1eb8d1717e2179462580a119be28244d08d15008a10742078d191f121ebc37f8b19804e084c032440f97e2268468a840f1a363ccc58c8d0e965b14f48ef49a186fe17946258431081e346c20c8b2d080a12ec1eb8d171342343c1bc8a090fe6347420f90331dfa1eb2596c40f1a360f5c68b85e51896015c50485971a3a107c81985ed0f621ffc8b04a09881e346c5f883d71a2e0ef41df8d151a1e268601c899c8bcb2fc401383d71a2e10845f8803f101e1c1c3a185e51a1e265e4d08213076e3da40f645e597e200a41eb8d17077e2682207cbf1081e343c1eb80911a2d103e4cb8d1d17e20f5c68b8b6916ca104c01c840f1896108401f85ef14120edc1de8d69208a34543228477085e14fc109859d1cce41f433c822b0bc928261eb8d170bde2fc42078a089637084c7fc440f932e34745f883d71a2e103c1de8b1a881f0f5c68b80a119be17bc01c85a1165a110c70c8303081e3462596c3d71a2e2fc40508cdf0bde084c20987ad0f5e380c37f8001021a322c7438ed8932f2cb462583d70b42292468780a119be345c2f48bf10426009c8398d150072104c1eb8d171e6a0f142078c8b1ad241144ff903b1a3204342b4849d0942141c4cb4b2d87ae345c2f48bf1007e2cb46878ed504721c1c7df8e03076e35a42968d7e965b2fc401f83d71a2e17a41df8b27847e3efa592c4431f0e3c3a590c59f0a7d2c7621085ef1d66110a58dc7f31a2928265048c4a96330f5c68b841d00520efc1098d8b20e61bf437d86ff0bce1e3c3cc87af07160e341618fdd08c614b42488505207a346477487110966322c0908cde885735fc7028c2e88131eec12243d7961210b421584291896347468a8c2f0e0e1c2470186ff07ae343c6c5840887af0f5c01c8d69219e14b46bf8d1a9613103424445ff8bfe146c7dd44078856122201dc03b080d2c062138f52881302a45f843d587aa432a1e6c429079a102257bc49b096d2bce6f6902686b30d6412647cf86b2440a242c2310f9e203a203c3d5090a101a577c4d121c12ba63538e0895cb1a9c7314add844e26ea56bc5ed1aee1eac83c4ad38e5235dc6104ac98b0e17ac7344abd852a)))) (q (q (q (ReplayFast.packedGroup 6 0x2db201ac00b02ee188c00582a305420a5c1528b6d083e05e40b9816516c22c0c59184c100563a9c5ac803923ee00f483e8ae3006a09b4554907316b9025e31180970b1a096204bc26b04d2025c6d389e90c360bdc17c89a88c3709ac1348a15060226aa12cc26b04d2230412c8a25142a26ac36886d70db628b45148a2b144e198c318900509c6425212cc8c1001617dc2f389b513da26cc19f861b04b127b636b89ec936723042fb800b136a188c2d0826b04d226cc802881313e2282c196822893e317dc2f383710da22db44f88229142127c674c8d871c9a09624d9ca2f136628dc3688825215628e24d9ca2f0dae28bc4d98a370db62dac2718a34936b09a450b837113e1230600581a904d609a446089b5142927c65b682a3054209a41198247142526d619b8a1f05822696857836891830d7c00581a9056a27c419b83690f0a1e043c18765102e1dcc6fc87c5200a230436489f29183188c2fb82a305420a5c152826b04d20cb45b6841f134a2d845b591e3118226d459181371f5526962d08a370cd242941148dfd02ae26924f8c35f001606a42fb82a305420a5c152826b04d226ac4fa8a2b065a27c44fb8b6093e30d7c135800b035227d428c8621054227c24fbc26b0016138c28e8a2693eb0ad43648a2d145237447e749f3852a28e204bc26b04d227cc178809693e709ac13489a905de26aa4f8c6c70dc127be271868e93db28bc3648631075e28ca4f4c26b04d21b4436b8a3b1456288455e8a3693c309ac1348a1705ee28924e2c26b04d23974135826905e60bf450a47f19afa3814407474d846235f486a825a8c373d7c3ad459f949200d45b940098012451a293c0270917084c3f843f7884241f21ccc231072b122c40c431b968a2dcc524874d040708c457641ff8f1600341e38ebd07ee167c1ca839708b63a22070c34501ea1be2039c3bf13d101ae01f901e80ab0b34035831b06320c5c0398647138a0764097861b01c20e641b589d922ee01540ff85270405186e30d820293b30df41c184010a8e17ec4de49cd87020df41f984ff091d271603982cd024a36f24e0c6810e3926f61be83f30b82151a4dcc9e51cf1118684989b0841318bc32d42039896385c2a34073a01a01ca06dc0db1bae31fa06dc15302ba31d2039c06b06360c6418b80db059a09a403989bd06d6080a06dc209024a036a052c0a51491036e06d89d916c60764035820901c20c5c18c83998106103405640db88c201cc10480e1073201ac06d89e1062e0c64166808307e604945fc8213141e07ec10d446180e60824070839900d627844ec831706320c2404183f514e234c4041840d03b2041c5b185371a02354c6688c6b005e062c23081251825118621083bf1d8d082616681d90412410c03989e100d6160c36d84609067424c85f44618b061b4418b831906120c6c17689bd050a18a423089c113720ebc4e2446188c2273452e8a7914f619a44d8834310652736316865b102a1f1431689cd14de26c452b49cd90261dcc31689cd14d2297c53e83871fb232440a78ce6939b20543e289b11faa198c530446194ee29b452c8a75141e18d42728669058a425a101c6db13cd01ce257806b062e0c6418d89bd00d607641668077025e09f403984a7095e278418b831906120c6c4f684610da2036c04183f3139a080c2bd446183b20abc06d807704d21b742268083015a0fcc1fa83f700aa11840f181fe93db0c6c1b58ecd06be09c48bb8abf0dba084c2f38dc704bd01ce16680e100e604ba4f5ca4907c202b24f4c421164926f64de89eb13d229ca4f5c4e509c629aa4f4c4e114dd279e4f3858293c3144c4f049e79ade15e24f0c06b06320c6c80684fc93bb00c470e483390661af24ecc06b06360c5c0a349cd87e607ea035c2cd00d60a9c1ba812120e11f5e33183490fad0b7e1a082de812b012c1dc809493870d2484f49b185f242fa4d1c65b1ce21432417c86d10e6220c43f862f075d1da643c80208c2721c401041e58b9a3f7a0a3c5fb0b7901ae7768147217201ac36b8ed880d7051c783806b0c2642e470a83351d9a270c28984fd13b227c45d8866d03c9184e0a390b9059a141485084fc828f0b34850814683cb27c44e689e713de27b44d8862f0b9a46048594147a0e20494166821b04d238541558e29028e01ac1a78ecd13863aa465b81e48737345c5f683bd1a15079616690b9105e0e6c65c86dd0bee39ac2f3833b0c26268c3b489f513ba27dc4f981e50b89268e7b38d308ed327843448c171a6e0efc6aa4613820e0edc25383cf0f461da44d186890d0e355468285070c25268e6088d311aa200a45248b2518d11da64fa89a3136a27ac3b489e8996f1b6c762482f81ba06120a3ceed028d184e4f789d913e20ebe32d81e5905e0a520a3c9c31c2a0d3c860907080d738541a78f071d9a270c166814d1e6a1b6c03590c10286051c14184a5002a0fec20186130c8e12bc2f183af03bb158c2bc406b9e6a077420082cd1c2a3db477e86db095e01ac68c858283bb0b3479a81dd0db61b640f28f6d1ec2144c65b4f61883216ea0f2cf3503ba168479b8513059a42e40a6839b19620b348388db101c2184c04181e507e610345b181ff00d602b279bc5a1045132de79b833b02be056465b4f37867634040a88cd087373db41cd4f359e6e049479a4f5380ea) (ReplayFast.packedGroup 6 0x345a70acd61123d36ee00980191b7538161098bec95a708cc5694dfb88020fcc1fc85f30bc215a42dd4dd78c462dca6eac6550cde1c726e8c4df10ed373645e81e7120d372e1be8bf906fa0dfc69483bd1a4109f6009801d090e09f40764dc3805e0e32581c3ff1605370643d83a110e9369e10085629b37243c4378b2505ea2ec447d4d7f8c920a1a6a9c8fb05ee243a65fcf27124d32de46682f311bd31d646682ef119131ce44689170366212a5d6c8c9173f232c17b88de971b454c3ef4b838a0e28ea500c029011a0e2c1c6842114023f025b6c5ed22152d86234900696bb084c5c14b59926a242c17789208e4f05540168726964b21bc48782f912692c8e02991ae962b1ebc8e04b03803a0514188814a95db1b043404a4b8a3a292a571cfe71d292b4e1188c5691830ac40d24693a08a35a4231852d1c5613b213fc8150f8a37642f385a30dca1a4c34582c905da2304061827e93df18ac33189ee849b0a6414d8099049a2b3e2e386b8838b0d3c0e28374957f198c7ea4abd869a2ab252cc2c714b12ab60ec8e5a955317ac0249190951319d435a4a8585e20bec54442918c563f1c32e82911b9d2a061638dd5148d29fe15c80cb0c6e0c046e14a7d86323722452c8a516d529ee4d8815306d129e6272876694ef16dc7414a758c9212e24f4c14106aa0c523dfc325176118161638dce8bf30b2418b837481fb03f44e282c10f0a205c3df84930c0a19721a0c66913d10656099834081f70ae48524087810e03ec0ca4473907617e4435888110e60ae423980cf1b824292539c0d1019a2122538cc4f1a6e0e6468f4a6f826606bc65a4a6d90ca21ac0f3887894d7089c5b180db1922339c0a78cbe94d319440fb80e093d3138c4f44a619b9e197252fc02f1fc5297617a8a598c62032c5c642078cae081c1594a579bf644a2520c5df040e178a51dc42115a6111251cc5970be6177a0e5c0ff039528de76a8239084e3ce251ac5fb0d2a16ea519d1991b0d28c61bc8c5f18e630d463582330b2240e48a44a2f8cb212da22ac45513c906062408180945b0dc470746b195d217ec3584a2b8206126a358d0111f2d1a7e89086b108ea1a7a514ce7d1e95289e32c8657075928961b886a91c1d288e2f78622802f10543598ef3224213fc2ab83fb14fe005c1d841478d52051a510c0d104f1287e26f8b6a943b03fc1ae8d6e838f0a6414e81c7028206824dcc6b31371286e82780e8942f13241fd8b2c8d3b10041f982270d3a170250ac22b0ff1284e1f983f90911284615d8b988d5f1a54350871c8d3b1a74357871c941f346473b47938c860a0a393c0b1098211a4774878d0f261c9c38c8d9b1d09282e20e83bd1f111fd60fb85cf0fb91dd613180f7058e19340f98771103e401238ac1011c4111b66ec87c50fea11b21a0c3411bfa065c38a877493e30d3c0d248358f6a3584370460393e2204c32e86030c0a20d435d49f19bf2092c35d86090929183619c8fc68a4318cc33285210c19022e210808b1f2643224e8c05307a601ea3d0c21313f51cde11f89d12035023601f842100520efc04644d388be134a16fc66905bd19ae16781fd0435158604c8dca8a971ebc28291c0891b102c2fe854113e2170222ac403091a3c9202dc05b0ac20ec221fc3b9083e17b401783790466361c2c8873722ea39543a886f10e9e152c29c87910f621fec1c5843f0bae115426b866b0f4127ee2f5907a93ef10348dc49f58bde012204bc0971afd27ce2c68e6893e31a743134111819604446e6900493db138c3b3c30101a21d9a4f4c2c713c318ac84b49c5858226d60d68fcc936706dc7e349a9858206ec7e28a46934f114c067847085170a2c14787b9837a0da237bc2b50c7a42ec17d87b90dee09e2460c6030c1211ba41cc349051a427c3e188388f6f050404c819e88e703d40d98472862b0c547b547678c6a09e43b386f70f6e20b423787f58c121a3a3ebc00f02891e9e1dd90468847164421187a88c4b188c5d2461b89521b922e9c40b166110ae21591908b3f14b48e4442b8fea287218dcd870de21c3461740338c0200ca137c239084e41f2019cba500660a8c14b89a7043500d60248f30806700cc4d380348093107c2c387ed0f4e174c3fb87611aee08e44188d9304ba422419e8ff1009219ac82a4259883e161c2e98d77047220c46c9825d2112198c19e80518092415201ac5f7006600d40288213159e2a5c12c83b706361fb4137431b9ef2188a137c623231e3cc42968d691559096654b86231d66434a028ca41006700d40198213156d00ce0198aed0bf6167a019c5e700662e7c2fd80511be62dca028c385063500ce15182a10bee02141268bad047200d401980c30bce185c312826909aa01447758b73091e11a45218a810b66079c5424051968a161c7518b731d6e2e1c61790e90e0e14b479d4033806a17dc12c8bad1616084c55b8033173e0144576826f16e63bac1ee8eb7168a2bb45c38d690a5a10aa028c051229509be13785370bf62d12137cb0b0bee2eb42fd842706f209ac5a285871afe1fb438984bb09823c8c594425984de2c5204bc7ed1b3a361a01ac5f70bce188430b8269174a002c31181a90b42025c01a82ed02f205cc35a89c504b2278434486d10db6071458882751446286c3eb89fa84b327144f48a30806b002c01a81770466)) (q (ReplayFast.packedGroup 6 0x126a4ecc101128a0d441b88b57109e27644674b5782021b444a183f901f60fcc228835116ad093608086d112860fe407d83f308a20d441c1837f049a25046b388e7096e2d5e35c82511161286e6b08910849b040407d86d107f20fcc2288351049a1ae425b49d985da007c0098019003a17e418e88fd14b2184a35cc40107e601d40ec8e5b015a292411385c0849b152408086d10b01040607d81011162251c4a48663049a25044a286dd058a176432f88e71d2e204a126c9471292198c49e801f0026006400e89450c56196c40988151bf21f147d189c311ce22448a281cf049a0dd4176829513de244418686128203251c4a4820d0202250c78389450c5639d43318fa313861ae447388910b8e0d62080c0fb0bce1b7207dd09716ae251407d894902ae0b0416382bb124a213c47e86d9095601544a38939020203fc49d88391121055e4a289431292007c0098019003a276449281df0db20b3c4a3862b0cc6197440988150ee637e43e28e1311ce0d341ba82ed0d1e233c2fc830b063a24447c686130686055c6fe49d9928a250c4a4835f0dbe197c4098df904a6239c4678ef1038f0a5448840fb96ae251400f80130032007436586d3128e249431582c10cba204c40a881f0ee61d8c3c48a1b13b20a7414c82cb05a623f442782fd01f62a5406588910c26071c0d08911026219a419b8dfc9437007c0098019003a075c0e8861311220bfc4da49d996ae276403a909712861b4c492821b03fa286a4ecd09716ae1b4c49286cb109e276449c909b128a1b2c4a3862b0da62494160865d103e1e2440a87c510261dcc2828383070219146d989110cd20bcc85f83371bfa1a3454a87310b423a147c649d9909e24944a3894508c642c440a87631fa223f44ec909b92860e0c1bf85791ace286e12988e693b3004c00e8647211e3db450d89d896af251484b89431162426c49286d90da6251c4a4862b16ae198c40988151bf21f1470988e70a360d344a3909721421a342d08a490b0209142ad8248a143251c0ef909708020fcc00f8013003200741768aad173601ec16480ad11fa292418085c10102184a84dc8b1212e09544a15097928a1b6c36a86cf124a251c4a49003858218ac80145b38b663a1284ad08312a5424e43f82fb121142465f383b917d1420e4a2838712ed41f614f90a0a0f709a432186269ae325ec6b88918a0e3190c6ea86e2a0af0bbc19d50558c461aba491c33d066e248a827c8dd11a2221c469904d8582379a2d8c38306fa16c42a344f781ca13da740c013003a3a026edc37d00260e0400e8ddb091d2e6615d80c3173140fe14f82ab06e940f606f90398c8213da818c6411ba913de1be838109ee123a754cea910ed40ae48481e712ed172e81585cb131140ae2e685cf12f906761a780ff0339405e1508374a00f138c28650038cba204c6fc90fa9ff313643b74ff38ed222027f8c40107e63db42dd4fed8b461da417c89189e7310041f9837d070216842dd85411e721a427f5c5a11bd93f9e3cc90468bb7176c4614b599aa62d627f0c97912060bf44964769803e004c00c801d0ed2168c43e4e8587060df47424fdd88020e0c738864713793f663608de29faf0e0c1c0826923b53f166b08d529f77233417e88c89aa73de46a94fb98caa1b7a7d9c43d0be1369e1c1837f1b4d07161ff801d029607140a44faf858e197215fc2c7057e24ca7d3c6370c5624227d1c5cf1fbd3e7e0fe90ec9f2f262c87e89789f2b0e041bf8a2a9ce3237c73888da9f230e0c1be86290c6618ac2a38976818304bc0c280ff01813e364a2891111fa0bdc50849f181fe27c22e5c5cb13053e2e3158f81a166198c1a4909a9efb16842a34f7985fa0bcc47c4f6b9422241a51ac2f31235176e45582fd115d0d6e1ad85da93830d444e04a21805240fa50ec59b14690d161698a1c810f0d1404347b78c7a28820e1c1c30f6d37ae15c8dea8def034437b442386f6108a214c2c721510f2e21483ca85bf0be416f4f55806e44c202dc42f00b50f961f28f54966f10dc59b4f0b8e8a3c2a1fac3f52245036601680d88ddf05743774f5f86f64592766ca4d114d252e766894a9d670df4009837f1a26479c6ba44f386fa0e0407284f31d653d2e00e83ff029225ac483891d10fa254463c889c9e77219c17c88ca9e73135424749c188020ffc155834b13813cd64aa838712f1255e4a4897b070e255a793c8d7070e2342477c8ef070e23a2792c899070e224a783c9410ada22c20e6c35d039a421277eceb7093a2424255896110ba06dc07b8a7e9db30dfc64b801323ce329c5b1839918453b361c389669d8b25d41c389509d6f0df41c08eb38c92123a754c90101a2252a539ca7311fe032c4284e5d92a203444834a6f803a05341ff8149124225bc53788a0997739742474c2d86fa029c05580a1185a34cc0ab8cc2985b0df41bf8c2d1a420e646284c2d86fa0dfc0ab8cbb185a2f7465e8eb310153a9e44580d111253a8e44e813312393a661d0897c9d0b191c2a34e21913a216c4c28951120e03d437a4c7386fa33947108c729d0735845cf4e7d88020fe41a691a89ce3168c46b4e2b87e6004c7154e5d8026007407384ab01dd39561be837f14d6036c6288d21073234ca726c40107fe0e04155835106961a046f14e2b83aa020a2ecc38306fe17646b24e21a396) (ReplayFast.packedGroup 6 0x19240728db30c4e3adc33084d50b9a0b044f045cd81ca3adc26a896d123e25dc19b86330d1e20b43c482bf201a217215fc2bf0f71038e06e85b30ba21b241ff83f309fe17344b6887f049a247c84189770376138c19b89530c6642fc071882d10ba1e2415f83688b9b174436480dd0b660b04315865d103e1e242e68a75006619541c183811b66189c33087808b9b0b041ff83f309fe03ec0718137136a173209bc873070e21e206ec5b301f6174436485e70caa0ffc1f9838100320fe42b28fd70cc219ec06e84ff026e0b0431587810e2a1e1c32f88150f8a35cc34784e310e6038e0718eb68f0f18ac160866112d2245c43b8959066e0e8432e8fc710261dcc6ff8eb28f031e0448b885510ee0cdc4d947818c560b0432f88150f8a1a3c271886d10760cdc0de8fc6826f1984296837712da21fc48f81bb09c60cdc41a885d057e0da43c087830f0e1dcc3e287db1bfa1a44287813708723d7241ac97f070200641fc837f0e2a25841d08d4481bb174432a8fd70d8219ec33086470b6620d445080dd1e520c8c46e48a1923e0cdc4b6838106fe217415f81bd06d21e0c3e28d7312a6039484784b7117e126c1278f4d11e920d632a8fd70cc2191c1c1837d058218ac32e88150f8a3df434645b38ba21b244c5896f0582197c40a881f0ec61e2445085b3106a248419b83690376220404088de906b0b04364865507060e0433d8db31fae18a4322890b12aa28443db8deb0186220442f81d31d3a230c12788df134a23da2d9c6c905da16cc4908357106916ce1778cb70b66242a450c0fb00661b244c5896f0582197c40f878910261dcc32a838307020dfc4bc838712aa26a448586491b66189c49086610d86228417682f12172220407289d985060a7457b48a1866e37f41b48131035206d40de88a1210a217a4d4c2c10d92237c4d48a1103ce030c46189d906d20ce419b88f7134a24824ecc1a9037a3a7442f49a984c61f84160801907f20bb41b382fb05de2204490867b134a0b9c47b88a1013a093c461856d130207dc53487dd10be08e40e98c408ba300cc07d85d1126a40c427b8cbe8ba324ac07d89330d0618ac4f4892d0b8a204c40a87c50ba2243c4d48a1b13b223322e8c7e1125a0e1c493862b0bce0e0c1bb83810cf636cc1ab864911f623344d288e5148e079c29b88af04be1a34348856d0eb619944978ff903ee17443ee49e9925618ac341865507060e0432d88150f8a27a433d8db31fae191447d8927057627b46ef4a4785da0b924f4c9350c56243c4f48a1b0b6632da50dc6691ae642fc49384d509c63adc072886e93d3243c33488fb1aa63fac47d890f07060df450f8ebf124d27660408b24935323ec4878d530cd214dc6f649a58cf635841a98561160522c604088dc901b004c00c85fb0c0215cc52480ad034a03fc03d461387020dfc82045cd934a3c9227bc63f1ba9093632a8383070219ec6d98fd70c924252080c3bf0776180467740fb81f6040412681c7124a24f44a282c10d92251c2e6880d0cbe207c3c488b109ee22447e682ed05fa42e447e44f781f624f40808925049a071c4a286c9128e173440682c10cbe22c440e87db003e004c00c801d09ee401c30944f781fe072406f84f69163007c0098019003a06a40dd81b50c26224406f80ff09ef410c458824f09ed20364a28947124a0b0449e893909be291c40e87db101a06d444889a59f2a12c2406c50d1279173625c89250d92251c1c183810b9a0bf417988fd122219246d945cd927a251449286c9128e213c0de8fc90c1a224427bc56111cd071e0198925127a252419e89450dc20b0427b81c7109e06f44d241c7927a25241c1801f00260e0400c801d038e24e481e84a10c2624ec0dd80fd0676224471981c91699071e160833d003e004c00c801d148e26a4409881f0c2637e43c48fcf036a22444f481c689ef2514160803307020dfc27b85cd1272291c409824b13b2384447e82ef122227a4448880d051a24ea4ecc2ed07fe0fcc00f80130032007430984fb05f60bc447e88cf1222190c2da8a888b9b0bb400f80130032007481e90b90c260bec47e44f78706007c00983810032007425c8641145e189c33a891105de0bc447e84f70c25093608080fb0dc6093408080fb0dc909361268101124a03ec8c9838307023754719864311fa415c50d424d820224944a1838306fa0dfc30b825311ce233c6b3807f0af1040608086cd02021b5c080801f0026006400e89451d2e09341348297054223f455683750576213c0d481cf03aa224430980f50221093608089491286251420083f9049a239c2f185cd04a222c44678da70f7e250447e81f7200a204c3f08df90a9e181c0f2424d8202250c74b834d13b20b3c1264e9787e6004c190831f010527664a1834d020203ec1fc83f308a20e0c0098381003246943578e3314922af4126807b06e602b21a6c38306fe171c2e48d65128109361a68945157a0dd442781cf058e197c44888131bf24172080c24d020203ec368865507060e041bf89d911ce359c74b86c1101a126c15286270c8a15e274bc1010da22764473837f0706359c1a882471c2707f42c049d9849a251c08089450c560d444ec8aad109e3ebc40987731c262d5c1ba4e1387fe007c0098019003a073c0ea88910c26051416f8d6d12212d5e1c0837f053a))) (q (q (ReplayFast.packedGroup 6 0x31406e896d0576401440a876311aa053c180808110ed053e31b827104f2020406180e51d5103760628637010e1b94138814f130a0aec32f88150ec61f1406e82ed04f2030c145831d10fa039472e428b88020fcc1c18013137a19140418951061a287c48e40dd810e053c4c280c50576197c40e8db50dca037407d83bf010e0d44556885b022a22740e7837516ae12da0a7c08707f20fcc22880c501f610f4145814f1a2e0bdc70a414f887a1b941ff83f3003a0dfc1b888dd063a0c2c27f814910fe138c69e8cf919920eec0dc814f181221740928c9c851703ec21e80870dca0fcc00980dd05160a4e185830d01050a2e0628637010e03ec80288150ec60aec21e80dd05da09e406187c50dca0a2c18e80e50526244c43984e316d50a4e15d87b7143e21b2145c401070626f432288d1143e232a099c0c304e2039453988731bd620ea072c3ff0671037604386e506a20fe41f98451018a345c18082f71d062ab406e808110d903761c183811b66191425c40c5810e03ec06e80e506a21b4c06289071f4e2404484843d0cb6205440e87c50fb604cc4648aad10920a2c126c4e30372143a099c8c9063a0c2c43588f909c626c2062c3f301ca004c06282c91ed9039604386550266039414988fa81cb04cc072890902660934072c08701c90a4e1bf8fd70d823db414d82cb08f5093606e813311923f146b088f90cd23cdc1374133810e0374372813311f6021c4848fa70582197440a87c51bb20bb41c18381049a0a4c33488f91b66191447f82e70d221394435831111910b9e47f866911f2182434288c908de0c44061886b14e60afe0ed8e9c85270bb41c1837d04de168446485470c8a23fc7ea828b810221aa126c90704aa22aa099c2ed010e195407d8fd70cc219ec36186c1049a07e41918e850b421604736813311ca09bc47a4133851624cc498890f125e21bc315833f0d1a308441581330fca223c6db8f9512510a2e1378253130909be31582c11bba1972126c6551fae1b041c1837f1ace369c126893111e6093c45e424d8caa3f5c3608da706fe0e0c6b3824d11ca0954454424d8caa3f5c3608da704a6094445740dd810e19541c1837f130e242c7eb80dd126a1b0c360826f1ace0932137c9870b0239b4126c25311ed03960728f6d059616020fcc647033310041c189bc81cb19547eb86c107060dfc2b1829b1ed9037632382c901ba0bb46d840dd810e261c07d83f300260fe4369896f08a210f468b80c5862e0c6404140878da21b3c2e885b3018a0bf417980871212093448f408781f616cc2e880c505fa0bcc17f80dd06ce0d8417686c90bce03947bc88c90f0219ec6b682e7134a204c098888b11c61f84399824f010e176c2b6890503ee06643ee85731fc10666137819881cb0e041bf828b03f2192407290b913b10a2e32a837d01c63f5a0fcc62b01f6252c2e684df1345037632a8383070221ac436867b1b663f5c3248136818b16cc2e886c90bce03747d380c503f20b04145887712020a4c76482bf13220ffc3b187c504f21a3429b80c312ce0ce632289cc857f0b0433489170cba284440f815d11aa1e241b489a5067223b2149c2c1200a1d9c40a87c510590a2e2e880fb0b66037406281f905820ffc1f986c909fe3e9c2f3837706fe197c4098815103a1f843e287db051621ac0dd84e31f8e1834287868f051e238c1dc84390c0e19943338e230aa23a446a4428b81f617442d980dd018a07e4160865f103e1e2440a876307fe0fcc36484ff1f4e09e4061828b09c6137c43989cd0c8a21e4536853710ce37b4334886d134a21a419c860d057e06a474e883a8517197c40a87c51f4e1b2401985e70caa0e0c1bb838106fe1a3c34886610cca199c31387871c7e118c4f687ed0c961c4c2b2843910f618041cf8d3c83f33e9c2f3896d10fe24240dd84e3056a07e44da8369113e0ce42b088f483f30ad43c287830eca1f143db882c818b22c42d980dd1f4e1744160865d074a00cc32a838306fa0e04062864501c6189a062c8150f8a17441d284630b6603747d380fb106620d406289030a6e1a3433488f9119219ec18889a505ce238c3dc888a818b136440a87c50ec60b0413c802f018a3a543ca91430d1a19a448c88a111ad031640a8763058209e401787c510261f84364837703ce14dc34686090cca19a40fc88a1115a15b448d828b07420e7c1d189150f52128437980c510950a2e40f87891026092c3f0905b05260a2c24a884b094224520fcc5310a6e00bc2f3840107e60dfc2e18ecd0ada23644ac905b0a9a07e4300826f1492317a4acc37707420e7c1d188d307de1bac25080c510892286188833a906b020446a48338f8a3e9c2f3882d8d1e1a4433287868f7306d430647879eb2367c71f43a58b6603747d380fb0d920e0c1c085cd070e0e94325894b21062a2c6d984df0cbe20cc38a43a58ba203741d2882b102e1e0480288b08f0342b448443a58ba216cc06e85cd0aca3e9c2b983a5120222ac26f824f217e232447189a511f10e962f382b5074a25b445f84df049e2dac46e88f5134a247a1d2c3770cbe2844409846901921f8434786910c0e19943338e3f0fda020446c88a703ea2cd438983a50aa1173604088d081c717ec6ba40dd8b6603ec01985d101ba038c2e680811e4d1c5648983871231173632a83830702) (ReplayFast.packedGroup 6 0x7744a6862f1cea021c07d8957159e3cd20eec5c7018a021c4ab909501f60e1c0ee8f350cc6171440987e11bf21aec7ef828f11d21f742ec894e83bb03ec062808712ae42540ee86d7197d077631685c702670b0419e86be818b021c4ab909501f610041fc80c5026632fc160833d022a171c2f181dd070e43f44098df90d7619b438a8ef111a1077619e894d0412204c6fc8d711de2235a099c0c5010e1b641fc8401022a178c74b8abd097104562c18da70af103162bc909501f63cd4315808712ae198c76286dd0dbe160c1678da70b8e39f45cd82ed018a25342d1868d1056209440b8df921fa0a247e940c59e6a18ac3318209102620546fc87c51fa61a3455f83491ce204dc5b38f24810f04cc062811501f6021c762838306fe15e46b386d3197e094c4774141886e02b2099c115010e04cc1f983f908a2077437283510d7212e208ac0c50802021c1f981330b76195407d838307020fe41bf814108a21b9415a83511492077416786b90af2279c6b38da70b8e1b0431386290c92093414884b700ba040c08a896d12d62404476889710aa193432d82630576204c40d80e1100a17c41dc823518bd04561d189851212227c42e8fb30572045439188028747196c40d881d100a36d47d9885b113a0da61638114867325dc42b896711320b1c0d98a60849b19540a08133010e0ad41c1838103ba03142bc8da70d82189c31486e506a20fe41f984510d7203ec73883390a6e25d44bb885712ce3ebc21e881d0fb60934040887886730314099853712f1077606280870b05050604380c507060dfc0a082a70d8a0772148c29107760ee46064291980a0efc6a04141810e0314099833908020fcc2dd865502820a7400980190a3612ac28e8a491c0202b20a0c6d3010e0314099833908020fcc2dd86550706004c1c0801906fe050428d85130956127428e8a49015a017403d839f07460da42bc82171ace158c36086270c92121c14889331dfa21fa148c29110de21f41298868852318cc32d88150f8a1d8c14888fb109a0aec1808e2685230bfc4cf8691052206dc0ae8a1110910a463068291108d0e8e4c589351102258c42f85c5058203dc0db8dce86d31da42d1898512620da442d439f92f224b44bb885710f20da616082ff036e0a420a0c4ab09e6075c3698087018a04cc19c840107e616ec00c801d0a361274524808113ce04140cf910102820cec6a98b9f12150ce620083f30b7609a430b851b03b62d140408e7083b70df41c08513197504ce3658133018a021c32a80fb07e60e0c1c083f908a2076c15a90311c663b144a5843d1a2e0bbc6b08714856b0fe404383f308a2031407d837d07020dfc152858309360ad400589b723d50ad607d837f170e0eec55b8075096d076e09986550cde09c4062808707060dfc48382530af2359c47141338caa19bc13881db02661b3447d427187060e0483d41db8d9a24ca099c0c501f604cc81886cd197d04ce07d8087018a0e0c1bf82a30d961b34802892b126224b440d843d100a15e42b185c70a6e17c2062c087018a076c09986cd126104ce06284f704d6021c0ed891d0caa19bc7eb89070c7e0fcc1fc82ef04e204cc365845084e30e0c1be8f7d0c45076e04380c509ee19543378fd70c7e0fcc1c1837d07f2076c3658451144609c403f88c884e303ec1bf8b8707762adc13582710266422c17682ef14ee232a138cb0b04ea04ce31f838306fa04ca0edc27101f6021c0ed80c509ee09ac32a866f1fae18fc1f983f911f6243c31882bb200a1b2c40a881d08a224ac3b187db087a0ad45858339124e11a4284433986fa0e0424790390d5621bc17ac2f51a2d0ad631f838306fa030c13c85470b6e31d2138c6cd0189076e062808701f613dc135891f0caa19bc7eb8909130a18fc1f9838306fa0fe436586cd08a225b4499843d05de04ce68b80dd8d52151a062c3830702031413880dd0da604cc0ed82b512a619146d982e786560afe040832c856b076c09982ed018a03741be838114220ad406189550c8a144c24742b5810e031406e86d302660bb40ed82b507060df48028a11102a030c3e282e7057e151c129864512a10afe802881f0f1220543e28a1101860e0c1be837f05ce151c32288e91ace16040fe82bf10a22a544498311813237a2173c383070216842a08f3904de36cc3348912856b0e0c1be8935124e19148028a11102a030c3e28f390a8d076e09982ed010e031406e86d30c7a076c15a8933200a284440a846901a21f1485f886f121e0c4446642b5810e031406e86d30266076c31e82ed056a0b9c4c29005102a1d8c3e282790f6e11a443e90bf123a0c4446d42e7810e031406e86d30266076c1298255051623d445f81fd061a2174173876b1fa10c3603a907685cf118c176885d152a227c7ca84b4851718f41769005142220540618469019e03443e290bf05160afc422883b0622212a145c8a710ca0c4445641db85da261c4c589351422030c067885f03b6095474e88c28267031406e86d3026624d419d82ef1ac22482099c6d304e23f1419d40dd818a021c07d83ff07e60df41fc801d08a21b9406e8987131625bc21e86310576401440a876305160bb41b882790186237c18e830b110213fc099814914de29ac0ce428b86a2345c7418271002600745568081029f039c07284b881bb)) (q (ReplayFast.packedGroup 6 0xc740ce88ff121623e4435820909ca11820cec31d0026007407783ff07e61404185814905da0df450890050576204c40a87730ec61f141b487b714e629ac4898955033a0b7c753436990da21cc4408469217d081e043810f0dbe0dbc1b582070b010a4646888dd1192219c0688a10840f0e041f98d9708020e0c1fc837f040e0ab42b185e3048a12245244207840e093645388db04a2231a099c51b1ecd043e024810187060df431f80dc818b0e0c1c082a5056238ca024c0490c020fe402483f31ded0126062808701f60fcc1c1837d00260e0400e837f02021a0c320810f0266093437185e7006617ec2fb8291149204dc5c48e330c4e1a5c247812102e6039c04187bf0afe15241b4858d0b4e01241df8c59146e350a024cab11802301c0248bc086d329241bf829107760ee45e1830305eb012c75a424d821e0314080864108020fcc1be80130702007427884ab091e147436a85790cae02b452485bf0d5e089c04082971e0904ce08086d9020204cc0ec82d10dae045473e8e9706e904ce5178101010e10041fc86d70b0604542f182f50d5e0e1a087c101021e195c2bc86d5073d043e1b4805d049a03140808641010e0e0c1be80130702006400e86270cc219d41d281331c661a5c24780c3024604947828db1010210e449188dd0b8a204c40e8df91b6a1af44b8810f10c110e6499890f11f631d45084133818a0404320838307020da4313837d02661a5c24743a582021b5400c8101018a13c41be86410702123c6d78217024612ac1c183690c4e198412680870802004c1fc801d022a171c2f186af1c6602947828081048a0cd41d1c8dd0b8a204c6fc86bb11c10da612680c50202190420083f306fa004c1c0801d04d200cc2c1807505ea13c424780e70a6e2d1404085be85eb0a941c0837f15ed093606281010c820e0c1be838106d240e4247887909e21aac34b824d073e193c138826b0066240c48c897514460bd21cfc6571ea628ba126c101018a0df4320838106d2123c2788967010e25dc34b84d5207221e407d838306fe093449686e3058206ec019865f0c4e207455a850a849b021c062810106fa19041c08369091e1a9c20083f90dae09321c3ca491bc10da6043810108020fcc00983f9003a0da436b8583022a0b3c2f18e7d1d2e0dd455e81d501ce1efc041436981f60da40618087018a04044bb897b125a0cf4160865f103a36d41c38857073e1b5424e811512b6171c07b86030776044a1cfc92d06fe259c371810f0bf617dc1df83bb00be29241488d4313f631621c3c4ab024204dc37143698186021c062810112ee0174099892d05820d3c36a89670cbe20746da810f024a215a087c1bd021d0d3e4bb892d058201742c186e300ea215c24e865f12b6079e40e80f71b6a044a099c01902460404009801d0dae160c08a80751cfa428c74b80e7020707541ba41018202021c1c1837f02661b7437085fb0bee29241448137020601d42bf89f10ac60ab402a8295069e079c4bb897911723e2c44c434f92162424455888b1f223e020f3c63b03ce230c45f88851cea270a14ac97b121a079c4624103810e040409986e10dba0a2414a808702661b84080828902060dac19d428986e20cea081c08702661b8436e85f70bf629247cf82cf0ada00cc08080c507fe0fcc009801d026e0dd402e8369010617e407389cd0c1e18a425b8e7b020603cc19c83870512262c42e887f121229fc0dc896c8513196c409881d0fc237e46da8289069d0e1e47a884711c62964434436980ba1b742b6803306fa0e040c1808102fa123c3078629096e39ec08180f30672237432d8813103a1f846fc8db5069e0a2447b89c311110d3e4b8886106d2228a144c7f51302270c44d4133810e10041f983f902661b6c2dd824d8b0604545248de10bc504ce07d8087018a1b7c2fd83870dbe179c231858d0f0d040604380c501f604cc080824d0dbe0a242fd813700ba0d3c29b83879aaa0dfc1dc8d4a869f3f84279839e856b35641dc8d4e852b004c00c807b026d0a2608084ab01890936080813305da031420083f30db616ec255801300322924056807b059e0dd473e8114820304cc1768087018a004c1c0801906fe1b743708033026e0404126825385a22ab406f834b1382071423f81848203021c09986dd0dc204dc176810104a62ab41a58f3b0bf608a2129c6e100260e0400c837f049b01ec167837505522bda09bc0ad0bf62d8a080c0870dba1b8409982ed01f6004c00c837f131625e44c7896f110218b432d88131bf20a54490834b1cb60dd442f82cf037201ec08090908267021c28e86dd0dc20dfc1c0851d03b212dc24d82ad014e0dcc1c1837f0bee158c10d857e818b031428e8612818b03ec0438957018a093479a90950026006409986010bf629240569003197e1b6c4a585c5102620546fc87c513863c941a7813705da396c6e98374826f0e1c4f788d1010204da099d09501f6093479a862b018a25340998437089e252c26f865b22722072099c0c50bf6021c126909501f63cd431580c512ae04cc32d8a49102637e412986630ada25cc7d1824911dd094e043824d212a03ec79a862b0cb6204c6fc89570cc603142bf85d91d0e23ba126c0c50daa184a0eec659096104ce126909501f607744a6862f0b8e031404389570dae04cc65f424da12a) (ReplayFast.packedGroup 6 0x3761c1837f0ac601241be807905f618fc06e80490c7e1c740ed82ab0cb201e413586d9052216dc53b8a4905720e1c17ec27906750a4615e829085f71b542bd426b840609ac1c1838105d60ba41558e3284070ffc00e814904060c4c78842b983a21a8c460871c84070fcc0098082830b12bc07641338572004c0c286550cde09c4024820300f204cc1f98a49067602b468c808302ca38ac18a82bd98ea232a15cc049040601e40c2813307e6004c52480ad02ee020a101c1850caa19bc13881331d9a06661c1837d230506163648081030a1b3436581330caa19bc13880490332190435183e104063d9a13cc26110d60bc447c426185f60bbc436424ba12624ca101c013003a03bc1ff81c3094e07240a28d6d0406092c484896112da24cc37b887e84970824409881f04961e24130827910d623ec44582f1138909e61ff801d028a415c447892b18f221ba130c88d051a2452101c8ff1226415c49341c387020dfc2598a2b03c1066636686cb026619bc02483ff07e60e0c1c0801d1b66375435a8149054a0a8427d84ad14920f847b381a703c1061636681330caa19bc138804907060e0471986a514920a8c150829707060df41f08547043609140a78a230622080c4544135950a24c2099c655009204cc03c83a48267012409983e1009212b42d090310c461954337827107060e043208db3156e06141098ecd115a22ac42088bf01020ae452e8a6c826704cc024837f00ee129c2d086550cde09c41db8383030a3b342da857b1ace1abc3118ecd005e0ddc1bf826b04c22a4c5c38ab7008a2c6410986fd115a22ac45a88b3117e22a404086e90576114c116833f14da032409a86ec830b168427b85b70c4613d455b41338b421954337827100260074076813309ee16dc3118b0b11a223240678844826719542d090550265053e6e689748267195433782711d9a007400980ed010229b45398b0b0d5d03ee1f08048810f45fc89d407f930e24d412a88c2809301fc02480870c7e16c2071ccb31a2d021e1f983f9091201fc2fd8086814b05b48f34087810e0124099814f01f60fcc009801914923d9c03d8185014a0d2c1498aac814b03ec009801900f6021c37084ab0332020405289351266249c47d81c310dd029607d832b057a02944848953131629e443f40a581f60cac15e80870092053c32f88150f8a0294486890b11fe21ac33182ff1fa9029615e865f102a1d8c07d80a512aa220417d87b6814b18c415e865f102a1d8c03f804907fe0df400e82fd04f2038c052814506a60b7c12780d110d10cae45f88c3115622cc43281c39b4629e20ccc0fb0026006403d80870dc2129425583f30106233472281c3209d061604380490266053c7b380fb0026006403d812d1b5e292403f83ff07e60e0c1be81990452020c2a385f70c8a09247908185038a39120a7c013003a147437081d903aa053a0ccc1330092021c1958e3901020664196432b949204cc07d807f006601241c1837d003e0064198832b0aca17dc2a38e6f0492075436d836b0c8a082c7958f668267012474285fb00fd03ee03f85730091029603f804907fe00744068f3f033d01fe043840107e6004c00c80a500fe03ec2c083890dbe1b742e081df021e01ec099446191c2237c469888710722342227c25511990e7e432886f04aa21f21c4c0fb0b02469403f80a5010e10041ff83f307060df41fc801d06fe40642d0828b0d5e09ac15186230ac6178c12280990296122468b8b2905b2232a145c2ab05421aba07dc28b043201d40528049010e0e041bf80fb07120e7c32282a9230d03ee0528049051608647b6807507060df431f85470d4e03ec36c8a2f09720e4480b86ae872307546ed40fb80920e0c1be863f0a8e1a9c34183f307f21224052828b04323db403a80870a5a03ec1bf86e30a0a10e43578659096a118c0ed839117420ee45c74391829a13bc3e68791072110e62d0862485170124052808701f60e0c1be837f1a320e7c31f85470d4e0a2c371851b17120e9635782970546086a145cbb11a32283c55681d505150e7e36f86dd059e2e6a1c4c6df0dba2e6c103c2a1138101fe024838306fa081c31f807e870f24cc4938929111e368c6f3431184a2095447242df9166249c12788e8856b1474056428b9bb63b2a103c0a50092021c36f86dd03be081c73b82a11c9a08a2103c0a5010e1b7c36e819d03be40fc024840107f20dfc23d85e31cfa2e6c14b8081040e10041ff838105c61a046f18228840f0ffc00e83110289067614d82a71735043e200838307f20dfc55e8e5b0bc62cca052c049010e03ec08786df0dba081c052831d03be0dac2fc81990a82076c0ce4199863a0e0c1be83870a8d029610686df0dba0bb4296840107e60fe42e081990c52191c32285690bbe2374052828b12a2261c4c4890711e628442e5834720150a2e46c840107f2177c1f985c1051625544c783890b92450415a428b91a20a2c46440a59f3e029433542b587e60fe41bf84890569081e043810f0dba1b7c0248401070646941038617137a09a40ef831d073e067616f819d0c5618bc4aa439f8c2e09a40ed4207810e043c36f836b0dba077c024840107fe0e0c1c08207063a17e418586810c4e0e1e3148645033a0b7e009801d01de0ffc1f98501131621fc484895301a2139476c419d8616))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37446f4111858e06e40884135826612a40244133826a1b4c09a80dd04d604dc0ef813312aa254c439862b0cb620543e289b112260c246b04133826a067406e83ff07e613e41238351026609ac09b81df04d20a0c1c1838108d60aac440887f10fa082440a827f0f8a21e43238db31b920bb41b442ab819a217442d820910be20543e28383070218d413f88571362191c6d9884a850701241db865501ba10041f9838107f20dfc64b848907c232745e9883f1f8240cc15541df84d604d41a8824701ba067414182ed03be0dd414e82ae85270a4c43942af87020dfc77a41df85da0d4409983ff07e613e432a840107020fe400e81a9039e38840a28d6d03be0a4c5888489193a17bc2f682ab994e32a47ec85ba852729cc41d80cf10d50a0e135813506a2091c09980dd07fe0fcc27c835f05060dc46448a7308e63aa2141c26b0092004c0ed91e7067509ae06e819d07e60124200819183aa02041414133802600740998190848f03740ce8049026a0d4420083f303b22ab4123826b050717040ed426b802600742fc831d01dd091e0248077026a0d4455682d103b2067432a83f3070204bc0ed82a5044e365a103c85b0b46215a0efc95510e60be448941db87e60fe424489ea833b1b4409a4137826e255444084e112dd04de7648dd110e504d609a80490896077c09b89ea8323004c00e80ed0322392a09bc04907c2007409a80dd0092112c257801308020fcc36d85c103be16ec2a082070bf203b41fc85670bbe15d4282837f0a26128c0408227033a091c0ed8a73026e32745e98c97107e47020edc87f10ca20ec441886b10d221d41a38774826f007400980ed14e632040af833a826b012406e81db026a01dc0ec81370db904d60ed83b701ba0ffc1f984f9002600741bf829303520dc40ea8373039e0db4074814514b61e8c09a82830c5218446d582ab04d63b24490898b075e263a135c26b19490aae0ea882e84d73c3c06e86dd0bce09aa09ac38106fe0ffc14981cf01ba0fcc27c81db003a004c0ea80e90966126c07986dd0bf605141b881a9076e0abc539813505560f9c64e42ab83aa0ffc00e81cf028a004c074837105560cea157c87f107621cc37a886a855729cc0ac8c7a852703740ed86dd07c204da145c29d1cbd09861f980130525076e06e844d0db90646009801d1c6d04ce0ea80e881bb03741ef804881f724bc178891a81bb037409981db0dc6064402485770ae203ec19483271d9903ee02485710aee06441c0837f0bf603ec7b3808102e6074c81c8fc309360a743c98ecc83b7064419081d5207e076c14581d70d5d076e0c881d503b50646130819103b50a4643b8855036e24aa130c5fb0322037409986e30d520a2c0eb903f0d5d075e14b837483230e041bf81910cb2075c4ca86ae83af00740248191094e004c24f80e903ae0fcc04180dd02660ffc1308291028a078418f87251d561b5c7a5882f0bde29cc65542919f2a0642135c4430f5a1e3c016900921ea18e4066885d134621520c8c29104d60374099837f0092029c05083b7032207243fe85e70966118c2fb87a31fc600a41574191852209ac1ff81d70092029c05083f30026020c1db8683003a051415585e70ad62a4405080a706fe0abc0c88d5b1a8a31a48ec8a0083230dfc15c8cc71a9631745c88190857300a420e880b1fc61ebc23186ff1f86041c87342af86fe305c601911905ea2f1a155c13307f20dfc02483b70d0610041bb82ab182e30446019119178e446c7d580f118310aae09983f900920edc341840106fe0aac6ad8d4518d217bc07891d91ab90aae02483b706fe0aac6a58c5d17222e542f78191198d0aae06e813307f201241db840100320074371883f03b2292c1b9836d063e40cc7e081051b4236fc5208d5e852309ac05080a700920edc14885a10c462b1c35742918b42188c8668af10d5d09ae05080a700920edc60590cd18c909860538049076e45aa0ebc0a70026028406e801d1dc245cc0eb420386fe2cf20ebc04908c60edc34b86a703ae080c5d4837f07161e443d78ac7011a2bac7e08af4840700a40168a9e83af118c1c1837f0c9e2d14503838b0f222b0c5d28b9302031ebc7e040dd803a075c06e804902020c9432184a9095e004c074828683af0204080c0dd003a040402484af002612a4074864304d20e0c1c08287050a0a7c719410181ba0c9c0eb86d50202076e07d8f66820309a420083f30d5e16fc14f8f6c81bb037404080fb0daa03740eb850506fa01241db8383020214b431f85470d2a10e438e802f06fe0e343c88b97162a2ea2080c40107e616fc7b340dd809212bc36c80dd020219d4254887310d621bc41d863d04c237ac3b18815200a21fa080c049003a004c07384a914e6037410181010d321a5c63b8c9c8203012400e801301ce12a453980dd0cea080c36c81330daa04042f786990d2a1a5c09acc7d06760564653410194e626244838931026a216c4a8863d036e2eaa06ec2030092004c00e826b01ba00cc25780e7095204045398b0b15fa002c51181d11d45040600e801301ce00cc439886b10fa20ec51180cf16150376024840107f21b5406e8ffb0d5e0f8408040dd81ba0abc35780fb020314747b340dd8a3a0e0c1bf85630daa09ac36c804901ba144c25481011ece1abc14f821a820315ec0808a770521) (ReplayFast.packedGroup 6 0x79c5f881030b01080e00f837d06fe47ac5b94103859e0e041bf9075093503de1f983f901961144099801f07fe0e0c1be80130702006403d9001043203dc08185470b42375c10586af1b2e02044e6410382660e041bf811503ce126c009801d054a0aa4062903103b63c1408186e283cf0e041bf81f9132a1c7207bc013003201ec06583f303ce085c10c801f20020174200837d0c2e18a432086450c921b9436e85bb0af20d446b7910301e60ce469b80f71ce20204088843d0b4625ba088c96b130a241c088887c83cf0fcc1fc80cb08a2007c1be8b7303ce080c105c133090e1c74240801907e60e0c1be83810246151c34a8d970dca2704105839106e23fc2105c013003a0dd42fc831d01cd081e20083f90d8215a42ef420386fa0fcc1fc80cb08a2007c5b9813303ce121c38e84810026006403d840107fe0e0c1c0801d040238cc8188675022a178c80081230f9e1b8c5d8814b072231ca100c11503f31b0452d41e787e60fe406584510026006403d8133014e0df400f8b7303b610041c181c30c8a039437289c1059e0dd40f0c31d1379070e1be801f16e6076c20083f30b76070c69641db86fa0e04320848f0d2e1c720e1c01f06fa33946478b7307e60e0c73881bd1a52020489741bd9ce205740408ff28197007c1be851d0a26146c0de8d2b06fa007c67483f308020df41c0848f0c8219142dd801f1a6e10741be8eb7003e032c64885ef1566070a065c37d0702123c320864501ee3adc06541cf810221f2065ce710bde241c4c380cb01021da20dec01f06fa146c695801f06fa0ef40de8bfa83873dac4c241bd803e0df428d851d14a204cc243871d0cc2030c24e83f307060e0400c83f91b5e06f41008da7024615a43fc85c70d8228740e189e7066a39f436f8e33069e08a41d141c3803200741548105013209120dec3bd08020fe40de81c312c2214c163865f102620746fc8db5022603cc07a8895165e19841ac88eb03ca25943618e7a83870ef41d0897f10b20b1c0f3865e8267007c200837d07f20dfc32c865716e23fec06e8b85026628bc28d8b750bda06f674c895e82670df41c0860f0266123c06e837f003e2dc41f983f9095604942288191955e0ef45ba413381ba0df41bf801f16e2195432b86590a2612048c986dd145e40e458386ab03b237045ad815b167103de103885e81bb250c00f840106fa0fe432b86551ff625044a485c91709012600f837d14462dca00fc0490266037400f86e507e6100407b80dd026616ec0c841b9883a47047c183aa833b093c4794195837206f44374133809217ec09981918a3a076a099c0dd003e17dc024844d06fe1e8c09985fb14920edc2f386e10d6e3b740ed83e1032a110c3d887af0ffe1bfc0ce81c3010205dc0c8419d81ba0ffc1f984f906fe041c0e98137033a316c5108bc4833b0674039c02900e5067660a88311825065600f8195033a070a0cac08102ee065468b419d81ba0ffc1f984f903a604dc6a84191832a0cea099c01f01ba012425486e1089a17ec1f081db095a118c2fb83b70bce0ffc1c18381003a04cc0f081870322121c6d9814906fe1e8c1ff80dd07e613fc52f819d1e2635648b18c0e833b29246338e591461064600f80dd009212a437081e106ba0ffc4e686110d8d04ce0b2817702e605e46b68eb702660cea07bc0f70ae2012207bc0f701ba007c30d804881ef037400f8fb907060e0402485750ace1b9436f84af094606443238fd71b6619840ce80f7039e24cc45f82551309073e74285a1009215d400f81cf115e22b4179826e839f18ac74285a10c8e01242578013003a42cc40a87c50d1a0bb4143808101d103de54880dd003e24d44aa885f1186262c4b1898112420b043178faf01ee07d41329028833b03740fc8190832b007c06e8cb71195064606e8049003e1b9436f8567032235841ab867b08020fe436385e1032a074404c81a5055a09120cac0dd003e0654199816d05d506565818352832304cc06e801f05ce0cea09ac7ad0f1e370a099c01f01ba2d6200fc133033a0644024844d095a15dc1db80330bce04d41af80dd07fe0fcc00f8019003a15ac2fd819509fe127c0ed81cf06da0dcc1b881050676091c159820b0456080c73f424783220124099849f0bf6076c1f0844d076e179c1bf8ac717520ae45cb4195832201242fd81d503b5064606e840107e601240c88133026a012425680dd002600740ca864501ca039c7408f6d03bf10041c18317137906561ff813501ba0fcc27f8133009212b424f819d0dba10042dd819503be0dc40ed41df86a20cec0ef887510fe20ec3158faf103a36d41238d6d1e7621b417b886b1d6e17e406181a90851091e1ff801d1ac205220efc33b07fe0e0c1c0801d0602077c0a481451b66073c324890109c621240dc8d0083bf0cec17c8d6d122e138c6ad4195826604d402484ad093e03740ce86dd07fe0074103876903be06a40e78371028a35b412385a312be247444e80f70cd20be40ca42478ed2259c4ba897712323fb41a041df81ba01241f984010b76076a0cec0dd1316012409a813301ba0ffc1f984ad10be0b1c32f81df033a13fa0efc0dd02660124256885f093e258c09a896f103a36d40ef890b211a3adc44080c3037210a20efc0dd009204cc24f8963095a217c07b813512de0444440819d8102)) (q (ReplayFast.packedGroup 6 0x10041f9837d070233942f785ed19d633b435785bb040e378a060c37d19d101fe67191d119c901d606e80d100aa129442e801f06fa004c00c807b117e017c5fd405581ba007c02a86d30d96032c25a8103022e144c28e80d100ea372c06080c501b6020403f82df09ca0e7a06dc40107fe00641fc801d015a020404e8345039a178476e8148818b015406584b507060dfc6b38129061a1602060c10301ba01d402a80cb096a14741c1837f0182359c09490770b01030636983f3002600641fc8e45015a0b4c041809d01fe07340b3812e80eb037402a86d3019612d41c1837f00ea16046b38e45019612d403a90ef024a04b46de837f0706015406584b500ea16046b380dd0da61b2c060808106550306188819d1261015606584b5018201d48d280cb096a030403a80550206045c08740c180aa032c25a8103022e034406081270236031406d801f06fa0dfc0c88b70818b10041fc81151ff6040c08b80dd0a3a10041fc81150bc6090c05640c186fe0df408180d101ba007c02a86d9019612d408b85130a3a0ffc062839b02660a7415480ff0f26055c3da80c082af007c1ff837d003a092c0a28cb110de218c43a904d10e504ce08180dd0a3a045c06584b500aa04bc821829f021f160c06dc6af033103161c183811c66031414f812e80ab032c25a810301ba147436f810f01b602b474e801300320fe400e811b00aa03bc39a817d03962af404e40db86fe040c068810f019612d436f82d1022e0374289851d002600748d2858101b611ec15682a7025e0154077817d1cb5036e00f8dcb06fa0b4420083ff07f200742ad85e31cfa2af45a882b3023609840a580db08c20204431887510e6220c41c8880821f1b7c06584b50206045c009801900ea46942c090ef0a5a043c2ad8e7d0ea9043e00f837d1a72007c36f811f00aa037428e81030a0a0df408782ed1a5617b44c289071312261c3318d0f1bd904a61c1837f1ace384a08bc0d10196007c1be82030252294206ec0cb0c2503460658939128a18bc4a180d101ba040c32d804910261c746fc8661022e375433a8949122207941a188e7069a1aea08bc943003e10041f9837d128e045c2dd893f0b4634da08bc94701a20e0c1be854701a203744a1810300921c7433080cb12722514317865b102a1f141f983810b42365c34584e5010221c2068c9450c52196c40a8dd910361f1c4a1862901ba032c49c801f0026007406880c308e2182c229893b0266251c08b893d094a03b4323893f0b4614ea099c6110026007413880f701dd034608189430c2e03740658939003e0df409986af01a232542f78c8e8267040c40a8dd9128a18a40658939003e0df41c0837f128e04cc6468c8f08e2045c20e8453127a110449d87ab094a126c3cc884f01e60b0c54040d18c2209c40684133819624e40ab82ed0386034647e80d10265070e32390650b05055e00f80cb128e2054314893908da251c065893909ca04ce43880f78102233a065c01f08020fcc1be80cb128603dc31486410c8a19242438947128a16ec49f88fd057619742d1881b102a32543e387c50a7609d4303868c81ef032c4a18103009204cc00f837d00260e0400c80df0e3a03dc26a848f0186070c28284ab128a213c16381c502ae01ec6958bfb083a11042c087ab0a923f9a0e2c2c707060e0433786d31b66251c49289110c560cdc179865d13662054438876309e6429447e41c38206007c1be8d2b019604cc4a181030092070c357801f06fa17bc69b41c3819624f409989430206012438e80f7003e0df44a384e310e2070c2838ce903aa383a0e1c103037b0df400f8d2a82070fcc1fc8ef681ef007c1be80f70a2634c207bc6210196250c099801f07e60df41fc845101ee34a408186af0bde34ca081c01f06fa07e42f68d3481ef120434b80cb128e0ffc4e683830702251437286dd14fa36cc47e88a51221037e1be801f06fe348a065c01f06fe0df469183f307f2032c2558451003e0df407b80df14a236ec10140df8b0619142c083f307f212ac228837f026610041ff83830e3a070c23d8d65055a0a6c1538edf01be04940ed89cd03c2076412940df83b21c741ff8383070200641fc801d025e037c056809d03962bbc0a48e4f1b661b7207bc3f307f2032c25584510266100403a820301ee1abc37285bb1c9a1a7455640f787e60fe406584ab08a201d41018133003e0e0c1be80f702060ef40e2811503861c743278641090e372c3728bcf03b206f45f241c387060e041fc86c1038607e20e2c38306fa3afa081c3f307f2032c255845102660e0c1be81030a8e0fcc1fc80cb0956114403a82030266040c38e83830702045410086c103871fe47198abd0dc5040e25586410c8a121c37281d9038503de00f837d0389032e06580f7096e040c32281150af2160c2ad8b57043507165fe83bd1a59040e1f983f90196114407b8203003e0dfc1be84b70266118c1c183810e3a040c34186af1c6640c433a869707361b8c6e581e71a5a148c1af801f06fa0fe410682cf038a32f4260815909da1f443e4875f07ae095c50a8d2e83cf0fcc1fc80cb08a203dc00f813304061c741bf837d096e040c34b8dcb20621b8c1c083831c660e6c35783bd083a2ff40f385ef1566236c5f287bf0721079e1be8522820704cc1f983f908a2080c38e837f0dca) (ReplayFast.packedGroup 6 0x177c36085e10f761b2c8188dd50d9a09c40fe86a301ee031408e84b309360a7410d40f7803e0ffc1be801d035202b404c8d61029632c46ef80f7057a235468b85071a1903de04082fc80930fcc1fc804880ff09e46cd40338b420fcc1c1838107f201fc01980f70bd6043c719804989120122087c01f08020df41fc8ffb170903de00f86ab05da0ffc00e898511b60c941948313120e21f40a48a11018630b472a4033803e0e0c1be838100662dfc719407f8a92015407b8577021e0454068807f025201542bb85a10582046c40987e11bf204cc45c88c311521f740f8828f06b63f4c46241338bce07d43ef854f0b121694093cf770fd901fe2a480f7022a043c02a857705da0ffc00e8977117e24cc4c588dd0a6a1f7c108902b0fc61fac191830f0f8a1e2443f8149123e01fc19b8a7a81a3049c06888be824f049c094c92d171a22ba093c1f7049e0b0445c90fd22a21f7208ac2330229046e7cb8f910cb904562a480f70bce168408a837f003e0df402a844d1a3e0edc5388f1f013e1d445fb81178dfe2dba08ac5c7022d043e02a854901ee15dc22685e70da217dc0878114822f040c08b87ac821f0d7c00f837d023634bc08187b10ebe097412f8213021d046e1af85cf04ba1d6c08bc74f1e3d045647083170529043e00f837d17fe027c569410380aa0edc00f837d06fe434c221841d1a4d03de738805507060e0408180f706161b9436f8db30952192a07bce71020615ec02a80791a3210041ff83f307f2007415f82cf010219ac1b8821b0292178415680f709fe1224176801f06fa02b44df898510fa241c5cc8a6a81ef015400c83f9089603da081c57b00aa01e468c83ff00320fe400e831705960c8c18786e50436052422582ad03fa383c07bc0ad03420272065c055089a06f2060c01f06fa34da03ac40107e6442202fc5710b810156060807500be015400f837d0bf617dc3008d371a5e2fdc10980ca81b713047ae40cb803e0df45ba803307060e0406586c90dae38cc68b8367115e24dc466856d010224bc6cd85cf1de22392065c37f003e0df468f8bf7008a161c2f380cb1a2e009c06d80611eea1bf206dc01f06fa2dd4019840107fe0fcc009801d020e0434647817d04fa020c073871d062e0c3c0ca86810d9e0a42065c01f06fa2fdc1ff83f306ce097c3ad875d1c061bfc7348d2901b6043406540db86fe007c1be8d1f17ee01141ff83f300c20094065c9db191d030602a801f06fa032c03a805f00aa0ffc1f980db021e040c49e81150a0e030407b84fe821f007c1be837f0bee349c1de8bfe81b7107c2c3805f00aa179c1bb80db08861eb43d8876f0ebe040c49e8507022a251c0878944822b015436486d7038d043e02f80550bce199c315865b102620546fc87c50d1e0d9c1f18925046e1b4484f89488207425c02a40db80ea007c1be837f01b62fea03ac05f00aa00cc2f3801f06fa0dfc30085f716fe348c6958d39013e314c11c8c2f15ae1c34698875f0a26422c1f1807503060cea07ec18314a503ce5698d7a81bb141c73140d1849e24ca066c58713ea169202fc055003e0df402f86011a55017e066805f06fa007c1bf8d2309220ffc00e80a71d3e2fec0ec81d3039204841de8925028a21c46498891128a33040aa80fc819b017c02a85e7003e0df41bf8d23083a029c5fd83bd2059032e2fd8d368183007c1be85f71a6901fe00f837d0bee331203ac3ff07e613fc0ed8ee080bf007c0604055803e0df4009838100320dfc06580d101ba040c28e811700aa1964252849b01e601d40de810f00be2f9403f807a80bf0344081801f01ba144c02a80cb094a01d4066881b0f3e0fe47ca801900be02740de810f0782107440f87890cb2045c282837d002634c46298bfb00f6083456b81151a7234dc3578dfa822b17bc7f78ab310b622743d88a951ef5017e068801f02060df402f8d2b021f007c1be837f01b70ef4691405f8196034406e8055094a01d4066881b0f3e007c02f83c2819b082432f82c710a1017e06580d10206037428e811700aa1964252838106fe126c079807500be01fc7ca80cd10b6214441e862f0412204c40a8df90f8a036c426883d035a20ec040884481b71b64369828b10be2184176866306921a342f486ba819b032c068810301ba147408b80550cb212941c0837f093603cc03a805f00fe3e54163865f103a36d408980cd112606ac2e68872819b01d402a8f950c5e033406780db10c6020444340db81ba14741c0837f01a2015424d805f00ea0b1c32f88150f8a032c08181170cb21294079807f01b606c46ef40db85521b64369828b05da036c4358881110617e47ee86630d19036e0408319119101fe00f837d06fe338c67280c5077a254442d86052161017e03a838106fe007c06e80d100aa126c1568f95094a196408181170a3a032c1c1837d0026006403d85810b0611ec6b3807f0b8e03cc06d883d1126221402f8a81110e0334040886281b7036c42d885110c22104104834904aa204c4268df90db23f4c42f40db858e06ac0d8865f102620546fc876301b60a2c1cf8931115e020422740db88020ffc1c1838105da38cc36f82610d021c747eb862901b602044358deb10e5036e47088df06923f4a03ac0dd00aa3e5425286590206045c28e889f00ea21744c280c5035622c443f40c5803e))) (q (q (ReplayFast.packedGroup 6 0x4e00c840107e6004c00e80ed1c0e01541f0803300aa007c1be8bcf0aea159c10988ba8033015400c856b006625fc02789810c56006402a857711760b14326801f06fa11342f383b707fe0fcc1bf805f06be1b6c3688969130601d443d84ff09c634846948b77083a110c3d887ab0ebe1e6412e83ab0cba07cc1a3804d1eb501d604088d880bf00cc4bf804f130218ac00c88d900aa15dc45d892f049e23c403a86cf134a25a448d82f30cd242cc40a87c50d1e138c02f4075806624bc4c0897f00aa260c370833d095e216403a81b705fe3f1a03ac05f11b1013e00c803311b225fc02a857711760b142b886c90dae1b544b9898312d242d440f8789009e017e040887a809f24bc0dd8fcf01f6093c77888f0803300cc02a804f003215bc46c4019809e00cc00c80550ace236200cc04f00aa0edc00f840107060df41fc837f21fe15ec02f8e71170234947668075059201dc36e84af049a35940788c550946006203bc38306fe359c1264075809e017c2bd838306fe1b7c6b38e4480bf013c87f857b00be01541c1838106fe01dc13482710c86428c71986610cea36c403a829b059a12a42b1884511a2237447088cd0b8e42c4491918080ef013c766405f8cde09c4766404f942600cc02a83b7003e0df41bf804f037a01e402f8d2517fa4394022879d0e061c3c04080c5192a0094786806500c633ac084851d0142044462a82511af5017e02a81bd009e00cc2f7897d0ade159c0a7404f837a017c74280df00f2013a03ac26920e21b92027c41d006601541db801f06fa17bc4c2897512fa2864221864d0b8a15bc55587ab102622f43cc82c50a060eac5df804f009a028437c8be5066a0d8c2fc893080bf007c1be8d2d06fa0dfc00f8d25006601541f08bfd21ca1e74381837d06fe007c692805507c22ff402283b7163100ce060807700aa10041f9805f0bf601dc03a80cb1fe20b241f984010b7601fc7eb8661019e0394040803281cb033c03a83f3080201dc2dd80cb1fe20b2436f83830c8e0e046d9808110de21b41798880819f01d41f9840100ee16ec0658ff10592191c02a86e5059a0a1c009801d029a12a407440cb80ea004c19191e6806701dc019887f10de09bc440407f87e610042dd8647053e3ee40ef8ff080ef01d413480c10d5241f43574075818201dc03a80cf00fe00cc35485fb01a21abc065919281a3007c1f9837d07f212246eb40cf80aa004c00e84a90309032e0ea903e80eb01fc0408077018600cc00f88dd1192237c3188075200a284440d82ed1f762eb43e380cb1bca235a065c37d1aea3aba03ac05508020fcc02fc05f00e901de06085fb018201fc00f83f306fa0e0403b8b05160e02046cb4077818201fc20083f300ee02042e0407780fe40e406086a10d2a00cc1f983f90102232446880cf00ee2112060c033018101fe03f80c580aa004c00e80ef095a039a03fc033003e10041f9837d070203145828b07192a1abc2fd85bb1426150464780cb00fe123a065c01f06fa015406583e1179d032e02a83b706fe007c1be8c8d083a0ffc5828b070d5e0fcc2808c91026e141422081170f5d03161be8033003e012469b407f83b60fcc1c1912e809310041be83810bf6012403f80c5091e3bbc353851301c9031620083f30c8219142dd407f94e60a4a024c5fb07e60df41c083f900921a5435386a1091e01de244805500ee12bc00f837d1bae375438e84a70dc60ac414f8a4b025d012602a84af0bf610041f985c10dca1b741a88227155900ce02a80330ae200cc2d0838306fa01244c288db1d0a241c15d9005102a1d8c0cc85470c8a254403f87b7039d01fe4c389070602073a024c03300aa15d401985a1033200cc2d0854900aa007c200838306fa0fe42a38e850c1e185c3228a13137e177c2f08049095e1b4c25182d500320f8415a401980320074121809902090126509805507c20ffc1f984f9003e0df42f78bf71a52084c46188b709be22ca019c033009201fc2f38f371ce101fe06280490066015422685770bee01e403f80f9003e0df4461821317fe043c5fb407f81a20df402a801f0bee15dc0248033019601fc05080f71a6a2ddc5548c5081ef007c2fb81030f621ffc3af87ab00660154068833b0d120df42bb804900fe028469a8b7704b23142068c055089a01e42fb8577009200cc03f80f701a103e6344833a81ef007c1be837f01ee345c5f68e05004e41cc68540f7803e0df434488df11860204109888102be2f92068c055076e007c1be837f1a6a34346948ce706ce08cc59b407f87fe0fcc2898f21090213fc23f8081114e0a1c526407987c20152024c0330676284c07b80490d0600cc2d0854900aa0edc1bf80f900f215dc36486d701a20c0c59b844306ca0d843d687b11c061d7c2d385ab04b6162c3ef87e10fce204c41b90fd0d76263203cc055130a25d446d862d0cb6204c3f087df0fba22f40fb80790f7e23cc040866b1de201fa07cc01f08020df41fc8b751a5e17dc2ef86c10d9a358413880f9126103de02486830066168402a801f06fa03dc22685770dae043c68b8229114e2334109836717ee029c672410f80aa0edc21540f78092031601985a10452236a024c01f07e60df41fc80490b8e12244df4049803e0df450989bf00aa179c2a48033009215ec5098079021e10041c083f906fe) (ReplayFast.packedGroup 6 0x306541850280ff44bc1fa86970c9e13ea037cc2f1f26434a004c00909aa013421b80ad006201bc56e8df300fe338c61e8cf50bde04e203fc0f700fe171c1cc804b06f62d4c5a78ceb077200bc118881901f21c1c38485390a621d0c3a7878f0dd21e6c110838b08ae140c8138595150602560f480c91e3501fe07b839901d101be004804d086e02b46f9806f19e501e61438eed08fe12e2028c5910472088c3788d9d0e9e1c343b687590ff62c046c984c52112175c0c9805080df00240378079018201fc675804b083a3ad203fc00900de01e4060807f012903060608cd900960dec11888190e0e1d3c10f82d71b1205bc266801f0292044463f40c18b2e02542f389c901f101e6026800900de30ec1dc807907ce310a03cc0130b2e0ee45708417001600bc2f98a650d4e3bbc040852d142e0e3427f87910a9501be20e804d01de01bc060807901d208c440c8d63163a1c1c38683b91c061d7c676917b232103a603c8d0919d630bc7c98ffe818301bc40c8d770f561c1c3c7874f0462012c39b822119da16141dc802f1ffe0e342f389c880df0134622841d019e30ea004c009009a10dc05680e900de03046798421009603c411888190e0e042465a816d1d6a1d3c025837b0826002c5aa8e491916087c16b8eb90292320c088c0af021f00ac374410986f610842608ead1a0903fe590853f05c21a64576406f99e601bc07f4105851a08d46e287dc81ff013461e80f79876031c62140e99dd62a9402680e919e6013462580ff222e00c48f3816d196a089c20c837b021203dc08290330bce33b46428ebb0d523eda084c04d01fe13041dc8ced185e2d94383410581ee110a07fd117187a311461d8c1f0bda0ee45b0400980120304682839919e503c61cc8d0080df01fc07f806e8013013421b80ad00123bac06080f119e5040e0188167017a04940918f0481e303c407fc3b919d103ee0188167017a04948938f731e0903c62f98ce910320f8438480f90f3614b47498502818301346204009809a10dc0568eeb0012013421b80ad018203a40788ce306f233dc11c85ed222e01341248993154217ec5228081139e136c8ba40f181e20ee46768c2f0e0e1d3c74d8cec81ef1eb43d5878f1aee30bc6768ee9190903c688b88190e0e1c246bb878f0f361eac81390330882124467685051dd240040928c8481d3445c0748cf0818304c40268c3d15be2b6c622843f187500260268437015a002477580c1196a0cec0ac84c107ba34142f786890d250306775804d19e234041cc8c3e80df107480a881880130134060806f01e233d465a804d187a10840048cda81e332d420e80f700963ad411888191b0a03c207bc41d06f6130461c9053188501be0268cf119ce30fc0378d00818303040268cf3086e02b407b80fb10321c1c3a78231196a03fc66c8d89043d03fe40c837b083a1304383876f0b261654384879b0f1e1d3c118804b0772140c8138651005e087c374838b04ca02d48ad40f9883a0ee401780f881f730ec1dc8c39185232d40ac84190be60f8407d808113ae35841718da506961b7a07dd0131b4a295207bccb5187e337411882d901ed03e66ca90f5071a09446fa40c1996a013421b80ad01f2030488b804d00f203ec59d8cf719b633c467a8c3d13ea456207dc413196a0dec07d84c101fe040c61787071ebe3412081cc391c7a310a07fc4c100f2338468481590d120f6c34940fb80f22d0c61f8d031a02392429680cc8183013406040f9996a013421b80ad1dd6030688b80c119ee338c66d8cf1044616441bc84c11d41030607480ef05b20304622823101ef2064078c7070e9e087a077cc3919c2039466c40ed8e5a04f2074cce7187e340c072cc2f1f262db206fc67f05d103464c99032819f264c5b6404d809a027c5f540cb8026165c20c8d990be6285c77740c58a5a030e3418f608183164426082d90eae108a026c04d19e6009c109907300ff17bc68240798bde17b4684404d9dce01346798027083a0ef402e80190dfa1bec37f878f0f321ebc87282c30882152424880790a5a0e34674407999d214142e3838d0716118c2f28c4100ef17cc2cb84331472178412085dd20ee12ca026cee719e60134013807719d90136679841d086e01346c5407784262de2026c6ff0f5e0132034c069088501d622187ad1c0627ca02fc2670dcd015632482cb0509013e3248dc8809b341c67d8b6d19e501263228808806702f401b8f23028a2d7c0d28f7301fe3c2414080e6803f004c0b584cd017a3c445af8e41082e00dc33e84ff1ede07447b99197034900761658f6c80330ef45b7401380aa10041f98019003a004c00f85670b75007e2fd8018802700740098019043a00642fd803312fe004c49782c1003a260431580190b4210041f985bb1f721b7c32e88150f8a007c7eb86610cf628d4346401f806625fc009892f0582007c00e89810c56015425788590946257432e88151bb224144d384a9129d004e009801d8032168400e80d10d5d007600f837d16fd004e00983f30802006436885bb003a00642d0803300aa0e0c1c085410ace36cc4bf8981120a246c33482f71bd9004e00c8055002612bc65c40138032168420083f30026030c2fd85c1003a020402440138032004c2fd801d859210041f985c1062e3fc2009c01900aa004c2fd84a90db9)) (q (ReplayFast.packedGroup 6 0x1eb43d5878f1aee1e641c5838d1af6409c29881f70faa37142a741858d4e278c7cd414b829606240c291d31be634da0c6cf331a750626637843714910616799899b1a7505f620e83b9005e43d20b6c68308f105662d784548297052c0ac8f3302d3314c04f8bfa82b3266c7738d3882970ee420e80090016052c0ac802f0a261a9c2fd89e31f3614b42f690f482b3306404f8c7082970ee426a814b00fa40ca0a5cbb7042617ec87c8a62827b01f48e041338d66089c56e81830046470a045c125017a05a471740038006022a04ac507026d022e099808b027a025400484131c9214b420e80708267022c004813d012a04cc06e80088267141c20e8ab31fde1eb4063874f0bde10741bd841b04ca052c04f8ae6811704f404a800902b2022c099816c82bb08c4761413387ba104c724904508c604cc015815d0a5a141c40c87070e1a1f2c27483ed227d04ce2098eb91955022e004813d02b204cc69b804b0a0e0ee4045802f0e2234540dc87ad0f56063c3c78d770f320e2c6bd90271f6242da099cd37083a41e43d58d7720d235ec3cc804b0a0e0dec1dc808b005e06e422390270a62017c32881f70faa456c3e084bf0fce04cc7c7416d883a437c83c4159812a027c637413d827a0e646ad4157949e02044e9414f883a17bc3f8413d812a027c634412f883a0dec2f78fef02961eb207ac08501590256004812f01ea025409e814f17f5054e82c87ad1c063b948c7414f883a17bc0048ab30a0e3fbc3d687ab0f321d3c701837b1afa106c29682651ad2052c1db86510ca60e9a0a5c74f1c0616346be8dad1ea23ab420d8f7f0a5e14d4342822f097a1dda09ec009025e025460b413793262a8209ac0bd16be0422097cc111ab6040600c86ff020103d607a800880d73dc40d9806a81eb03d438887ab0f3235dc3d6878f086e29241dc841d06f6022c01790dd0a620e2c097804b1af641a4281902700be1f5432881f722b61f0425f87e70ede04ce2c7854e825f02545e440f581ea356c7e08c1081eb1eb403e878f21ba304a045c3b9026a1c4203ec029008a0ee420e87ad0f561ebc3c787990dfe41241c682c321ce3c3429c87bc800701f4045800901ea2a9477585f3013e000c20e833b06ce314c0258c93103204162428707041a1d0c2cf90ee8007041404f803108323bac0928c4b020e057c09780031982059c05e80fb13ba3c14019829907f6046a097ceeb0227027c629410798960cea001c04b0a0e107451d8f151536062c05780030e0e1c2c3e587430e7a41840df846304aa3cb2082ceeb1a6103d67738d311dce2fec04aca0b1f0e0062045c07d012a022a079c99308890256004809501e6141c7758aa11a7103ce7758d35013e0c6c62840c39eea1c1a04ac7ad0f5635dc3a78eeb013e361c0798c56811701f40048ee70116141c04a8a0b15422ffa04acee70f5e1bfc3d6874f0032361c5ff408b9a6a266c5fc407d8012030c07a85f30b2e171c1dc8419005e027c04a807d0a0e1c443d687ab0f961e3c6bb8799071a0e2c29684631ec23b4c113808b0d0604140708c24820b041427584c1186504160af8c2a812b027c20e8c6900960254383880e812b012c01785c707720dec3a1874f0f1e0e341c585390a62206411886e90e12088413384570f36165428190271506194404a40f58186002407a802f0be610642cb85c70772041c03e85070e221eb43d787cb0f1e1bfc1c6838b1b1614b40828bb91da63d8409182270d0612ec7218bcc820f041c7ff91c11822141401783b9083a362c37e86fb0f1e35dc3cc838d0716468c87282c30a5a118c2a4849100ee31a2083c02f0be610642cb83b90f5a1ebc3bc878f0dfe0e346c5852d17a63b4c7b082270d0604dc19d40f5805e00242f98c4b0832165c2e383b901ea141c38887ad0f5e1f2c3c786ff071a0e2c6c5852d020a118c7b0868301c2041c27584bb0982048c5dd410782be054c5ed40f598960ee419d83671822362c37e878f1e8a312c19d85f30b2e1de43c7838d0a5a3d843418479199e03867aa8f3d0e69030e01780c30012038438887ad0e9e0ee43c7838d0716361c03e8cad08c604947aa8c4b0832119438887b30e7e1ec43af87ad020a027c29687cb0a0e10741bd8c4d186e03d40af84c11efe179c77184ea820b1c443d587991aee0ee4045c04b011635ec2818105204d03d65da87790a0e10741bd8c4d15f230dc0af836720c641441f18f7f031a062410881f3206e1dc429040e1819e3572061c02f0772002409787110f5a1e3c1c6838b0a5a038409985e708c61c443d9873f0f5a1f2c283841d06f617b428b8c4b17e6057c1b381c1020e3d545f184c11efe13ac2c280c281c3002409787110f5a1d3c03e813301c2361c5ec40e18e221ecc39f87b10ebe1eb43a7807d1896361c2838ad1159a2fcc0af836720a20f8c83181c10422083c07080f50e3e044a099c0090e2217ec41f412f826604ba09bc36702b644da099c5ed1ab904be7ff87af0dfe1eb43a78d8b025d04c60838f54825f361c60a4013802628a2094c01303f5048e0098d988237004c68d411780262cb208ac0131e01044600986708213004c33e40f780261012010c013004103c620e837b1b0e45d43788d9d0f621fb47f784d9232103be360864f1e41033e20e80ce81d3012c39b40e58bda2c9a064c42101c9) (ReplayFast.packedGroup 6 0x1740bc80630c46433456c86b0816b01740bc8063014e05ca031c05d1e66018a03ac37b179200ac40c804b21d5018e050807500c602c405380b517fa433462a40b5805a2d740ae8bc880eb0284031862300ba04bc0588179014e00ac5ae8a990d61018e077843700c601d45248c9480eb0174031862302f2029c077806f0c4601d400c86fd0e9e361c58f86b080eb2f3c0678bd880c7188c02e817901de018c56a86b1184d018e05380ef00ea018c86680e917b101d68668bd680c7188c05f805d873a000c053805d00ea02d202fc025008a163420e837b1f8217bc0d087ad0f561ebc50c904b098a130c701879900be1bfc328851f1b5a0b0c031863319bd02d6080839901422f1202ec05d00ea02d47738cd0816f00940ca40b580ba01d405a80b1016e069460940b79dce017205ac03901de2c3c5898bd3194e05d464482d9004e084c00c8b5d0dfa1bec05a80b70e861d3c84c81e9044a08bc116827304ee16542c98d8280bb017403a8d30835f00ac1bd804b00fa0fb40c941ad86e246320bec0a7000505d60bb91e680eb0e74001817500ea05f405380a103572eec0808c3482fb01d40be41958426006413a8d8080eb05d41ce800300ea0654053837b083a13040d080b100562d740508bc8834b00945ae41a18bde43620cacee7073a000c053816882eb0e740018175032a029c0d0839917c106860808cd4833b330c0808bdc832b05d40bec05d02fa3bac660417580ea04be05880c980960dec356881880eb0e7403a8002818f00645e74075818e017403a80c901de10741bd812f02ea027c60e41758bde45c2097c0ef02e901d6077841d06f606542f784430f5a380c03a8dad1d5a130426c8afb15fe04ba0cac0c701de05d40becee702d105d60508c26818f10741ce80c70012437c7c440c7814e031a064c0ef0191031e1cc805d219a031a064cee71925031e0778077979e3b9c5eb405d873a000c0638175019200a4022805d083a05f46688d8b04261bf437d86ff20e61e3c6bb87990f5e17b4824838d07560ea48e08cd308c614b48d185490922141403b8c3082fb03240ba817d016200a45ae419382aa02c416c86eb0e5639ca0bec029008a0174077841d194e362c10986fd0df61bfc839878f0f321ebc2f69049071a0eac1d491c119521794231852d0a9212442828077184505d6064805d070a05a2064c0a101910576016804b06f605d2064c0c9014e2f1a064c0c901de029c0ae4175a1d620620aecc17183230445ea8aa502b903ae7ce80eb02ea0c940be41918052011420e85ef1f8241cc7f190f50f561ebc10a86390f321bfc16187212039062635389e30d6105f65b48e0d1ca105ce2d0862315461ac20b4c39d000603bc050813c82bb0cec3938bde827b04f46298bc71b161bf43c78ee9184904f60be90cd024300bc025837b103201f438387090b2616543c786e90f363ba41c58267204e2a748e640ef873a000c05380ef027a0ee41de8169077a0ee41db8d7917f503be077839d000605cc01b815d10421e34025837b103204840178707071638ec374415d81de05740bed0cd17f5057678c815c82d33c5c5fe415d9e2e04f469b40ef82ba0e7400180a1178e0484077415d873a000c0508f1718a5052e7bf8c32827b0e7400180a71e2e036458e8f170202168421b8bfb14922f1a074c0e9019e2efa077c019077a107437e86fb0dfe1e3c3cc87af20920b0c8e084631f5103661de91ce8177185423f904080d717ec0a540698a2617ec0c24003800601ac034407d82ba2062035c07d073201aa03ec06b018e3ccc0b4406b801201f405d806b01de002c05fc5f30d4e144c4f180be80d7171c00583b900d60644017850502fa179c6558bb30326305c01883e101b2118c23a847f071616743c68d771e062a6c1fd8cd501fa08a484340d99f4212c466a849115e62a6a035c3b90b8e002c035819102fa179c282813d00620f8456e833b01b2118c0c440d9805e165c1c5878d1aee3c0c54d8f5707f606bc0d9819504ea03620cac41718f606360b78ae4831307740a5cf9b20223e1209ecac7141102fe7cd8a5b0a7a4044360864f1f0901ae2e38193162e06442f990f900d502ee03e817f006e12040428437017602b203ec07d017e03be7998d36817f002c799806f18a501f6004807d005e10dc05f8417001617cc09e85050296027c57886a7030a296c29e901101dd052e56380cb178d04f62f98597077247043d6878f13920e3203ec4d5027a01f47ff85e70a0a0ee40c4814b0dfa00620a5c02f0f1e41248eb838c817f292463740bb87c2049405d80bf230d01be2cb85f3019610cc7fd40698296000c037806906360632034c18d0bd210740b48039219611f481783b70a5a01a20b4c10102d106367998d3880df052c00180090772063403783b90096135420e837b176a00bc29b90dd0f2a1e343c887490de235dc3cc858d072a07b454d90690a06409c37381ef083616a41f7823d0476194422c82b70cd2131a0c9c04b07723c3408686fd0df6407c3c785e5201106361dc8c9b0b422d8c638414b8006052c0c9819501d206320cccf33198506560a580c91abd03f620b80fc82fb0ee420e8a5f1ffe05f42f287aa8327000c0a58085001610dc35385130bf6278c21a86e5030a1b741a8916d022d06461dc804b005e34548e081b9031e)))) (q (q (q (ReplayFast.packedGroup 6 0x17cc6f18fa51ec2106474580810bea165c00d40938be6031404984191d1610bc2cb8e25018f156404c820501b5031620c8e8b0126015c04cc42f0ab228e41da867909a5024e2f9842f0b2e3fec20c8e8b099e13442d086230126378c2df40938b42188c0498099085e165c7fd84191d16168431180c19ec202fc3508e0a817f10bc2af852b03c6036a04cc4191d1616843118597010202fc00dc5b70d4210bc7fd8e0b100e157c29587b50bc2006c04c8142817f165c2d0862301263d8205cc50717d5024e21785970be63fec2a0853d0b72382c74540898b2e17cc7fd841501ee4044063406d813e3cbc02f804b18ba168431180bf154a012c77580a70012348c1f080310be6351419d82310a0e057c1b38089198e024c64c8125020602f40b380fb00da039c7828e1d1ac243bc16485b70fdd024e1b3815f0a0e08c401783e1084211a404981052035024e13a8367007a001406b871b0e2e1d7c39d83e30182095a03ec50703161cc2037c0310149018e2d08623017d017e69f804b80de017c78c8c4b006e106402585f300c6165c03e80b902ce02b4049843302463fec26884cf1bc63d840708641100e189c08d900f0132449a05cc06f00be012c0018c4b1a2e17cc1ce8597181633ec6958087199601141098d8b06ce033c37e852d0ef205b47b0407d9e32000c62580a118ca000c68b8003073a2e8c5d38d2b010e02e2025c06f0be6017c2cb8c4b014e012c04f816723e6277401984d1099e3ff46f18f6101c2190431383e10aa9012e04f800318ca01bc02f80a70006018c62580e31a2e10940258ccb19f6062c16c80ec80df105403784cd031901be03784150d66089c809406f800601f463280c502fe00dc0d1806e818b000c03e8c65018a2cac59480ca818b000c062807d082a319468b80f1008a009c09184bb06f6064c5858b0d019503c655c8ab7019503be26680e9882a2b9203ec0c52046000c605807d1a5502ce01380b2818b165c2f980a7018a03961138e78818b1a9c05f85131c5a0a840eb40b38426203c86180e50e11017e02f80638006354202fc05f00c602cc062802b00961094001837b101e430c3848ee717ee084c072cf0b00c1031600180ef181502ce0018bd100fa265c647407d87764332031c05f00063bac01880e900fa018c0ba8d17016606bc65e40b380fa11a401880030166012c21285f30b2e444440787070f961e3c27680c51d29018e001803100fa02cc775804b084a018c65e91e519c902ce0a691e718ed018e2348003083216842e391110166089c0318d16816711a42f98fbd1da61a0c2968ae280fb3bac0018d2b0006029c01880a51a2e11a42d085c700c70584025842500060dec5d18ba719f60d9c407807d0b261654031870707da17c43e5810f100613b405986870efd017e2f985970006017c64e8c631dce00ac694809f18120eec6c582130dfa1d0c3c78eff005610642df8227204a345a02fc00301ca03a407880a1178600ac7738c4f08d20eec02f40f1800603c47738d2a81e3000c07880ef17d103c60018f43181503be1dd8f411b1503a60018c9e81cb000c04f8c64817300bc025842506f6203c118807d0e0e1c242c985950dd21d3c3c7879b043e0e2c774902705b2119c23280b880c7018c4074021817a008206dc4090bc1036600a8142819f00a47b2838c81930f84289908a818f10542fa8fb48183083412a906d00f502de50e8626816b1aac51640af830e058a03bcfcb0fd100668aa833a80070e740be8003077a0ee45fd83b72196006203ac17503a21f5a02fce8d0715017613a89d28007017c02e801902de13341ce8ae90005018e730870c80bf0e74001801900ba05bc26684170a2a13fc355822920d63c4200cc0190772017c6988019073a000c1de805f00c6029c7738c1280c70e7400180a70bde017c00c83bd076e35a4296839d000610740508bc500961fc202fc05f073a006400180a701b1017e1ce8003014e00641db8d69073a000c1de805f00c602842a18bc880c710741bd80631ad214b42f780a101b62eea031c5a11ad2104c01c80a102ca2a5c54c8e17191608a407880ff1795017e00c83b71ad20e7400183b9077a03bc042805f0c4601dc031854300ea02c45f0406382ca385c04284130072150c565822900ea14fc64580af05c2052202fc019076e35a4025852d029d00661ce80030142018c02f8019014e2f1200cc05f073a000c050806301de308c080801918d61bfc3d7903318da2a9405b8c4880c70e7400180a702d2017c1ce800300c602847738c6e80c7029c0508101178d017e1ce8003163a433402f8063014e012c77380e51835018e02f804b010a03bc05380e5027a305202fd0cd00be029c7738c1680bf029c07780b500c62a94053805f016b05a45fc40638242304a02fc08500be171c077813d005a2aec5f780c9103201f413a80b30e0e1c242ca80f90e861e6c29c80c103d1017e077813d17a501761ce800300ba3ccc03180a700be02d402285a1086e067452481ab01ca280202fc06300ba029c0d484d501de02d402f841d0bde110c3d786ff0322031a05ac41d00c601740bc80a7082e03bc1bd85ef08861eb43c78e03034236b425d86830a022f54231900917f5018e02e8063019e0e1405a8198819f018c0538437016a2f846618a49219a30d205ac0a1016a) (ReplayFast.packedGroup 6 0x2df402c40bb9e92003400a83cf085e289c2ac8ff50182016c561851d00b338a42bc8e2d231a18fc36286c10202016204ac00318ba348c0438b1c81130284016406d805a036c05080a700da0f1c6b4852d00f202242f78095084200fc3f84095933231c2044c5ef15822f1c0668c1880f30f1c02d884304360a5c07c406d8006029c2f780891806317401f80d8809b1ec407d87aa80834774724402d81b601340368079012a02b46378d051766002c0188f2f1abe17b479980c9008234dc655833b005a08e413a83e301761d6c1068db8812b01e402680db012a31040568b470bde0f4c7978d07019a14b46b4853719d1025606d807900da013404a80ac8123314c0488bc6812b3ccc79785ef0016025406a80dd0a6e00bc01a8f3104c61d2a06ec03116fe032402080bb19260cec832827502b6055a06acf2f07a600c45db8d390a2603246568041067609d408280bb8a260f4c4e891c50a464064096811f0aba299c36e83510565010628980fd07f6010204acc531cb231c203cc06d009a036c05680031a9617bc62e8f330a260f8405d8d231a9614dc291820d0e9901b602680db00f203740368d051a6e356c6378507012a305c01483bf01aa023482485d5025632ac231813119a9025679780951abd01b602680ad01b6037402680791e5e01b46748b471882042668380358bde00d2036c0db009a01e479780dd00d901c611c840e80db17bc038806d0a0e2ebc698803518d101b682c8d0f0f5a1ec43d585371c061d7c3ff8c5316f601b48c840719a7231c46ae8537084201c206ec0db009a01e400580dd1a0a356c04a810881bb02b42f783c71ad214b479780dd168e31040668d0681bb3cbc1e38d690bde14b406e8507175e31a40668d5c81bb14b46878e6318e101e600480031a8a352c06e8c5c809b036c524804d1e6634dc0018d230bde2dfc20b800b0a260f3c414855700fe060c0bf8081067601e48de8c92809b292406d804d1a6e34c467485ef0a0e000c691810f1a72417c82c87b10ffe4534414410f80061fcc691404d81b6027c0058003009a01246a5404d8016043c024c41308620f1c8228d6900ae0ec42ab903b009212842a28111093a1b7433b804d01ed043e0018c030bde000c1ec91f51ad2326429680250915042607c8d5e81f72aa43af87ff00d901061e78a2716460fac24b855d0aae38cc372836b06de010207cc3d90f163af42ac842f001a196424b857916422cbc74440db9aaa036c69583791492319407d80f90a32105c0bc80a7181604246ab85eb0b0e109c76a87071c061dbc25d84ff0d06455a084c0a7181605e428c8ba9174a3d8c8b18d3f076e15642178f4900b616047fa86731a3238a40d39178820b14dc1068e9d03d612e43a484630f2a3d6207dcd2b149231946aa8d5101f2029c605803f01f6355c2f5858704723b5483387070d6e380c56481ad1a2d03ee6958a4918ca35546a880f9014e302c5d48ba501f610bc2ac9163076e016c41380c11fea00540068e29108615e47078d19043635d431f8101823a1ad4765817704f63b0207cc0f91aae355472c8d2a81f334ac52480f91ecd03ee60580290b8e0de45d18ba71a7e021c21288190e0e1c243c786ff0f360f941c6838b1fee411c3b7853308ca162c54140f99e5e319469f83991aa9036e6aa80f91aaa029c60580a118ca084c1cc89fb1a7e036c6ab40f981f2302c05680fb1aae03fe2f5899881f703e46058cfb104634fc1ec8045004e084c6b4852d22861c046c8810d23ea327a07cc4131c9214b407c80971aad03e6797809f1a7e0e6463240db97522e942ac842f03fe0f1c02d80da81e300a41df90f481db05bc266841513ba387c0568da90336026c08440e78306089c4ee80ac81c703447ba805708620edc3fd912a818f16440638d8681c305e420c86b3044e312c072911f0b7a166c27f807500c50366109907e81973dd43ad401782f6145400b40c78e5e175a062c4270b2208fc75240c1892e0eb203ac16500e902662898184812717ec51240498cb20122044c41d1ca501b62f58258802f0f3c00b405f8a7a1232026c6550cf2189c22f845d09690106029804107a2016424c82b28083196488a401b8082017c2cb842f003617cc2ac87bb009a0222031c06305d6018c14c834b1b7a0cca031c331065e0b246de401b954a17cc21785970ab21eec00d804d854627e2025c1c10e7207a2020c0630081010e33f82e48037006c06080c680371064745805700360262020caa501260104025806d180501060208093009601346bc83b7008501360258d23077e010e8668c5c80833b9c025809300da300c02580931a8a012c0498041077e348a020c5970096024c20c8123009a17cc19d84bb0082028400440419a46141c0af83670426009c5318fe50a5a14e429884651ec21a0c27587d10f9a1df437f8307060a2c6413980410086331c5ca82da809b012c049806d1806024c050804d0832048c26784d10096168431184bb0866165c01385f31ff603146f18ed31ec21a0c06582131a8a0d9c0af850709d61f443e9875f0e7e095c732822b030e35ac04080d881971a0c6898d0b0a0e0efc37784e7190e118c07040c788323a2c21785971c4a17cc06340c188323a2c26784d1085e165c2f98ffb1bc60302062cd611e9e0b9200dc4191d16133c268911d0b2e)) (q (ReplayFast.packedGroup 6 0xc008899b1a9900460258011182d012e31180110096005c5fd401180aa01e402d8055078a1044311899d0a860e4c0068011090611dc0368caf016d00b61e38d6913fe159401640578bda04645504055802e015402b8c550462084c01f80dd07ed015e00b899b0426009c21b801b15a6106462b8421007e406c242907f0e0e179c3a1874f03da07a4110821f0a5a161417785bf044e344202ac01700ae03744cc805480af005c02b8437003601ee4cc8d3880af10dc00d85ed1a7101563f98d3a809717ec07d40178096005c02a404b80ae012c60c405780ae00fc2108017077e03748404057802e012c21b8a49017631c202ac4370175012e02a804b01a22b0401a4055802e10dc52480d1178d012e0688017182d01260b780e8802f005c00180491805005e00b84370036012a00bc4370b42188c02b805500fe02b40248ac7002d015621b807b015a10c488e807b00ae10642d08623086e015426680ed01ee16bc2cc859b0c9e449202ac5ed046601540469133067502360248bde80ab01ec02a407f8bda107c071407b80ae05e42d0862300922b1c35840578092304402b843700f6024c05640578bda012402b80b906762a843d8875f22aa2faa02bc07b009210dc00d807f0492015c0b2833b17aa11a40b082750466272c6bf89c680af17b420f837900ae2b0419d8ac500a22f7a03fc049011a2f1c03f8f13097602ba046d11b00ff0de40628bc680f7012405080b9026d015e5de8bb900fe2eea02ac04917d5012e60c804982560efc21b801b00aa012c0248133015a03843c885e70f5e01ec22140498096034402a8029077e10dc00d807b00ae02341c6852d0132110c3d887af0ebe1bfc58d80488133168431185e70131023621b801b011a31c2066c6a7023d015e21b801b009601ec02a8029077e05e402b8fe308c6382202bc5e70b42188c28c81888097034402a83bf0b42188c21b801b0096312c05081330f2e1e4438187af00ae179c221877b20de341a02bc183044e1acc2de80571371012e19d80cd086e015402580d10036028406f877b1a0e084c13a8dc720a1037e078852d0bf6046a066c4370b42188c02a8431223a034420a801b014204840bf811101ee037c6838cd704260cec0a8836705b2275450789aa80970cec06680d1005210dc00d810108761dec00d80a11a0e084c13a815b021a0d9c025410180aa179c2d086230236047402bc0570862447408b845b0201046e35384151dde100c08e846320921e443d790350a0a046c27f40cd80aa105421885a10c46447408880f70992179c08b8eee80ab04b406880550281012621b801b0b42313402480cc825f006c6384055886e006c03d83bf086e006c02a84430f5635dc4088c7080ab10dc00d85e718e202348248463077e04bc02a8705102104be1df812e825b04b411383bf028e04be296915e825b03440968437021f1684087412d8142034488e83bf0b42188c21b801b0832341c19d815f06ce0f3c81d84971c3202044ef8213141e26ba095c0d10253000c21b801b1a9903461df80d0824313340b5813480eb133403a8170823f144c04c8f8513c6404208ec6a7023a1a9c01483bf13ca13f477785050a5a1e9208ec41500520efc08d852d071a1e443d790350a0a13e4040911e823702042de411182fe05647ce410f9aba006c6ad410580063012080d169207501b632c806c81f7150c1c983c5082228742bc86570aae3b4203cc5f700f103e600d80ba81bb10dc2f3801281b7000c60140d98006352a06ac00318b90336621801b188903269018a3e818317ac56480bf84721fdc3b083e2817717dc00940b58ada15cc71883f11d1d02c611c8d5e812b000c62d409180063522044c37922e901fe058813a80f710848d8402187a2014c01891a7017a04a401040738466363a036c657076501761248a0280b3133407e4021806214a401040558a3a0f3c889404984264142016c03904da012200ed00d00aa01ea00ace6318a5004e0368059005a036c0018015168a2ecc6a58d370a3229246378179014e105c60b83bf005202345029049071a357c231852d085e3f6c27e8df109921a8c05f8012802b036c0368059005a05e405384170142025403f8015003a2c741df8ac1006a306200ec0a7178e0efc039401582f2029c20b807f079e14542f7800309aa06a42e380910ab23d2401e8673002a2a345478fbf0a1a08d43ec87e50aa500567a48015001a45cc2ac83cf077e02d45ef8bd5067616042bc8155003a017203fc3cf0a2a17bc5be8b7f18a62fec03f803f0aae16042bc820d0a4a27ec1fb8d390456391a039c379014e17bc5e38c710a3200a420f8fe30342118c506406d9e66016601680db00b22d146ad806d1a6e292463780031a96029c60b83bf011a41247748463236e32aa036c0031a96029c60b80f900b7266c6af4059811201b401680db014e016402d8d5d18d234c45028c1080b7000c02d83cf0bde03040648421007e02ec1df802900e626b47f140bb817634e2064cc5318e214741bc83bf0052107c89a8a8d09ae3f8a060c5ef15822f1c5fd8c190a3a108411c83790b0e09245438ea509b22aa205dc5870472364c83387070d6e380c8c68ac90511016e6018c5d1a4628146a64059814e02540488b1d01763d240068015079e10bc51385591fea030402d83bf0a3a) (ReplayFast.packedGroup 6 0x2dc0458e590081010e05f8035812a015c0428003000e02b405b8c4b02ce02f401b8f13030e010c14c81251e0900462d080b700de030401a8010800f0254029806b009a02dc018800723da1c6a003c36702be02dc0158275084e3a6c3a986f11cae1c341838d93000a001c06b84dd22e9004605b80b30fda35dc76a805b01820042059c0b71592015a04ac0b3007e0252059c073016d01be05b8ac90fda35dc76a809480a7014c001c00300dd014e06380c5010a014c01880b7084e01bc1f480b3012901be05b842700de1c1c6c9800722e901be7ba80b680a701bc02940c7818a02140d480c700ae01be03780ac818f06a405b808d16021c1c3948031035202340018df7002d031606280b70bd6396402a83e11ed20102062c0f5017f02dc3d08094816700fc059403d8a9200f41e540bb813234e205cc10d00e102de04c8020803b029c00e40b59b0e008204cc09901f102be1dd84250052386c7b890210e1214b4106879b015e15f2058c3df0ba6006a057c5490f4d029610691a081331034203408d811a013204ac0a70091024e0f690db1d6102460c58cd6811f0e64601403580a617ac04781390069023e20980530bd647e402a407b8bd601ea046c18b002d020601f80728087059c05e81450086449a03fce0b1a3900ce0b38032803f312c00f407d80fa048a02fc05f1b1901ce213807280fb102c00d407986ce095a038c027007e084c77d404785da06a40c58151008e295c064400380064442036c0031ab101ae0018d1680cf000c5d2405d80062d0202dc0031819015e0018d5480a7000c67e405180063282027c0031aa101360018cfa8093000c6054041800634aa01ac00319c900c60018c9e805b000c65140218006355a00ec003181d00660018ccc802f000c66540158006350a008c00317d1002e0018c6680133194001c011013e00240018437025e002a004c5ed002a004404f800b014e107c001800918a631a462083790a0e2a843d687b10ebe00642c8806f0295005600b8011013e0354001c003006a012400a84370016006c008801d189601bc656807d19ad007621b800b00360124020802d0022014c00a85e700060f441188085049200c4283803506760d9c0af909d0192335c0108cad08d209d402680811486007451e404d938e013c4e54047827e27f2020c0490081000e21b800b003601246ae8085000600b40248017086e002c2f385a10c46006c6a48b9d086a03340238068806b10dc005801b006a01262f6802c808f11d408b402d802a00b4024804d084211143d8875f00a22e0c0088031086e002c00d8cd7014a011a028c437021e002a026c4370016006c2838d5c809300b400b8040808f0cec11883e2808304a4005402d805a0054210800b002208e4020806f01e606a4042819f086e002c00d8507199e17ec0c5805c808308e419d80cb07c500b600a80030842002c008823900622b7419d836707c6023c3ad87590ebe062c0338d770f62364c22280050366034c00b8cc7003e326200ac4370016006c0168d070bda005200bc0110016106402983d300da1684311806900d6144c23a8ef30102386200ac02d002e00541bc8421086e002c00d8cff1a0e08e406391751e261cdc26084bf0692011c7678196802f00541bc800b002200c456e8421086e006c5a38b4b1a0e0cec02880c5196a12ec0244015801233a2005c015086e01045248c6f0016016c00a8011009a005c7978071234e08340c08d5f002a08e46ad850700ad005e008804d00a6002c02d801506760f44797801700e2040c66a4071802a32aa00bc0dd06ce108400a818b0162023a005c00b086e0104524801518dd002e02d8011009a002c79780dd084200546ad807120f1002e0268421002a004400b80dd1e5e002c22280718f5a1d3c6c38d5e802f013402d8421002a004419d836702b6037413a8f2f1abe08e4047825d03161d6c2898cd50ef2467c00b405b8022029c00a8d04809b000c00a8d4a8083002400a8d36806b002469c4017882e005a00ac015002210dc0018041006a29248df4041802a396401ac0090226004200bc4cd0081002e0c1841700220f4c029806d014e002c282869f0aae0fac1fd80fc802b037401a81390842021400880a700122dec67480031a463cbc1e98d3913ea005c8c885490d060fac1f883fb002a34c40269078802b00240c190f7002900d60388011006a3cbc03c805b067501ee2c380bf1c7d01e600880a7168e042201ac071086e000c5c8803501763532038c33b0022029c0048ce900b717bc11883e31eee1d62020c16f09fd005e2f4841f047201c440087ff0ec21c3c3d8825d160206d47f74009886e03e40088df30022027c0048017012a024402d80170012000c6a3841300062e2c00889f5008100260088eeb0011016e77580108013016c00b802d0011016e28380170006016c6308e631a9d016e00180171a96141c0a9401780223bac00b404b81023c7200bc437002d00b60538010802f004c00883c9208a35a402980b50aca38d425091948023005c0258bfb0022012c06d4011805a00442f7805b078a35a4296805480b7012c5e340558462049c6be404b8022168421b80bb0096005c00885ef00f5012e1ec8d690a5a00442f785268023004402581050006012c00880171dce2fd2025c04b00220362025c4370036))) (q (q (ReplayFast.packedGroup 5 0x84c0f4810d0e8e1d2438c870101a600146c84003800630ea00fc00318e1002e001800a803b000c623401980062efa00bc003178d00460018c6e8013027c003c0090007005c0018011000e304200bc0070132000c0408d5c8023001c00180a9009d001e04c8017000e00840548c18800f005c20b8007084e161c2f5801907aa144400e833b030602a40088bfa803b00641ea8017003a02a45fd401d8032005c00e801f01522faa00fc0190a22001c2f58587084e105c0bc8010803b01ec0034019802e01246f980411cb2001a00bc0070132020401083d5004e084c69c853701250046003853706f23eb423185a51b3e3d62003c007081a006400e8011002e112435383fb009613fa00ec01d000630440548006803b026400f801d0032000c11c80711daa0434386875f006a041c652401f8006357200ec007010202ac00180991a0500660018d5b00320f3400340199a96026418d8d5e802f2c2400340118a36001e02b8003009e005c20c8011000e01ac3598c4b044e01d428a84ff0996018c8834007802202640428019003a001c01f8027042600b413a81e90e8235dc6ce82dc803300440538f750e0e3b5402440118022005c59f805d00d240440744011802e03bc04281a901ce01ac04c8011003202347894017803e060c035816f0022005a00fc17900990046042809904920d9c1188046800f007c0754003800e000c0548081000e000c00891bb0636300a008c029000600440548c16802300a401d8cd50006004400381a9081a021424483fb006602e46554033806e059c0198082807700fc01480030a3600440038427081a062c8f28cab007634dc1ef8601015e46746a54029800e00a401f85eb084e000c02a80a520fd00a600385eb084e000c054912d00e600f4047400781320044001840d00b6001c0c380911cce3e62003c00700de019402983bb005210940088f571bde3dc476387070e121f7c085878f0f361fa41c58fe90f861194249406f8006016c01d80ba80cb014c2128007007e004401483bb019e4084032818f0dfa1bec3c78d770f320e2c6bd87a71fd2119411a851f00ee153a02dc007042600440298007007e016c012810d1df2018202dc0991959014e04c8d4d13ee000a003c099000e306201ac21300f1004600880ab0005004601a8d050022001c3d08bea806b000c0038099006a010e2fe83df0a3617fc7358edb1a32089c73b8ede806b004400180431692001c20685410a7a00d40618239000610346bd8ed5154e01fc5f34043996a130400190d10022109c0448ce8806b0ff424440118132341a003c0a9000702140218003000e02b401a801100d6) (ReplayFast.packedGroup 4 0x1401940038142000a005c9ff0005001e0518003800e10341ef8b31003e000c01a8010800b006c010800301420014026809f00560122002cee70016000c00789a10b36188430f8619044e017c002400f8016166c30e86110c42187c30c80030832132c34d811500fa10b40358227013e26ec0c180e52356008c28085e708c614b4001842d008210c4024800f0776266400a400f80820e3c0188794801b2664016400b8006106400c800b00d6089c62589bb03061acc007800d07f60ff4882801700c5003600c800b00d6089c4dd800d0006060c625805900d61acc00e85ad00520cc4197864905920a12014c35305d60d5404e401d80d61acc0314019801601ac002c0031896028420c804f000a013200bc0f701360512005c0a30007002c001801e8017000c058801b0015000e01b8003000e10342fe80271b0e084c3a887450912471c0f64003800e02ac00380a9002e361c3a88745000600bc2e38007042607b429680428007089c00385c721a20064569801d000600a478f4035800e17ac4cc83df006a025c29685371ad2006201bc017006b02a4003400980120122018c6f10169001600380410062027c5b1804100923d1c1db8087223a40ec24b8067000a01ac1138e1880672924003402b9b0e08cc014cd9d0eb200d2002c2750056)) (q (ReplayFast.packedGroup 2 0x5c012821307b20e5c2968a3301f201b2000c00701f2001c0048001021a00442f5800c8003001c00480330082003c0138413007203fc00086fd0e8607b42968ed6800300cc0208413007200240308001008a0edc00a839700161594009400f84260022006c00f0019005e0078050802300b4007cf170082) (ReplayFast.packedGroup 0 0x7000a001c00080030099000600380330012010401c84130002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28605 : (runProg 6 (evenMask 217) (s28605,get4 s28605 0) p28605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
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
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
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
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h18 h21 h22 h24 h38 h47 h52 h70 h72 h82 h85 h88 h108 h111 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s28605 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3825,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z971 91),Z5223,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1899 101),Z6848,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u128 (R u116 Z2902 116) 128)⟩,⟨⟨(R u72 (R u70 Z287 70) 72),Z4184,(R u72 (R u70 Z287 70) 72),(R u72 (R u70 Z287 70) 72)⟩,⟨(R Z1355 u82 82),Z5512,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u108 Z2156 108),(R (R Z7197 u47 47) u111 111),(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z3155⟩,⟨⟨(R u91 Z548 91),Z4444,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1519,Z6174,Z1519,Z1519⟩,⟨Z2380,Z7476,Z2380,Z2380⟩,Z3357⟩,⟨⟨Z716,Z4704,Z716,Z716⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6558,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R (R u116 Z2698 116) u124 124),Z3614⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3866,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),Z5350,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22)⟩,⟨(R u37 Z1962 37),Z7044,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u72 (R u70 Z381 70) 72),Z4248,(R u72 (R u70 Z381 70) 72),(R u72 (R u70 Z381 70) 72)⟩,⟨(R u91 Z1383 91),Z5966,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2253 108),Z7269,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u128 Z3195 128)⟩,⟨⟨(R u108 Z604 108),Z4508,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1542,Z6234,Z1542,Z1542⟩,⟨(R u57 Z2493 57),Z7735,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3433⟩,⟨⟨(R Z773 u111 111),Z5059,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1773,Z6608,Z1773,Z1773⟩,Z2753,Z3661⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4060,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1193,(R Z5421 u22 22),Z1193,Z1193⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z7077 u47 47) u111 111),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u65 Z443 65),Z4307,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1401 27),(R (R Z6009 u47 47) u111 111),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2285 37),(R (R Z7357 u47 47) u111 111),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u128 Z3239 128)⟩,⟨⟨Z647,Z4572,Z647,Z647⟩,⟨(R u27 Z1565 27),Z6320,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2578 116),Z7773,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3488⟩,⟨⟨(R Z803 u8 8),(R (R Z5099 u22 22) u124 124),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6739,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,Z2803,Z3721⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4120,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1254,(R Z5453 u22 22),Z1254,Z1254⟩,⟨Z2112,Z7143,Z2112,Z2112⟩,Z3105⟩,⟨⟨Z499,(R Z4368 u22 22),Z499,Z499⟩,⟨Z1483,Z6112,Z1483,Z1483⟩,⟨Z2342,Z7442,Z2342,Z2342⟩,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨Z690,(R Z4640 u124 124),Z690,Z690⟩,⟨(R u24 Z1608 24),Z6512,(R u24 Z1608 24),(R u24 Z1608 24)⟩,Z2639,Z3551⟩,⟨⟨Z826,Z5148,Z826,Z826⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6776,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,Z2855,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3835,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z982 91),(R Z5315 u22 22),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1933 101),Z6857,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u57 Z2924 57)⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4200,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u27 Z1363 27),Z5594,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2160,Z7242,Z2160,Z2160⟩,Z3178⟩,⟨⟨Z567,(R Z4460 u124 124),Z567,Z567⟩,⟨Z1527,Z6198,Z1527,Z1527⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z7486,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,Z3385⟩,⟨⟨Z725,Z4720,Z725,Z725⟩,⟨Z1727,Z6572,Z1727,Z1727⟩,(R u37 Z2706 37),Z3619⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1143 u82 82) u85 85) u88 88),(R Z5360 u124 124),(R (R (R Z1143 u82 82) u85 85) u88 88),(R (R (R Z1143 u82 82) u85 85) u88 88)⟩,⟨(R u101 Z1985 101),Z7053,(R u101 Z1985 101),(R u101 Z1985 101)⟩,Z2946⟩,⟨⟨(R u72 (R u70 Z392 70) 72),Z4260,(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,⟨(R u91 Z1388 91),Z5986,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2260 108),Z7281,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u128 Z3199 128)⟩,⟨⟨(R u108 Z609 108),Z4524,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1546,Z6262,Z1546,Z1546⟩,⟨(R u121 Z2529 121),Z7742,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3443⟩,⟨⟨Z777,Z5075,Z777,Z777⟩,⟨Z1787,(R (R Z6612 u47 47) u111 111),Z1787,Z1787⟩,(R (R Z2778 u22 22) u38 38),Z3670⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4072,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z5432 u22 22),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u72 Z2047 72),Z7122,(R u72 Z2047 72),(R u72 Z2047 72)⟩,(R u121 Z2982 121)⟩,⟨⟨Z469,(R Z4320 u22 22),Z469,Z469⟩,⟨(R u91 Z1421 91),Z6018,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2307 101),Z7371,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u128 Z3292 128)⟩,⟨⟨(R Z669 u69 69),Z4588,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1572 27),(R (R Z6330 u47 47) u111 111),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2594,Z7785,Z2594,Z2594⟩,Z3495⟩,⟨⟨(R u72 Z808 72),Z5104,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1848,Z6745,Z1848,Z1848⟩,Z2811,Z3742⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4136,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5471 u22 22),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2135,(R (R Z7158 u47 47) u111 111),Z2135,Z2135⟩,(R u57 Z3112 57)⟩,⟨⟨Z507,Z4388,Z507,Z507⟩,⟨(R Z1498 u85 85),Z6134,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2351 u38 38),(R (R Z7448 u47 47) u111 111),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3319⟩,⟨⟨Z703,Z4656,Z703,Z703⟩,⟨(R Z1629 u64 64),(R (R Z6516 u47 47) u111 111),(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u116 Z2677 116),Z3570⟩,⟨⟨(R (R u18 (R Z904 u17 17) 18) u22 22),Z5163,(R (R u18 (R Z904 u17 17) 18) u22 22),(R (R u18 (R Z904 u17 17) 18) u22 22)⟩,⟨(R u37 Z1882 37),Z6785,(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z2862,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 (R u18 Z1000 18) 24),(R Z5326 u22 22),(R u24 (R u18 Z1000 18) 24),(R u24 (R u18 Z1000 18) 24)⟩,⟨(R u101 Z1937 101),(R (R Z6869 u47 47) u111 111),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z326 u5 5),Z4216,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u27 Z1372 27),(R Z5829 u124 124),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2170,Z7251,Z2170,Z2170⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z588 u44 44),Z4476,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1534,Z6210,Z1534,Z1534⟩,⟨(R u108 Z2472 108),Z7695,(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3403⟩,⟨⟨Z735,Z4905,Z735,Z735⟩,⟨(R Z1737 u38 38),(R (R Z6581 u47 47) u111 111),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u37 (R u21 Z2716 21) 37),Z3635⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3881,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z5371,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u101 Z1997 101),Z7062,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u1 Z411 1),Z4276,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1392 91),Z5993,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R u108 Z2270 108) u124 124),Z7297,(R (R u108 Z2270 108) u124 124),(R (R u108 Z2270 108) u124 124)⟩,Z3203⟩,⟨⟨Z618,Z4540,Z618,Z618⟩,⟨Z1551,Z6286,Z1551,Z1551⟩,⟨(R u18 Z2551 18),(R (R Z7754 u47 47) u111 111),(R u18 Z2551 18),(R u18 Z2551 18)⟩,Z3449⟩,⟨⟨Z783,Z5081,Z783,Z783⟩,⟨Z1814,(R (R Z6678 u47 47) u111 111),Z1814,Z1814⟩,Z2790,Z3694⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4088,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1208 24),(R Z5441 u22 22),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2058,Z7131,Z2058,Z2058⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z478,(R Z4336 u22 22),Z478,Z478⟩,⟨(R u91 Z1426 91),Z6023,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2322 101),Z7385,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u128 Z3299 128)⟩,⟨⟨Z674,Z4608,Z674,Z674⟩,⟨(R u91 Z1586 91),Z6338,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2618 u52 52),(R (R Z7803 u47 47) u111 111),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3521⟩,⟨⟨(R u72 Z812 72),Z5118,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u108 Z1853 108),Z6756,(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2825,Z3747⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4152,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1307,(R Z5488 u22 22),Z1307,Z1307⟩,⟨(R Z2141 u44 44),(R (R Z7165 u47 47) u111 111),(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u121 Z3136 121)⟩,⟨⟨Z511,Z4404,Z511,Z511⟩,⟨Z1503,(R (R Z6152 u47 47) u111 111),Z1503,Z1503⟩,⟨Z2367,Z7455,Z2367,Z2367⟩,Z3326⟩,⟨⟨Z707,Z4672,Z707,Z707⟩,⟨(R u128 Z1648 128),Z6536,(R u128 Z1648 128),(R u128 Z1648 128)⟩,(R u116 Z2685 116),Z3579⟩,⟨⟨Z936,Z5177,Z936,Z936⟩,⟨(R u101 Z1889 101),(R (R Z6834 u47 47) u111 111),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R (R Z2880 u52 52) u64 64),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 Z1035 116),Z5342,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 (R u70 Z1941 70) 101),(R (R Z6876 u47 47) u111 111),(R u101 (R u70 Z1941 70) 101),(R u101 (R u70 Z1941 70) 101)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u72 Z334 72),Z4232,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1379 91),Z5960,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2205 108),(R (R Z7260 u47 47) u111 111),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u128 Z3188 128)⟩,⟨⟨Z593,Z4492,Z593,Z593⟩,⟨Z1538,Z6222,Z1538,Z1538⟩,⟨(R u128 Z2477 128),(R (R Z7718 u47 47) u111 111),(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3417⟩,⟨⟨(R Z748 u47 47),(R Z4952 u22 22),(R Z748 u47 47),(R Z748 u47 47)⟩,⟨Z1762,Z6590,Z1762,Z1762⟩,(R u101 Z2732 101),Z3642⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3885,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u24 Z1158 24),(R Z5416 u124 124),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2016,Z7071,Z2016,Z2016⟩,(R u57 Z2954 57)⟩,⟨⟨Z429,Z4292,Z429,Z429⟩,⟨(R u27 Z1397 27),Z6000,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R u108 Z2275 108) u124 124),Z7343,(R (R u108 Z2275 108) u124 124),(R (R u108 Z2275 108) u124 124)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z630,Z4556,Z630,Z630⟩,⟨(R u27 Z1558 27),Z6312,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u18 Z2561 18),(R (R Z7761 u47 47) u111 111),(R u18 Z2561 18),(R u18 Z2561 18)⟩,Z3470⟩,⟨⟨Z790,(R Z5090 u22 22),Z790,Z790⟩,⟨Z1819,Z6731,Z1819,Z1819⟩,Z2798,Z3715⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4104,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 (R Z1223 u22 22) 24),(R Z5448 u22 22),(R u24 (R Z1223 u22 22) 24),(R u24 (R Z1223 u22 22) 24)⟩,⟨(R u57 Z2080 57),Z7137,(R u57 Z2080 57),(R u57 Z2080 57)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z485,(R Z4352 u22 22),Z485,Z485⟩,⟨(R u21 Z1455 21),Z6108,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2332,Z7434,Z2332,Z2332⟩,(R u128 Z3306 128)⟩,⟨⟨Z681,Z4624,Z681,Z681⟩,⟨(R u91 Z1596 91),Z6494,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2626 116),Z7815,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3545⟩,⟨⟨(R u72 Z820 72),Z5131,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6762,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,Z2839,Z3760⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4168,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1330,(R (R Z5506 u22 22) u124 124),Z1330,Z1330⟩,⟨Z2148,Z7182,Z2148,Z2148⟩,(R u121 Z3143 121)⟩,⟨⟨(R u27 Z528 27),Z4424,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1510,Z6163,Z1510,Z1510⟩,⟨Z2376,Z7462,Z2376,Z2376⟩,Z3341⟩,⟨⟨(R u70 Z712 70),Z4688,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6546,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R (R u116 Z2694 116) u124 124),Z3599⟩,⟨⟨(R u27 Z956 27),(R Z5193 u22 22),(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R u101 Z1894 101),Z6842,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u116 Z2891 116),Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3828,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z977 91),Z5231,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1901 101),(R (R Z6851 u47 47) u111 111),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2915 57)⟩,⟨⟨(R u70 (R Z298 u69 69) 70),Z4188,(R u70 (R Z298 u69 69) 70),(R u70 (R Z298 u69 69) 70)⟩,⟨Z1356,Z5521,Z1356,Z1356⟩,⟨(R u108 Z2157 108),Z7199,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3158⟩,⟨⟨(R u91 Z557 91),Z4448,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1522 u22 22),Z6190,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2381,Z7477,Z2381,Z2381⟩,Z3359⟩,⟨⟨(R u70 Z717 70),Z4708,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6562,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R (R u116 Z2699 116) u124 124),Z3615⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z5351,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u37 Z1970 37),Z7047,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u72 (R u70 Z383 70) 72),Z4252,(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,⟨(R u91 Z1384 91),Z5968,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2254 108),Z7270,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u128 Z3196 128)⟩,⟨⟨Z605,Z4512,Z605,Z605⟩,⟨Z1543,Z6250,Z1543,Z1543⟩,⟨(R u121 Z2516 121),(R (R Z7736 u47 47) u111 111),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3434⟩,⟨⟨(R Z774 u111 111),Z5071,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1775,(R (R Z6609 u47 47) u111 111),Z1775,Z1775⟩,Z2764,Z3663⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4063 u22 22),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1194,(R Z5422 u22 22),Z1194,Z1194⟩,⟨(R (R Z2034 u8 8) u38 38),Z7079,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u121 Z2979 121)⟩,⟨⟨Z459,Z4308,Z459,Z459⟩,⟨(R u27 Z1402 27),(R (R Z6010 u47 47) u111 111),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2294 37),Z7359,(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u128 Z3241 128)⟩,⟨⟨(R Z665 u69 69),Z4576,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1566 27),Z6325,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2579 116),Z7774,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3489⟩,⟨⟨(R u72 Z805 72),(R Z5100 u22 22),(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6740,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,Z2804,Z3722⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4124,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5454 u22 22),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2117,Z7146,Z2117,Z2117⟩,(R u57 Z3106 57)⟩,⟨⟨Z501,Z4372,Z501,Z501⟩,⟨(R Z1494 u85 85),Z6126,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2345,Z7444,Z2345,Z2345⟩,(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨Z698,Z4644,Z698,Z698⟩,⟨(R u24 Z1614 24),(R (R Z6513 u47 47) u111 111),(R u24 Z1614 24),(R u24 Z1614 24)⟩,Z2646,Z3564⟩,⟨⟨(R u65 Z872 65),Z5150,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u37 Z1878 37),Z6777,(R u37 Z1878 37),(R u37 Z1878 37)⟩,Z2856,Z3786⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3837,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨Z985,(R Z5316 u22 22),Z985,Z985⟩,⟨(R u101 Z1934 101),(R (R Z6858 u47 47) u111 111),(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u57 Z2926 57)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4204,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u27 Z1364 27),Z5602,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2161,(R (R Z7243 u47 47) u111 111),Z2161,Z2161⟩,(R Z3179 u64 64)⟩,⟨⟨Z570,Z4464,Z570,Z570⟩,⟨Z1528,Z6202,Z1528,Z1528⟩,⟨(R (R Z2457 u44 44) u47 47),Z7688,(R (R Z2457 u44 44) u47 47),(R (R Z2457 u44 44) u47 47)⟩,Z3386⟩,⟨⟨Z726,(R Z4724 u124 124),Z726,Z726⟩,⟨(R Z1734 u38 38),Z6577,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u37 Z2708 37),Z3620⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3876,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1148,Z5361,Z1148,Z1148⟩,⟨(R u101 Z1987 101),Z7057,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u72 (R u70 Z394 70) 72),Z4264,(R u72 (R u70 Z394 70) 72),(R u72 (R u70 Z394 70) 72)⟩,⟨(R u91 Z1389 91),Z5989,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2262 108),(R (R Z7284 u47 47) u111 111),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u128 Z3200 128)⟩,⟨⟨(R u108 Z610 108),Z4528,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1548,Z6264,Z1548,Z1548⟩,⟨Z2537,(R (R Z7743 u47 47) u111 111),Z2537,Z2537⟩,Z3445⟩,⟨⟨Z778,Z5076,Z778,Z778⟩,⟨Z1788,Z6618,Z1788,Z1788⟩,(R (R Z2779 u22 22) u38 38),Z3689⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4076,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z5434 u22 22),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u72 Z2055 72),(R (R Z7123 u47 47) u111 111),(R u72 Z2055 72),(R u72 Z2055 72)⟩,(R Z2998 u124 124)⟩,⟨⟨Z471,(R Z4324 u22 22),Z471,Z471⟩,⟨(R u91 Z1422 91),Z6020,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2310 101),(R (R Z7372 u47 47) u111 111),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u128 Z3293 128)⟩,⟨⟨(R Z670 u69 69),Z4596,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1580 91),(R (R Z6331 u47 47) u111 111),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2606,(R (R Z7788 u47 47) u111 111),Z2606,Z2606⟩,Z3496⟩,⟨⟨Z809,Z5106,Z809,Z809⟩,⟨(R u108 Z1849 108),Z6746,(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2813,Z3743⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4140,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5474 u22 22),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2137,Z7160,Z2137,Z2137⟩,(R u57 Z3117 57)⟩,⟨⟨Z508,Z4392,Z508,Z508⟩,⟨(R Z1499 u85 85),Z6136,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2353 u38 38),Z7450,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3321⟩,⟨⟨Z704,Z4660,Z704,Z704⟩,⟨(R u128 Z1636 128),Z6522,(R u128 Z1636 128),(R u128 Z1636 128)⟩,(R u116 Z2679 116),Z3572⟩,⟨⟨(R (R u18 (R Z905 u17 17) 18) u22 22),Z5170,(R (R u18 (R Z905 u17 17) 18) u22 22),(R (R u18 (R Z905 u17 17) 18) u22 22)⟩,⟨(R u37 Z1883 37),(R (R Z6788 u47 47) u111 111),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u24 Z2863 24),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3858,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 (R u18 Z1001 18) 24),Z5327,(R u24 (R u18 Z1001 18) 24),(R u24 (R u18 Z1001 18) 24)⟩,⟨(R u101 (R u70 Z1938 70) 101),Z6871,(R u101 (R u70 Z1938 70) 101),(R u101 (R u70 Z1938 70) 101)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u72 Z331 72),Z4220,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u27 Z1374 27),Z5923,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R (R Z2193 u44 44) u47 47),(R (R Z7252 u47 47) u111 111),(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,(R Z3184 u64 64)⟩,⟨⟨(R Z589 u44 44),Z4480,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1535,Z6211,Z1535,Z1535⟩,⟨(R u128 (R u108 Z2473 108) 128),Z7699,(R u128 (R u108 Z2473 108) 128),(R u128 (R u108 Z2473 108) 128)⟩,Z3408⟩,⟨⟨Z738,(R Z4937 u22 22),Z738,Z738⟩,⟨Z1759,(R (R Z6582 u47 47) u111 111),Z1759,Z1759⟩,(R u37 (R u21 Z2719 21) 37),Z3637⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z5372,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u101 Z2000 101),(R (R Z7063 u47 47) u111 111),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u1 Z415 1),Z4280,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u91 Z1393 91),Z5994,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R u108 Z2272 108) u124 124),Z7299,(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,Z3204⟩,⟨⟨Z621,(R Z4544 u124 124),Z621,Z621⟩,⟨Z1552,Z6288,Z1552,Z1552⟩,⟨Z2558,Z7756,Z2558,Z2558⟩,Z3460⟩,⟨⟨Z784,(R Z5085 u124 124),Z784,Z784⟩,⟨Z1815,(R (R Z6680 u47 47) u111 111),Z1815,Z1815⟩,Z2792,Z3696⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4092,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1210 24),(R Z5443 u22 22),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u57 Z2067 57),(R (R Z7132 u47 47) u111 111),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z480,(R Z4340 u22 22),Z480,Z480⟩,⟨(R u91 Z1428 91),Z6102,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2325 u111 111),Z7386,(R Z2325 u111 111),(R Z2325 u111 111)⟩,(R u128 Z3300 128)⟩,⟨⟨Z675,(R Z4612 u124 124),Z675,Z675⟩,⟨(R u91 Z1590 91),Z6339,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2619 u52 52),Z7805,(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3522⟩,⟨⟨(R u72 Z814 72),Z5123,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u116 Z1854 116),Z6758,(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z2827,Z3749⟩⟩,⟨⟨⟨Z182,Z4156,Z182,Z182⟩,⟨(R u18 Z1318 18),(R Z5492 u22 22),(R u18 Z1318 18),(R u18 Z1318 18)⟩,⟨(R Z2143 u44 44),Z7170,(R Z2143 u44 44),(R Z2143 u44 44)⟩,(R u121 Z3137 121)⟩,⟨⟨Z512,Z4408,Z512,Z512⟩,⟨Z1504,Z6158,Z1504,Z1504⟩,⟨Z2368,(R (R Z7456 u47 47) u111 111),Z2368,Z2368⟩,Z3327⟩,⟨⟨(R u70 Z708 70),Z4676,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u128 Z1651 128),Z6538,(R u128 Z1651 128),(R u128 Z1651 128)⟩,(R u116 Z2686 116),Z3589⟩,⟨⟨(R u27 Z941 27),Z5181,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1890 101),Z6837,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u116 Z2886 116),Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3862,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1036 u82 82) u88 88),Z5345,(R (R Z1036 u82 82) u88 88),(R (R Z1036 u82 82) u88 88)⟩,⟨Z1958,Z6881,Z1958,Z1958⟩,(R u121 Z2936 121)⟩,⟨⟨(R u72 Z335 72),Z4236,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u91 Z1380 91),Z5962,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2222 u111 111),Z7262,(R Z2222 u111 111),(R Z2222 u111 111)⟩,Z3192⟩,⟨⟨(R u108 Z595 108),Z4496,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1539,Z6224,Z1539,Z1539⟩,⟨(R u128 (R u108 Z2478 108) 128),(R (R Z7724 u47 47) u111 111),(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩,Z3418⟩,⟨⟨Z764,(R Z4954 u22 22),Z764,Z764⟩,⟨Z1763,Z6594,Z1763,Z1763⟩,(R u101 Z2734 101),Z3645⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4052,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 Z1160 21),Z5417,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2019,Z7072,Z2019,Z2019⟩,(R u57 Z2955 57)⟩,⟨⟨(R u65 Z434 65),Z4296,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1398 27),Z6005,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2276,Z7353,Z2276,Z2276⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z640 u5 5),Z4560,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1559 27),Z6313,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2562 u52 52),Z7766,(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3471⟩,⟨⟨Z793,(R Z5091 u22 22),Z793,Z793⟩,⟨Z1822,Z6732,Z1822,Z1822⟩,Z2800,Z3716⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4108,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 (R (R Z1224 u8 8) u22 22) 24),(R Z5450 u22 22),(R u24 (R (R Z1224 u8 8) u22 22) 24),(R u24 (R (R Z1224 u8 8) u22 22) 24)⟩,⟨(R u121 Z2093 121),Z7139,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨Z488,(R Z4356 u22 22),Z488,Z488⟩,⟨(R u21 Z1461 21),Z6109,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2333,Z7435,Z2333,Z2333⟩,(R u128 Z3310 128)⟩,⟨⟨Z683,Z4628,Z683,Z683⟩,⟨(R u91 Z1597 91),Z6496,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2627 116),(R (R Z7834 u47 47) u111 111),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3546⟩,⟨⟨(R u72 Z821 72),Z5134,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u108 Z1859 108),Z6768,(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2841,Z3762⟩⟩,⟨⟨⟨Z191,Z4172,Z191,Z191⟩,⟨Z1345,(R (R Z5507 u22 22) u124 124),Z1345,Z1345⟩,⟨Z2150,(R (R Z7183 u47 47) u111 111),Z2150,Z2150⟩,(R u121 Z3144 121)⟩,⟨⟨(R u27 Z529 27),Z4428,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨Z1512,Z6169,Z1512,Z1512⟩,⟨Z2377,(R (R Z7463 u47 47) u111 111),Z2377,Z2377⟩,Z3351⟩,⟨⟨Z713,Z4692,Z713,Z713⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6549 u47 47) u111 111),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R (R u116 Z2695 116) u124 124),Z3602⟩,⟨⟨(R u91 Z964 91),Z5195,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1895 101),(R (R Z6843 u47 47) u111 111),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u128 (R u116 Z2896 116) 128),Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3829,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z979 91),(R Z5313 u22 22),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6853,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u57 Z2917 57)⟩,⟨⟨Z300,Z4192,Z300,Z300⟩,⟨(R Z1357 u82 82),Z5553,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R u108 Z2158 108),Z7200,(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3166⟩,⟨⟨Z560,Z4452,Z560,Z560⟩,⟨(R Z1524 u22 22),Z6194,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2435,(R (R Z7480 u47 47) u111 111),Z2435,Z2435⟩,Z3382⟩,⟨⟨Z720,(R Z4712 u124 124),Z720,Z720⟩,⟨Z1712,Z6564,Z1712,Z1712⟩,Z2700,Z3616⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3873,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),Z5352,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22)⟩,⟨(R u37 Z1971 37),(R (R Z7048 u47 47) u111 111),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u72 Z386 72),(R Z4255 u22 22),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u91 Z1385 91),Z5970,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2256 108),(R (R Z7278 u47 47) u111 111),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u128 Z3197 128)⟩,⟨⟨(R u108 Z606 108),Z4516,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1544,Z6254,Z1544,Z1544⟩,⟨(R u121 Z2519 121),Z7738,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3437⟩,⟨⟨(R Z775 u111 111),(R Z5073 u22 22),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1784,(R (R Z6610 u47 47) u111 111),Z1784,Z1784⟩,(R (R Z2776 u22 22) u38 38),Z3665⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4064 u22 22),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z5427 u22 22),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R (R Z2035 u8 8) u38 38),Z7080,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z2980 121)⟩,⟨⟨Z462,Z4312,Z462,Z462⟩,⟨(R u27 Z1403 27),(R (R Z6011 u47 47) u111 111),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2296 37),Z7360,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u128 Z3246 128)⟩,⟨⟨(R Z666 u69 69),(R Z4580 u124 124),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1570 27),Z6326,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2581 116),(R (R Z7782 u47 47) u111 111),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3491⟩,⟨⟨Z806,(R Z5101 u22 22),Z806,Z806⟩,⟨(R u108 Z1846 108),Z6742,(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2805,Z3739⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4128,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5457 u22 22),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2122,(R (R Z7147 u47 47) u111 111),Z2122,Z2122⟩,(R u57 Z3110 57)⟩,⟨⟨Z504,Z4380,Z504,Z504⟩,⟨(R Z1495 u85 85),Z6130,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2348,Z7445,Z2348,Z2348⟩,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨(R u70 Z699 70),Z4648,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨(R u24 Z1617 24),(R (R Z6514 u47 47) u111 111),(R u24 Z1617 24),(R u24 Z1617 24)⟩,(R u116 Z2674 116),Z3566⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z5155,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R u37 Z1879 37),Z6783,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2858,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3840,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z989,(R Z5320 u22 22),Z989,Z989⟩,⟨(R u101 (R u70 Z1935 70) 101),Z6860,(R u101 (R u70 Z1935 70) 101),(R u101 (R u70 Z1935 70) 101)⟩,(R u57 Z2929 57)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4208,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u27 Z1365 27),Z5770,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2162,Z7248,Z2162,Z2162⟩,(R Z3180 u64 64)⟩,⟨⟨Z576,Z4468,Z576,Z576⟩,⟨Z1529,Z6204,Z1529,Z1529⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),Z7691,(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩,Z3388⟩,⟨⟨Z727,(R Z4728 u124 124),Z727,Z727⟩,⟨(R Z1735 u38 38),Z6578,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u37 (R u21 Z2710 21) 37),Z3632⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 (R u21 Z1149 21) 24),Z5362,(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R u101 Z1988 101),Z7058,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u57 Z2948 57)⟩,⟨⟨(R (R u72 Z404 72) u88 88),Z4268,(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨(R u91 Z1390 91),Z5990,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2264 108),(R (R Z7285 u47 47) u111 111),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3201⟩,⟨⟨(R u108 Z611 108),Z4532,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1549,Z6270,Z1549,Z1549⟩,⟨Z2541,Z7745,Z2541,Z2541⟩,Z3446⟩,⟨⟨Z780,Z5077,Z780,Z780⟩,⟨Z1812,Z6622,Z1812,Z1812⟩,Z2781,Z3690⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4080,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1199 u88 88),(R Z5436 u22 22),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u72 Z2056 72),Z7126,(R u72 Z2056 72),(R u72 Z2056 72)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z472,(R Z4328 u22 22),Z472,Z472⟩,⟨(R u91 Z1423 91),Z6021,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2311 101),Z7375,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u128 Z3294 128)⟩,⟨⟨Z671,Z4600,Z671,Z671⟩,⟨(R u91 Z1584 91),(R (R Z6332 u47 47) u111 111),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2615 u52 52),(R (R Z7789 u47 47) u111 111),(R Z2615 u52 52),(R Z2615 u52 52)⟩,Z3517⟩,⟨⟨Z810,Z5108,Z810,Z810⟩,⟨(R u116 Z1850 116),Z6753,(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z2815,Z3745⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4144,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5475 u22 22),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2138 u44 44),Z7161,(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u57 Z3118 57)⟩,⟨⟨Z509,Z4396,Z509,Z509⟩,⟨Z1500,Z6138,Z1500,Z1500⟩,⟨(R Z2354 u38 38),Z7451,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3323⟩,⟨⟨(R u70 Z705 70),(R Z4664 u124 124),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R u128 Z1642 128),Z6526,(R u128 Z1642 128),(R u128 Z1642 128)⟩,(R u116 Z2680 116),Z3574⟩,⟨⟨(R (R u18 (R Z906 u17 17) 18) u22 22),Z5174,(R (R u18 (R Z906 u17 17) 18) u22 22),(R (R u18 (R Z906 u17 17) 18) u22 22)⟩,⟨(R u37 Z1885 37),Z6829,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u24 Z2869 24),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3859,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1006 24),Z5340,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u101 Z1939 101),Z6872,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u72 Z332 72),Z4224,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u27 Z1377 27),Z5943,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2194 u44 44),Z7254,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u128 Z3186 128)⟩,⟨⟨(R Z590 u44 44),Z4484,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1536,(R (R Z6214 u47 47) u111 111),Z1536,Z1536⟩,⟨(R u108 Z2474 108),(R (R Z7700 u47 47) u111 111),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3413⟩,⟨⟨Z745,Z4939,Z745,Z745⟩,⟨Z1760,(R (R Z6583 u47 47) u111 111),Z1760,Z1760⟩,(R u37 (R u21 Z2720 21) 37),Z3639⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3883,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1154 24),(R Z5400 u124 124),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z2009 u111 111),Z7065,(R Z2009 u111 111),(R Z2009 u111 111)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u1 Z417 1),Z4284,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1395 27),Z5996,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R u108 Z2273 108) u124 124),(R (R Z7302 u47 47) u111 111),(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,Z3209⟩,⟨⟨Z624,Z4548,Z624,Z624⟩,⟨Z1553,Z6306,Z1553,Z1553⟩,⟨(R u18 Z2559 18),Z7757,(R u18 Z2559 18),(R u18 Z2559 18)⟩,Z3465⟩,⟨⟨Z787,Z5086,Z787,Z787⟩,⟨Z1817,(R (R Z6681 u47 47) u111 111),Z1817,Z1817⟩,Z2794,Z3708⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4096,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1219 24),(R Z5444 u22 22),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u57 Z2070 57),Z7134,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z481,(R Z4344 u22 22),Z481,Z481⟩,⟨(R Z1446 u124 124),Z6104,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨Z2329,(R (R Z7389 u47 47) u111 111),Z2329,Z2329⟩,(R u128 Z3304 128)⟩,⟨⟨Z677,Z4616,Z677,Z677⟩,⟨(R u91 Z1591 91),Z6340,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2621 116),(R (R Z7809 u47 47) u111 111),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3524⟩,⟨⟨(R u72 Z817 72),Z5127,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R u108 Z1855 108),(R (R Z6759 u47 47) u111 111),(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z2829,Z3756⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4160,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u18 Z1324 18),(R (R Z5496 u22 22) u124 124),(R u18 Z1324 18),(R u18 Z1324 18)⟩,⟨(R u108 Z2144 108),Z7178,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u27 Z518 27),(R Z4412 u124 124),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1506,Z6160,Z1506,Z1506⟩,⟨Z2371,Z7458,Z2371,Z2371⟩,Z3337⟩,⟨⟨Z710,Z4680,Z710,Z710⟩,⟨(R Z1653 u88 88),Z6540,(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u116 Z2689 116),Z3595⟩,⟨⟨(R u27 Z945 27),(R Z5190 u124 124),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1891 101),Z6839,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u128 Z2887 128),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3863,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1057 21),Z5348,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u37 Z1959 37),Z7037,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z352 u69 69),Z4240,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u91 Z1381 91),Z5963,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2250 108),Z7266,(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3193⟩,⟨⟨(R u108 Z598 108),Z4500,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1540,Z6226,Z1540,Z1540⟩,⟨(R u128 (R u108 Z2480 108) 128),(R (R Z7725 u47 47) u111 111),(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩,Z3420⟩,⟨⟨Z771,(R Z4955 u22 22),Z771,Z771⟩,⟨Z1765,Z6596,Z1765,Z1765⟩,(R u101 Z2738 101),Z3651⟩⟩,⟨⟨⟨Z88,Z4056,Z88,Z88⟩,⟨(R u21 Z1162 21),(R Z5418 u22 22),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2028,Z7073,Z2028,Z2028⟩,(R u57 Z2956 57)⟩,⟨⟨(R u65 Z437 65),Z4300,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1399 27),Z6006,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2281 37),Z7354,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R Z642 u5 5),Z4564,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1560 27),Z6314,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2568 116),Z7770,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3472⟩,⟨⟨Z796,(R Z5093 u22 22),Z796,Z796⟩,⟨Z1825,Z6737,Z1825,Z1825⟩,Z2801,Z3718⟩⟩,⟨⟨⟨Z141,(R Z4112 u124 124),Z141,Z141⟩,⟨(R u24 (R (R Z1225 u8 8) u22 22) 24),(R (R Z5451 u22 22) u124 124),(R u24 (R (R Z1225 u8 8) u22 22) 24),(R u24 (R (R Z1225 u8 8) u22 22) 24)⟩,⟨(R u121 Z2096 121),(R (R Z7140 u47 47) u111 111),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z497,(R (R Z4360 u22 22) u124 124),Z497,Z497⟩,⟨(R u21 Z1467 21),Z6110,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2335,Z7438,Z2335,Z2335⟩,(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨Z684,Z4632,Z684,Z684⟩,⟨(R u91 Z1598 91),Z6498,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2630 116),(R (R Z7835 u47 47) u111 111),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3547⟩,⟨⟨Z822,Z5136,Z822,Z822⟩,⟨(R u116 Z1860 116),Z6769,(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z2850,Z3763⟩⟩,⟨⟨⟨(R u72 (R u70 Z284 70) 72),Z4176,(R u72 (R u70 Z284 70) 72),(R u72 (R u70 Z284 70) 72)⟩,⟨Z1352,(R Z5508 u22 22),Z1352,Z1352⟩,⟨(R u108 Z2154 108),Z7185,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u27 Z531 27),Z4432,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1513,Z6170,Z1513,Z1513⟩,⟨Z2378,Z7465,Z2378,Z2378⟩,Z3352⟩,⟨⟨(R u70 Z714 70),Z4696,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6550 u47 47) u111 111),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u116 Z2696 116),Z3603⟩,⟨⟨(R u91 Z967 91),(R Z5208 u22 22),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1896 101),Z6845,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u116 Z2897 116),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3830,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z980 91),(R Z5314 u22 22),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1932 101),Z6854,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u57 Z2923 57)⟩,⟨⟨Z317,(R Z4196 u22 22),Z317,Z317⟩,⟨(R Z1358 u82 82),Z5568,(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R u108 Z2159 108),Z7239,(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3177⟩,⟨⟨Z565,Z4456,Z565,Z565⟩,⟨(R Z1526 u22 22),Z6196,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2450,(R (R Z7481 u47 47) u111 111),Z2450,Z2450⟩,Z3384⟩,⟨⟨Z724,Z4716,Z724,Z724⟩,⟨Z1726,Z6570,Z1726,Z1726⟩,(R u37 Z2703 37),Z3618⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3874,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u70 Z1141 70),Z5356,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u37 Z1974 37),Z7050,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u72 (R u70 Z390 70) 72),(R Z4256 u22 22),(R u72 (R u70 Z390 70) 72),(R u72 (R u70 Z390 70) 72)⟩,⟨(R u91 Z1387 91),Z5972,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2258 108),Z7280,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u128 Z3198 128)⟩,⟨⟨(R u108 Z607 108),Z4520,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1545,Z6258,Z1545,Z1545⟩,⟨(R u121 Z2523 121),Z7739,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3441⟩,⟨⟨(R Z776 u111 111),Z5074,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1786,(R (R Z6611 u47 47) u111 111),Z1786,Z1786⟩,(R (R Z2777 u22 22) u38 38),Z3668⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4068,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z5431 u22 22),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R (R Z2037 u8 8) u38 38),Z7118,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u121 Z2981 121)⟩,⟨⟨Z465,(R Z4316 u22 22),Z465,Z465⟩,⟨(R u27 Z1404 27),(R (R Z6012 u47 47) u111 111),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2299 u47 47),(R (R Z7365 u47 47) u111 111),(R Z2299 u47 47),(R Z2299 u47 47)⟩,(R Z3263 u111 111)⟩,⟨⟨(R Z668 u69 69),Z4584,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1571 27),(R (R Z6329 u47 47) u111 111),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2592 u82 82),Z7784,(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3493⟩,⟨⟨Z807,Z5102,Z807,Z807⟩,⟨(R u116 Z1847 116),(R (R Z6743 u47 47) u111 111),(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z2806,Z3741⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4132 u22 22),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5462 u22 22),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2134,Z7150,Z2134,Z2134⟩,(R u57 Z3111 57)⟩,⟨⟨Z506,Z4384,Z506,Z506⟩,⟨Z1496,Z6131,Z1496,Z1496⟩,⟨(R Z2350 u38 38),Z7447,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3317⟩,⟨⟨(R u70 Z702 70),Z4652,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u24 Z1620 24),(R (R Z6515 u47 47) u111 111),(R u24 Z1620 24),(R u24 Z1620 24)⟩,(R u116 Z2676 116),Z3569⟩,⟨⟨(R u18 Z898 18),Z5158,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u37 Z1880 37),Z6784,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2859,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3841,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 (R u18 Z990 18) 24),(R Z5321 u22 22),(R u24 (R u18 Z990 18) 24),(R u24 (R u18 Z990 18) 24)⟩,⟨(R u101 Z1936 101),Z6861,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u121 Z2930 121)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4212,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u27 Z1371 27),Z5779,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2168,Z7249,Z2168,Z2168⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z587 u44 44),Z4472,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1531,Z6209,Z1531,Z1531⟩,⟨(R (R Z2461 u44 44) u64 64),(R (R Z7692 u47 47) u111 111),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,Z3390⟩,⟨⟨Z729,Z4732,Z729,Z729⟩,⟨Z1736,Z6580,Z1736,Z1736⟩,(R u37 Z2714 37),Z3633⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3880,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u24 (R u21 Z1150 21) 24),(R Z5370 u124 124),(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R u101 Z1996 101),Z7059,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 Z2949 57)⟩,⟨⟨Z406,Z4272,Z406,Z406⟩,⟨(R u91 Z1391 91),Z5992,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2267 108),Z7290,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3202⟩,⟨⟨Z612,Z4536,Z612,Z612⟩,⟨Z1550,Z6282,Z1550,Z1550⟩,⟨(R u18 Z2548 18),Z7746,(R u18 Z2548 18),(R u18 Z2548 18)⟩,Z3447⟩,⟨⟨Z781,Z5078,Z781,Z781⟩,⟨Z1813,(R (R Z6653 u47 47) u111 111),Z1813,Z1813⟩,Z2788,Z3691⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4084,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1206 24),(R Z5439 u22 22),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u72 Z2057 72),Z7129,(R u72 Z2057 72),(R u72 Z2057 72)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z475,(R Z4332 u22 22),Z475,Z475⟩,⟨(R u91 Z1425 91),Z6022,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2320 101),(R (R Z7383 u47 47) u111 111),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u128 Z3298 128)⟩,⟨⟨Z672,Z4604,Z672,Z672⟩,⟨(R u91 Z1585 91),Z6337,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2616 u52 52),Z7794,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3519⟩,⟨⟨(R u72 Z811 72),Z5111,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6754,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,Z2824,Z3746⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4148,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5479 u22 22),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2140 u44 44),(R (R Z7164 u47 47) u111 111),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u121 Z3132 121)⟩,⟨⟨Z510,Z4400,Z510,Z510⟩,⟨Z1501,Z6146,Z1501,Z1501⟩,⟨(R Z2355 u38 38),Z7453,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3325⟩,⟨⟨(R u70 Z706 70),Z4668,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u128 Z1645 128),Z6534,(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u116 Z2683 116),Z3575⟩,⟨⟨(R (R u18 (R Z908 u17 17) 18) u22 22),(R Z5175 u124 124),(R (R u18 (R Z908 u17 17) 18) u22 22),(R (R u18 (R Z908 u17 17) 18) u22 22)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6833,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u24 Z2875 24),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3860,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 Z1025 116),Z5341,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 (R u70 Z1940 70) 101),(R (R Z6875 u47 47) u111 111),(R u101 (R u70 Z1940 70) 101),(R u101 (R u70 Z1940 70) 101)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u72 Z333 72),Z4228,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u91 Z1378 91),Z5958,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2198 108),Z7259,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u128 Z3187 128)⟩,⟨⟨(R Z591 u44 44),Z4488,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1537,(R (R Z6216 u47 47) u111 111),Z1537,Z1537⟩,⟨(R u128 Z2475 128),(R (R Z7707 u47 47) u111 111),(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3415⟩,⟨⟨(R Z747 u47 47),Z4945,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1761,(R (R Z6584 u47 47) u111 111),Z1761,Z1761⟩,(R u101 Z2729 101),Z3641⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3884,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u24 Z1157 24),(R Z5415 u124 124),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z2011,Z7066,Z2011,Z2011⟩,(R u57 Z2953 57)⟩,⟨⟨(R u1 Z424 1),Z4288,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u27 Z1396 27),Z5998,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R u108 Z2274 108) u124 124),Z7304,(R (R u108 Z2274 108) u124 124),(R (R u108 Z2274 108) u124 124)⟩,Z3211⟩,⟨⟨Z628,Z4552,Z628,Z628⟩,⟨(R u27 Z1554 27),Z6310,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u18 Z2560 18),(R (R Z7760 u47 47) u111 111),(R u18 Z2560 18),(R u18 Z2560 18)⟩,Z3469⟩,⟨⟨Z789,(R Z5089 u22 22),Z789,Z789⟩,⟨Z1818,(R (R Z6684 u47 47) u111 111),Z1818,Z1818⟩,Z2797,Z3713⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4100,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),(R Z5445 u22 22),(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨(R u57 Z2074 57),Z7135,(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z484,(R Z4348 u22 22),Z484,Z484⟩,⟨Z1447,Z6106,Z1447,Z1447⟩,⟨Z2330,(R (R Z7390 u47 47) u111 111),Z2330,Z2330⟩,(R u128 Z3305 128)⟩,⟨⟨Z678,Z4620,Z678,Z678⟩,⟨(R u91 Z1592 91),Z6342,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2623 116),(R (R Z7810 u47 47) u111 111),(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3525⟩,⟨⟨(R u72 Z818 72),Z5128,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R u116 Z1856 116),Z6761,(R u116 Z1856 116),(R u116 Z1856 116)⟩,Z2830,Z3758⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4164,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u18 Z1325 18),(R Z5497 u22 22),(R u18 Z1325 18),(R u18 Z1325 18)⟩,⟨(R u108 Z2145 108),Z7180,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u27 Z522 27),Z4416,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1507,Z6162,Z1507,Z1507⟩,⟨Z2374,Z7459,Z2374,Z2374⟩,Z3339⟩,⟨⟨(R u70 Z711 70),(R Z4684 u124 124),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1659,Z6545,Z1659,Z1659⟩,(R u116 Z2692 116),Z3596⟩,⟨⟨(R u27 Z954 27),Z5192,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1892 101),Z6840,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u128 (R u116 Z2890 116) 128),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3864,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R Z5349 u124 124),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22)⟩,⟨(R u37 Z1961 37),Z7038,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u72 (R u70 Z380 70) 72),(R Z4244 u124 124),(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨(R u91 Z1382 91),Z5964,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2251 108),(R (R Z7267 u47 47) u111 111),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3194⟩,⟨⟨(R u108 Z600 108),(R Z4504 u124 124),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1541,Z6228,Z1541,Z1541⟩,⟨(R u57 Z2490 57),Z7733,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3432⟩,⟨⟨(R Z772 u111 111),(R Z4988 u124 124),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1771,Z6606,Z1771,Z1771⟩,(R u101 Z2740 101),Z3656⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4059,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1164 21),(R Z5420 u22 22),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2032 u38 38),Z7076,(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u65 Z441 65),(R Z4304 u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1400 27),Z6008,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2284 37),Z7356,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R (R Z3236 u47 47) u64 64)⟩,⟨⟨(R Z643 u5 5),Z4568,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1564 27),Z6318,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2570 116),(R (R Z7771 u47 47) u111 111),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3475⟩,⟨⟨(R Z801 u8 8),(R Z5095 u22 22),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1831,Z6738,Z1831,Z1831⟩,Z2802,Z3719⟩⟩,⟨⟨⟨Z161,Z4116,Z161,Z161⟩,⟨(R u24 (R (R Z1227 u8 8) u22 22) 24),(R Z5452 u22 22),(R u24 (R (R Z1227 u8 8) u22 22) 24),(R u24 (R (R Z1227 u8 8) u22 22) 24)⟩,⟨(R u121 Z2102 121),Z7142,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨Z498,(R Z4364 u22 22),Z498,Z498⟩,⟨Z1470,Z6111,Z1470,Z1470⟩,⟨Z2341,(R (R Z7439 u47 47) u111 111),Z2341,Z2341⟩,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨Z687,Z4636,Z687,Z687⟩,⟨Z1606,Z6510,Z1606,Z1606⟩,⟨Z2632,(R (R Z7846 u47 47) u111 111),Z2632,Z2632⟩,Z3550⟩,⟨⟨(R u72 Z823 72),Z5138,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R (R Z6774 u47 47) u111 111),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,Z2853,Z3780⟩⟩,⟨⟨⟨(R u72 (R u70 Z285 70) 72),(R Z4180 u124 124),(R u72 (R u70 Z285 70) 72),(R u72 (R u70 Z285 70) 72)⟩,⟨(R Z1354 u82 82),Z5510,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R u108 Z2155 108),Z7192,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u91 Z544 91),Z4436,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1516,Z6171,Z1516,Z1516⟩,⟨Z2379,(R (R Z7474 u47 47) u111 111),Z2379,Z2379⟩,Z3353⟩,⟨⟨(R u70 Z715 70),(R Z4700 u124 124),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6552 u47 47) u111 111),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R (R u116 Z2697 116) u124 124),Z3613⟩,⟨⟨(R u91 Z970 91),(R Z5211 u22 22),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1898 101),Z6846,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u128 Z2899 128),Z3824⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28605 ok28605)
