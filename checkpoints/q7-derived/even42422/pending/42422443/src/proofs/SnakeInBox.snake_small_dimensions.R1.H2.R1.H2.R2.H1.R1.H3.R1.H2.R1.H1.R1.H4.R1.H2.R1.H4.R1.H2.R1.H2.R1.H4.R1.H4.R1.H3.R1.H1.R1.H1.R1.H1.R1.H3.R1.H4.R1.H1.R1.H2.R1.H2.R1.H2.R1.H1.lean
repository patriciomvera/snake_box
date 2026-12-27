import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s38857 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3326251) (lf 1044938479656304700) (lf 155655)) (node (lf 3959808045) (lf 878307492533633076) (lf 9445804910420125663264) (lf 3959808045)) (node (lf 7449862223) (lf 8412526029114077249560) (lf 7449862223) (lf 7449862223)) (node (lf 9298240007368016167116) (lf 9371729710346070769708) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112711552868493) (lf 3342687) (lf 1071931485487235080) (lf 112711552868493)) (node (lf 1466531) (lf 131955758227542) (lf 990900775847329862) (lf 1466531)) (node (lf 16846119067) (lf 131952938418204) (lf 16846119067) (lf 16846119067)) (node (lf 7852564533) (lf 1080969475765305396) (lf 7852564533) (lf 7852564533))) (node (node (lf 1269787) (lf 116557897359444) (lf 1071933684510490636) (lf 1269787)) (node (lf 68723570860061) (lf 954849992085504030) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332689952801) (lf 1117019159478976540) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304224719037) (lf 1144052857240010876) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 53330676293663) (lf 139647305891868) (lf 891797393983979546) (lf 53330676293663)) (node (lf 141300197728417) (lf 126457260146790) (lf 141300197728417) (lf 141300197728417)) (node (lf 1908841) (lf 1135039058096914462) (lf 1908841) (lf 1908841)) (node (lf 9482770506747171700928) (lf 1071955127001006092) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 7158066364012550996100) (lf 3506487) (lf 135805524607056) (lf 7158066364012550996100)) (node (lf 892973) (lf 1008908580441292858) (lf 120952453726256) (lf 892973)) (node (lf 14430150867) (lf 1144024266716463128) (lf 14430150867) (lf 14430150867)) (node (lf 132507192090799) (lf 8265096202707324796972) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10738606220) (lf 3285391) (lf 990866690986868744) (lf 10738606220)) (node (lf 1466535) (lf 131956697751652) (lf 8781713137456840015942) (lf 1466535)) (node (lf 139103322218715) (lf 109963242799132) (lf 139103322218715) (lf 139103322218715)) (node (lf 974935) (lf 8265105217603160948794) (lf 974935) (lf 974935))) (node (node (lf 981886983751221386) (lf 139647641542782) (lf 9445624755439914237964) (lf 981886983751221386)) (node (lf 139101174472885) (lf 131952670801960) (lf 139101174472885) (lf 139101174472885)) (node (lf 140752589668572) (lf 7895981169550786134046) (lf 140752589668572) (lf 140752589668572)) (node (lf 115457138711704186634747966) (lf 1144046261780856928) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 123705863905425) (lf 1008913529518686238) (lf 8707863086577828479002) (lf 123705863905425)) (node (lf 1468229559387799623) (lf 1135030261064368224) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 136904835915945) (lf 6862999535715749363752) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227913) (lf 98417028497440) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13356032135) (lf 3260741) (lf 1071986461069115443) (lf 13356032135)) (node (lf 15839232173) (lf 131954281373760) (lf 1071984262045827120) (lf 15839232173)) (node (lf 118211661586583) (lf 9298275989428408090648) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507124990184) (lf 8412526041208705155118) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 116558434287748) (lf 3219847) (lf 9445777875628221857800) (lf 116558434287748)) (node (lf 8120705081) (lf 1144050654123114616) (lf 1153051255569743952) (lf 8120705081)) (node (lf 69825364451359) (lf 1135012667535654940) (lf 69825364451359) (lf 69825364451359)) (node (lf 8523849851) (lf 9298122889031309770816) (lf 8523849851) (lf 8523849851))) (node (node (lf 2214846491) (lf 963877532842246168) (lf 8707908114877520871436) (lf 2214846491)) (node (lf 4228243487) (lf 810743600102408238) (lf 4228243487) (lf 4228243487)) (node (lf 7315726437) (lf 7084387480700872769566) (lf 7315726437) (lf 7315726437)) (node (lf 70927023841377) (lf 74770213634056) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 160535408902184) (lf 1135014319756378152) (lf 8117414157129253093408) (lf 160535408902184)) (node (lf 15570903176) (lf 963853888912588824) (lf 15570903176) (lf 15570903176)) (node (lf 9150666052578913616040) (lf 9371783751342576058408) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3408153) (lf 108859637678128) (lf 3408153) (lf 3408153)))) (node (node (node (lf 110512261243017) (lf 3211601) (lf 693629114774667272) (lf 110512261243017)) (node (lf 130854635823270) (lf 136352865214584) (lf 1071960072789819452) (lf 130854635823270)) (node (lf 8120967193) (lf 837761893560287260) (lf 8120967193) (lf 8120967193)) (node (lf 2056419) (lf 8486529190285791756334) (lf 2056419) (lf 2056419))) (node (node (lf 14429708439) (lf 13087408156) (lf 6936696424625011425292) (lf 14429708439)) (node (lf 94905178124558541550665754) (lf 98965710602268) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699514015) (lf 1035945568885194780) (lf 140202699514015) (lf 140202699514015)) (node (lf 70926889492573) (lf 131956429357152) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 122606352326807) (lf 107215269134364) (lf 846761396367917082) (lf 122606352326807)) (node (lf 35738222010417) (lf 1008908580776837178) (lf 35738222010417) (lf 35738222010417)) (node (lf 61029808365639) (lf 1144024267119116318) (lf 61029808365639) (lf 61029808365639)) (node (lf 141304358969569) (lf 891789696731340812) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1384489) (lf 1116987274916986924) (lf 1071944679627030560) (lf 1384489)) (node (lf 1925339) (lf 8486213926217247342616) (lf 1925339) (lf 1925339)) (node (lf 1941613) (lf 8486511172588747358248) (lf 1941613) (lf 1941613)) (node (lf 3490079) (lf 135805524607024) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3260721) (lf 108863664291910) (lf 1204357)) (node (lf 163831125229612) (lf 1026919680415924276) (lf 999902477677985840) (lf 163831125229612)) (node (lf 16040714439) (lf 7896044216647034552344) (lf 16040714439) (lf 16040714439)) (node (lf 9298226494919463764140) (lf 8486340038001930223660) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 918828891447050372) (lf 3457383) (lf 8117414143935113560072) (lf 918828891447050372)) (node (lf 12685090997) (lf 1144031966183538774) (lf 1071965570347958342) (lf 12685090997)) (node (lf 68725718605909) (lf 810743593928343580) (lf 68725718605909) (lf 68725718605909)) (node (lf 16712114389) (lf 9150593965840568942644) (lf 16712114389) (lf 16712114389))) (node (node (lf 32437673615379) (lf 123154967126112) (lf 8117414146134136815628) (lf 32437673615379)) (node (lf 35738221912093) (lf 131951999713310) (lf 35738221912093) (lf 35738221912093)) (node (lf 6510321697) (lf 139654083887132) (lf 6510321697) (lf 6510321697)) (node (lf 139104664527069) (lf 1080990368634028116) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 53330676293657) (lf 878297595452440606) (lf 8781541976481743814682) (lf 53330676293657)) (node (lf 9445602264933595545760) (lf 139651399680126) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 66527500738601) (lf 7822194198753371848744) (lf 66527500738601) (lf 66527500738601)) (node (lf 9482761497348356702400) (lf 720660606197432346) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1105927) (lf 3440955) (lf 135805658841168) (lf 1105927)) (node (lf 4094042157) (lf 1116994971498381370) (lf 130849266335792) (lf 4094042157)) (node (lf 8043744303020015894674) (lf 8265105198911463276568) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203907735727) (lf 8265105209906579554348) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10109185075051814371347) (lf 3391859) (lf 1071931485487497224) (lf 10109185075051814371347)) (node (lf 2023615) (lf 1135032463510175844) (lf 1044956066809086032) (lf 2023615)) (node (lf 1008927827197329612) (lf 1035926877187244060) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 2023639) (lf 9150593969139103825978) (lf 2023639) (lf 2023639))) (node (node (lf 51129505521691) (lf 711652313336627224) (lf 1062926485121794060) (lf 51129505521691)) (node (lf 1135012671898730676) (lf 810742500590780460) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 140752589668512) (lf 900815593589293086) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304358887647) (lf 1117024664285020260) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1008894837821472912) (lf 1116979578335592478) (lf 9445795899922336022554) (lf 1008894837821472912)) (node (lf 127008023060679) (lf 138554572406908) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789388457) (lf 1080962877890134056) (lf 132506789388457) (lf 132506789388457)) (node (lf 3244301) (lf 891811143248035872) (lf 3244301) (lf 3244301)))) (node (node (node (lf 145138219294726) (lf 3211591) (lf 7305541231908302716936) (lf 145138219294726)) (node (lf 1433647) (lf 1135012668542779456) (lf 1153052355081388080) (lf 1433647)) (node (lf 1108003719927611542) (lf 864777994168942620) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1007715) (lf 8264979110216524578862) (lf 1007715) (lf 1007715))) (node (node (lf 116560313385092) (lf 3441021) (lf 5903651734897633214476) (lf 116560313385092)) (node (lf 12953526453) (lf 711652313672171544) (lf 8781650099156684619868) (lf 12953526453)) (node (lf 105785658228184424664121374) (lf 126457259802652) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17114833147) (lf 1117024661869101120) (lf 17114833147) (lf 17114833147))) (node (node (lf 4228128799) (lf 1026927927625547800) (lf 9445795892225754628108) (lf 4228128799)) (node (lf 12953575599) (lf 1026916382216585262) (lf 12953575599) (lf 12953575599)) (node (lf 893029) (lf 8486340030305348829214) (lf 893029) (lf 893029)) (node (lf 70927023611969) (lf 74772159815688) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 6912548903) (lf 878304193461829676) (lf 8781496943784004911136) (lf 6912548903)) (node (lf 181426532859982) (lf 131951596109848) (lf 181426532859982) (lf 181426532859982)) (node (lf 8255283307) (lf 9150449844055423057960) (lf 8255283307) (lf 8255283307)) (node (lf 3195163) (lf 16576544816) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7379454317793297612932) (lf 3342673) (lf 8781343808202534502408) (lf 7379454317793297612932)) (node (lf 35737416605737) (lf 963886881576763476) (lf 8707854098070271393852) (lf 35737416605737)) (node (lf 8255152219) (lf 1008898681950502940) (lf 8255152219) (lf 8255152219)) (node (lf 1859763) (lf 9150620984139798331438) (lf 1859763) (lf 1859763))) (node (node (lf 2214797335) (lf 107213659177000) (lf 8191075021639542636556) (lf 2214797335)) (node (lf 1126004373065261234) (lf 123154966773788) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9371954918371161129118) (lf 1144031961552699420) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 114852675792889672658419804) (lf 1035953272043389028) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 855771900802187414) (lf 116561319460892) (lf 999883785980215322) (lf 855771900802187414)) (node (lf 35737953509409) (lf 109964048859200) (lf 35737953509409) (lf 35737953509409)) (node (lf 131407277777123) (lf 9298122870339612098590) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304358772929) (lf 98415686582284) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 3288670217) (lf 878300895061114926) (lf 8707854082677108604960) (lf 3288670217)) (node (lf 15906611405) (lf 6862945483724127797272) (lf 15906611405) (lf 15906611405)) (node (lf 13429788191944845590572) (lf 9298185926231953539112) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3326241) (lf 140746078707760) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 1153030368271532102) (lf 1204359)) (node (lf 163834346553390) (lf 1135014320561684532) (lf 1153024867290284080) (lf 163834346553390)) (node (lf 22549241934) (lf 9150422813661565763608) (lf 22549241934) (lf 22549241934)) (node (lf 61030076833839) (lf 1080969475228434476) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 148439304486918) (lf 3309929) (lf 8781496930589865377800) (lf 148439304486918)) (node (lf 516119) (lf 131956429316192) (lf 8707854103567829532742) (lf 516119)) (node (lf 68725987057693) (lf 954858784151683100) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980549813) (lf 8265006138411358617658) (lf 16980549813) (lf 16980549813))) (node (node (lf 10404368998033204142098) (lf 126453502009446) (lf 8781496932788888633356) (lf 10404368998033204142098)) (node (lf 68723570745373) (lf 774711504548495400) (lf 68723570745373) (lf 68723570745373)) (node (lf 8657838161) (lf 6641584558137745408030) (lf 8657838161) (lf 8657838161)) (node (lf 9445872513900345131228) (lf 8412724221582542372950) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10625756967207516209176) (lf 864777999202385950) (lf 1062934181703188506) (lf 10625756967207516209176)) (node (lf 1630403) (lf 1135023663994601556) (lf 1630403) (lf 1630403)) (node (lf 132506789404901) (lf 6641611585233067819048) (lf 132506789404901) (lf 132506789404901)) (node (lf 3252619) (lf 846775146571595802) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4764803079) (lf 3375425) (lf 1112511168515915868) (lf 4764803079)) (node (lf 59927477755949) (lf 109964250579008) (lf 1062970465587003440) (lf 59927477755949)) (node (lf 761941) (lf 8486511163792654336024) (lf 761941) (lf 761941)) (node (lf 8855513644349823500462) (lf 9298167914032467279916) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10403111059) (lf 3252619) (lf 8707854069482969071624) (lf 10403111059)) (node (lf 9076653869361316282518) (lf 1135033563021803622) (lf 1044957166320730192) (lf 9076653869361316282518)) (node (lf 1135030266232471756) (lf 1008908577555300380) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 141303956283625) (lf 9150620990736868098106) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 33537319477261) (lf 810731505138958360) (lf 8560280119092047478796) (lf 33537319477261)) (node (lf 1564735) (lf 954857688666898476) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 1080959578684112926) (lf 15504023779) (lf 15504023779)) (node (lf 140203773386943) (lf 9298276032309361573990) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 15235080355) (lf 1144021518340046878) (lf 990879885126139936) (lf 15235080355)) (node (lf 8486430125394151096454) (lf 1144052853481914492) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803241) (lf 7084387486198430908456) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162383) (lf 135800424103968) (lf 3162383) (lf 3162383)))) (node (node (node (lf 92919001325703) (lf 3342663) (lf 8559919828922833928200) (lf 92919001325703)) (node (lf 7449485359) (lf 116561655914580) (lf 8560181066288524214332) (lf 7449485359)) (node (lf 8120885333) (lf 1008893184392282140) (lf 8120885333) (lf 8120885333)) (node (lf 2056437) (lf 8265006131814288850990) (lf 2056437) (lf 2056437))) (node (node (lf 5838659603) (lf 3408255) (lf 693631313797922828) (lf 5838659603)) (node (lf 12953526441) (lf 131951597060120) (lf 9445777921807710224476) (lf 12953526441)) (node (lf 140202833862863) (lf 139651399532572) (lf 140202833862863) (lf 140202833862863)) (node (lf 17114816747) (lf 1008922878186094676) (lf 17114816747) (lf 17114816747))) (node (node (lf 4228112411) (lf 1116999920173121560) (lf 7305631313796454940698) (lf 4228112411)) (node (lf 12819325087) (lf 1008905282241953844) (lf 12819325087) (lf 12819325087)) (node (lf 1099008067021611234) (lf 8265006123018195828766) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70926620958785) (lf 1071931485487259656) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 11342766215) (lf 954857688331354156) (lf 8191246169420499304480) (lf 11342766215)) (node (lf 1925325) (lf 6420178589958019465240) (lf 1925325) (lf 1925325)) (node (lf 876643) (lf 131954818482216) (lf 876643) (lf 876643)) (node (lf 3375389) (lf 122057803939888) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1269899) (lf 3244381) (lf 8781370829800298774536) (lf 1269899)) (node (lf 1369129474381430828) (lf 131955624009812) (lf 8707863105269526151228) (lf 1369129474381430828)) (node (lf 14967087323) (lf 1116985074618007580) (lf 14967087323) (lf 14967087323)) (node (lf 8389599349) (lf 900822192135553076) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805780631) (lf 107214061830190) (lf 9445453618654073847820) (lf 10805780631)) (node (lf 1548349) (lf 138548129792028) (lf 1548349) (lf 1548349)) (node (lf 6510338141) (lf 1117015860944044060) (lf 6510338141) (lf 6510338141)) (node (lf 114852675792886373586534460) (lf 1144039663100477540) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 999903581619609750) (lf 123158389325852) (lf 1153006175592513562) (lf 999903581619609750)) (node (lf 96718788228421268288241696) (lf 1026926277821235264) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 131407277777063) (lf 9150593953745941037086) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304224686305) (lf 999897532962947084) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 57727649128457) (lf 1008901983371526190) (lf 8707863089876363362336) (lf 57727649128457)) (node (lf 1695823) (lf 9150341748868272947224) (lf 1695823) (lf 1695823)) (node (lf 139104127639725) (lf 1135039058768003112) (lf 139104127639725) (lf 139104127639725)) (node (lf 3309861) (lf 891816092325429308) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597579) (lf 3359031) (lf 122057803939920) (lf 1597579)) (node (lf 3288702989) (lf 109964250529850) (lf 1044943972181000240) (lf 3288702989)) (node (lf 5839167571) (lf 963880281621315608) (lf 5839167571) (lf 5839167571)) (node (lf 13503584176538449985582) (lf 131954818514988) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 88520417976457) (lf 3260781) (lf 8191246156226359771144) (lf 88520417976457)) (node (lf 1515687) (lf 1135030264486920288) (lf 8707863110767084290118) (lf 1515687)) (node (lf 12839492374438441861148) (lf 131953072652316) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9298276040562678857908) (lf 1144024268998164538) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 120407194820755) (lf 136349106659448) (lf 8191246158425383026700) (lf 120407194820755)) (node (lf 103916399665325) (lf 864783497096069160) (lf 103916399665325) (lf 103916399665325)) (node (lf 141302345490653) (lf 8264898036627138740254) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445872510601273245884) (lf 9298185957018279116896) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 106113677910161) (lf 954849991749959710) (lf 8560280126788628873242) (lf 106113677910161)) (node (lf 2654292) (lf 1144031962760986710) (lf 2654292) (lf 2654292)) (node (lf 136905372803303) (lf 8486285992607378423848) (lf 136905372803303) (lf 136905372803303)) (node (lf 3547567) (lf 84670381948954) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 1112518865231642718) (lf 10134560903)) (node (lf 7315234829) (lf 1008913531800387648) (lf 1062971565098647600) (lf 7315234829)) (node (lf 134155184283858) (lf 9150611964845915668504) (lf 134155184283858) (lf 134155184283858)) (node (lf 132507192107241) (lf 9372062976718496792620) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12147957893) (lf 3449251) (lf 8707863076682223829000) (lf 12147957893)) (node (lf 3825639449) (lf 138554572824700) (lf 1062977062656868432) (lf 3825639449)) (node (lf 53332690001951) (lf 1135009369000722460) (lf 53332690001951) (lf 53332690001951)) (node (lf 1153058410315284664) (lf 9298276008120105762874) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10478020867438799962124) (lf 878307490654584856) (lf 8560289126291302236172) (lf 10478020867438799962124)) (node (lf 8523358271) (lf 131952939237420) (lf 8523358271) (lf 8523358271)) (node (lf 1876069) (lf 8412526032412612132894) (lf 1876069) (lf 1876069)) (node (lf 9445881518900173848766) (lf 12013461584) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 6778429481) (lf 1026913083346157608) (lf 1071944679626768416) (lf 6778429481)) (node (lf 15570903238) (lf 810731499300290584) (lf 15570903238) (lf 15570903238)) (node (lf 9150666052579048063144) (lf 8486340035802906968104) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3293455) (lf 103366105989168) (lf 3293455) (lf 3293455)))) (node (node (node (lf 92919001325701) (lf 3260747) (lf 5903651732698609958920) (lf 92919001325701)) (node (lf 12752117926) (lf 125357748478052) (lf 990895278289190972) (lf 12752117926)) (node (lf 8120885273) (lf 1134993975837704220) (lf 8120885273) (lf 8120885273)) (node (lf 2056439) (lf 1144024268192858158) (lf 2056439) (lf 2056439))) (node (node (lf 10671562903) (lf 3309953) (lf 8707556834106585333772) (lf 10671562903)) (node (lf 16711622825) (lf 86871082516508) (lf 8781713150650979549278) (lf 16711622825)) (node (lf 122610245099679) (lf 1135023662652096540) (lf 122610245099679) (lf 122610245099679)) (node (lf 16846119099) (lf 1144030867007455316) (lf 16846119099) (lf 16846119099))) (node (node (lf 86441664369572614550798358) (lf 95666840125468) (lf 8560009910810986151962) (lf 86441664369572614550798358)) (node (lf 17114325151) (lf 1144013271063314484) (lf 17114325151) (lf 17114325151)) (node (lf 134156258156770) (lf 1026930676807270430) (lf 134156258156770) (lf 134156258156770)) (node (lf 141304359002361) (lf 1112473779751305228) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 11745419399) (lf 1026927928967725100) (lf 990879885126402080) (lf 11745419399)) (node (lf 1925327) (lf 7822131139562495524888) (lf 1925327) (lf 1925327)) (node (lf 16846266603) (lf 8265096200508301541416) (lf 16846266603) (lf 16846266603)) (node (lf 3522845) (lf 135805256138800) (lf 3522845) (lf 3522845)))) (node (node (node (lf 17985536013) (lf 3162463) (lf 990866690986606600) (lf 17985536013)) (node (lf 483379) (lf 1008923973604081750) (lf 8781695117560772362300) (lf 483379)) (node (lf 14967070931) (lf 109962705862684) (lf 14967070931) (lf 14967070931)) (node (lf 8389566565) (lf 9150422829054728552500) (lf 8389566565) (lf 8389566565))) (node (node (lf 12416458905) (lf 105562781081664) (lf 990868890009862156) (lf 12416458905)) (node (lf 33539064504349) (lf 783713206245113886) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510338129) (lf 131956696973340) (lf 6510338129) (lf 6510338129)) (node (lf 139105067180221) (lf 136355549610104) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 35736342749213) (lf 136348770959388) (lf 8560136011600552755226) (lf 35736342749213)) (node (lf 106115691421857) (lf 1144019868133081152) (lf 106115691421857) (lf 106115691421857)) (node (lf 9076870068535266394310) (lf 1080990365010149406) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141303956250817) (lf 1044912087350706188) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 101166412513416) (lf 131954482987054) (lf 8781695102167609573408) (lf 101166412513416)) (node (lf 663631) (lf 900818891721572376) (lf 663631) (lf 663631)) (node (lf 139104396091597) (lf 8412499018511429255212) (lf 139104396091597) (lf 139104396091597)) (node (lf 3195179) (lf 135802303152188) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 17314234374) (lf 3178801) (lf 1062952878165819452) (lf 17314234374)) (node (lf 7181033517) (lf 109964250480692) (lf 891816085010481200) (lf 7181033517)) (node (lf 778319) (lf 8486313005409049673752) (lf 778319) (lf 778319)) (node (lf 9298240007368016167084) (lf 900822191598682156) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 774698310208405636) (lf 3514795) (lf 1152996279987863560) (lf 774698310208405636)) (node (lf 1466515) (lf 1117010368419266646) (lf 999907975236288582) (lf 1466515)) (node (lf 9224371956933029675162) (lf 1116987273641295900) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 7852433461) (lf 954873084245606452) (lf 7852433461) (lf 7852433461))) (node (node (lf 32437673631771) (lf 116561319952468) (lf 1152998479011119116) (lf 32437673631771)) (node (lf 35738221977645) (lf 963857191340261406) (lf 35738221977645) (lf 35738221977645)) (node (lf 70925010329633) (lf 1135033558256893980) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304224653533) (lf 8265105231896812109908) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 35736342732825) (lf 139651063988252) (lf 8117459189826991996954) (lf 35736342732825)) (node (lf 141300197695649) (lf 16107765904) (lf 141300197695649) (lf 141300197695649)) (node (lf 66527500755045) (lf 9298275992726942973982) (lf 66527500755045) (lf 66527500755045)) (node (lf 9482770506747171569856) (lf 1112519959240359948) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 9463472261) (lf 3522871) (lf 130849266335795) (lf 9463472261)) (node (lf 4094009357) (lf 1008913531397734458) (lf 122052099571760) (lf 4094009357)) (node (lf 14698586323) (lf 7896161310237346398232) (lf 14698586323) (lf 14698586323)) (node (lf 140203907735783) (lf 9150539918246993887276) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10738606216) (lf 3309935) (lf 999873890375827464) (lf 10738606216)) (node (lf 1466519) (lf 1117018061242564708) (lf 9445795924111591833670) (lf 1466519)) (node (lf 139103322218709) (lf 963869282075574300) (lf 139103322218709) (lf 139103322218709)) (node (lf 2040055) (lf 9150548933142830039098) (lf 2040055) (lf 2040055))) (node (node (lf 8043618172539877081226) (lf 139651064135806) (lf 990868890010124300) (lf 8043618172539877081226)) (node (lf 139101174472877) (lf 1116985076229275688) (lf 139101174472877) (lf 139101174472877)) (node (lf 123709958095008) (lf 8264916051025648255006) (lf 123709958095008) (lf 123709958095008)) (node (lf 115457138711704186634616894) (lf 9298276029010826690656) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 123708011454617) (lf 1026907585788018718) (lf 8781650062872800903194) (lf 123708011454617)) (node (lf 1468220762757849094) (lf 1144037460319125600) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 128108608430249) (lf 7084360464600666636328) (lf 128108608430249) (lf 128108608430249)) (node (lf 3326217) (lf 135800423841824) (lf 3326217) (lf 3326217)))) (node (node (node (lf 891803995751907463) (lf 3293509) (lf 5682227753418909384712) (lf 891803995751907463)) (node (lf 15839109260) (lf 131954483134528) (lf 1153049056546455600) (lf 15839109260)) (node (lf 122609976533143) (lf 783713199668314140) (lf 122609976533143) (lf 122609976533143)) (node (lf 140753663541484) (lf 8486313017503677579310) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 116560313385106) (lf 3375485) (lf 8781713103371979554824) (lf 116560313385106)) (node (lf 3825541145) (lf 1144050657881211000) (lf 1153052355081388112) (lf 3825541145)) (node (lf 69825364418591) (lf 116561655005212) (lf 69825364418591) (lf 69825364418591)) (node (lf 8389615675) (lf 1080987068756918336) (lf 8389615675) (lf 8389615675))) (node (node (lf 52229017165851) (lf 1008889888743620632) (lf 8781695091172493295628) (lf 52229017165851)) (node (lf 8523341871) (lf 864786795630952494) (lf 8523341871) (lf 8523341871)) (node (lf 7315726437) (lf 7822257243650597011486) (lf 7315726437) (lf 7315726437)) (node (lf 70927023841345) (lf 98415417884680) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 160535408967724) (lf 878297596391964716) (lf 8191201133424225517600) (lf 160535408967724)) (node (lf 745551) (lf 1008889885857382424) (lf 745551) (lf 745551)) (node (lf 1925227) (lf 900825489865179176) (lf 1925227) (lf 1925227)) (node (lf 3424537) (lf 5369126960) (lf 3424537) (lf 3424537)))) (node (node (node (lf 6198790635083801870468) (lf 3244369) (lf 8191047997842755108872) (lf 6198790635083801870468)) (node (lf 26941189365801) (lf 138551888470140) (lf 1153024867290447932) (lf 26941189365801)) (node (lf 1794139) (lf 864783491727163420) (lf 1794139) (lf 1794139)) (node (lf 2056403) (lf 1080989266572247086) (lf 2056403) (lf 2056403))) (node (node (lf 14429642887) (lf 86871083409438) (lf 7305631306099873546252) (lf 14429642887)) (node (lf 105016045559963) (lf 102264245534748) (lf 105016045559963) (lf 105016045559963)) (node (lf 9371954918371161194702) (lf 131955757334556) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70926889492541) (lf 1117015866312949856) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 122608365609119) (lf 13422911516) (lf 891797393312710682) (lf 122608365609119)) (node (lf 35738221944865) (lf 131953878761530) (lf 35738221944865) (lf 35738221944865)) (node (lf 108203214782563847118798886) (lf 1080980469405351966) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304358969537) (lf 891811141905858572) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 3288670247) (lf 1116999921515298860) (lf 1153009474127659040) (lf 3288670247)) (node (lf 1794187) (lf 9150296712871999160344) (lf 1794187) (lf 1794187)) (node (lf 68726792429613) (lf 9150593959243499175976) (lf 68726792429613) (lf 68726792429613)) (node (lf 3178785) (lf 130849266098224) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1335429) (lf 3309873) (lf 108859637760070) (lf 1335429)) (node (lf 163834346455084) (lf 131954483036212) (lf 1044938474622779440) (lf 163834346455084)) (node (lf 16040845519) (lf 8264979098121896673304) (lf 16040845519) (lf 16040845519)) (node (lf 9298240007367613317292) (lf 1080966176693501996) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3154370567) (lf 3539303) (lf 8191201120230085984264) (lf 3154370567)) (node (lf 16443220149) (lf 1026943869671735392) (lf 1153030364848586822) (lf 16443220149)) (node (lf 68725718605853) (lf 837765192095219740) (lf 68725718605853) (lf 68725718605853)) (node (lf 16712114357) (lf 9298167918430513791028) (lf 16712114357) (lf 16712114357))) (node (node (lf 50031738740763) (lf 123158389719136) (lf 8191201122429109239820) (lf 50031738740763)) (node (lf 68723839311901) (lf 1116979578671136798) (lf 68723839311901) (lf 68723839311901)) (node (lf 70925010313297) (lf 1135043453861691420) (lf 70925010313297) (lf 70925010313297)) (node (lf 139104664527037) (lf 1117024663211278420) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10625756950164884652056) (lf 810734803673841694) (lf 990876586591518746) (lf 10625756950164884652056)) (node (lf 1153027620231151776) (lf 1008922874427998292) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1621361843598311524) (lf 8264916056523206393896) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3162371) (lf 84665818284058) (lf 3162371) (lf 3162371)))) (node (node (node (lf 73735) (lf 3506491) (lf 140749501890640) (lf 73735)) (node (lf 3288702989) (lf 1116999922454822970) (lf 140746078945328) (lf 3288702989)) (node (lf 1744981) (lf 9150548914451132366872) (lf 1744981) (lf 1744981)) (node (lf 140203773452463) (lf 1080981569856520236) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1237139) (lf 3424627) (lf 1152996279988125704) (lf 1237139)) (node (lf 1368215) (lf 1144039659006836836) (lf 1062970465587003472) (lf 1368215)) (node (lf 1135030266232520916) (lf 1116991671687872540) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2039929) (lf 9298167921729048674362) (lf 2039929) (lf 2039929))) (node (node (lf 33537051025421) (lf 878294296514854936) (lf 1071933684510752780) (lf 33537051025421)) (node (lf 1135012671898730668) (lf 837764098355052588) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 140752589652128) (lf 7895990176750040891422) (lf 140752589652128) (lf 140752589652128)) (node (lf 141304358887615) (lf 9298276031209849946212) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1008911880453079192) (lf 1116999920575774750) (lf 846764694902800416) (lf 1008911880453079192)) (node (lf 127008023044231) (lf 139654084034686) (lf 127008023044231) (lf 127008023044231)) (node (lf 136904835899593) (lf 9150395800859894513704) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260685) (lf 87966299349024) (lf 3260685) (lf 3260685)))) (node (node (node (lf 145138219417609) (lf 3227975) (lf 630578719991365640) (lf 145138219417609)) (node (lf 401455) (lf 1135014321366990912) (lf 891816085681651772) (lf 401455)) (node (lf 1108007568553853078) (lf 109961766223900) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1007667) (lf 8412553062806469427246) (lf 1007667) (lf 1007667))) (node (node (lf 1237015) (lf 3539325) (lf 693631311650439180) (lf 1237015)) (node (lf 12416622761) (lf 810731505474502680) (lf 9445732885811436437596) (lf 12416622761)) (node (lf 140202833862875) (lf 16107765788) (lf 140202833862875) (lf 140202833862875)) (node (lf 16980599019) (lf 1135039060378615872) (lf 16980599019) (lf 16980599019))) (node (node (lf 6375612447) (lf 1035935126880305176) (lf 9445804899425009385484) (lf 6375612447)) (node (lf 12953575583) (lf 131953073455150) (lf 12953575583) (lf 12953575583)) (node (lf 958565) (lf 9150422816960100646942) (lf 958565) (lf 958565)) (node (lf 70926889590881) (lf 98415418146824) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 6912598055) (lf 864785695783780396) (lf 9445579730438756728864) (lf 6912598055)) (node (lf 1695949) (lf 1116976278524887064) (lf 1695949) (lf 1695949)) (node (lf 893035) (lf 963880282695057448) (lf 893035) (lf 893035)) (node (lf 3244315) (lf 120952453488688) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7379454317793767399558) (lf 3342675) (lf 720650710391455752) (lf 7379454317793767399558)) (node (lf 11215908654132681343016) (lf 1008922874092453972) (lf 8781641074365243818044) (lf 11215908654132681343016)) (node (lf 6241869851) (lf 1026913080728420380) (lf 6241869851) (lf 6241869851)) (node (lf 1728691) (lf 9298194936729743179822) (lf 1728691) (lf 1728691))) (node (node (lf 2214797321) (lf 94567664803884) (lf 8560009903114404757516) (lf 2214797321)) (node (lf 9224227824150620029082) (lf 125353990062108) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9371954918370892693662) (lf 1026943867054456860) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 114852675792889672658419772) (lf 131956697792612) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 999887088878043286) (lf 117657073008668) (lf 1044919782925008922) (lf 999887088878043286)) (node (lf 70922862469153) (lf 954868683783176256) (lf 70922862469153) (lf 70922862469153)) (node (lf 128108608643271) (lf 8412724190796216795166) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304224751857) (lf 76973800554508) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 7046832169) (lf 837765197531136046) (lf 8781641058972081029152) (lf 7046832169)) (node (lf 14832738445) (lf 8264898033328603856920) (lf 14832738445) (lf 14832738445)) (node (lf 1639378441399468076) (lf 1080990365681238056) (lf 1639378441399468076) (lf 1639378441399468076)) (node (lf 3178789) (lf 140749501890608) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597575) (lf 3473717) (lf 1153057307581481030) (lf 1597575)) (node (lf 1417261) (lf 1144021519816441908) (lf 108857020432432) (lf 1417261)) (node (lf 184724396580942) (lf 9297996766251510611992) (lf 184724396580942) (lf 184724396580942)) (node (lf 69826438291503) (lf 963880282963492908) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 148439304617990) (lf 3178861) (lf 9445579717244617195528) (lf 148439304617990)) (node (lf 93696104730989123072213014) (lf 1117015862219309152) (lf 8781641079862801956934) (lf 93696104730989123072213014)) (node (lf 68725718556701) (lf 963865983540641820) (lf 68725718556701) (lf 68725718556701)) (node (lf 16443547861) (lf 1080969476167958586) (lf 16443547861) (lf 16443547861))) (node (node (lf 10404369013426501156891) (lf 126456924602470) (lf 9445579719443640451084) (lf 10404369013426501156891)) (node (lf 106115557187765) (lf 783718703803252776) (lf 106115557187765) (lf 106115557187765)) (node (lf 6510223393) (lf 6862945487022662680606) (lf 6510223393) (lf 6510223393)) (node (lf 9445872513900345131196) (lf 9150593984532266614870) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 88521357598865) (lf 878307491057238046) (lf 1071941381092147226) (lf 88521357598865)) (node (lf 1728707) (lf 1144030863249358932) (lf 1728707) (lf 1728707)) (node (lf 136904835916005) (lf 6862972514117985091624) (lf 136904835916005) (lf 136904835916005)) (node (lf 3318163) (lf 846761400327438362) (lf 3318163) (lf 3318163)))) (node (node (node (lf 188423) (lf 3408193) (lf 1112516666074136668) (lf 188423)) (node (lf 59926672416781) (lf 954870336271843392) (lf 1071977664975962160) (lf 59926672416781)) (node (lf 7852499029) (lf 9150593950447406153752) (lf 7852499029) (lf 7852499029)) (node (lf 9372026984762365821102) (lf 9371954890327439704108) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14161240211) (lf 3375481) (lf 8781641045777941495816) (lf 14161240211)) (node (lf 1515577) (lf 136355549110392) (lf 1062971565098647632) (lf 1515577)) (node (lf 1826911) (lf 1026922976333217820) (lf 1826911) (lf 1826911)) (node (lf 141303956185273) (lf 1117024661466447930) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 51129505521677) (lf 878300893584719896) (lf 8707854071681992327180) (lf 51129505521677)) (node (lf 4362592315) (lf 963864887921655852) (lf 4362592315) (lf 4362592315)) (node (lf 15369789603) (lf 6862999530218191224862) (lf 15369789603) (lf 15369789603)) (node (lf 9445881521099734106334) (lf 1135043461646352504) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 124256760676515) (lf 878307491728326696) (lf 999887084515098656) (lf 124256760676515)) (node (lf 8486466154191170060422) (lf 711652306021744664) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789159081) (lf 900822191330246696) (lf 132506789159081) (lf 132506789159081)) (node (lf 3211535) (lf 1062947929088426016) (lf 3211535) (lf 3211535)))) (node (node (node (lf 110511187370119) (lf 3162443) (lf 8707493781512778776584) (lf 110511187370119)) (node (lf 385063) (lf 117661167542358) (lf 8707755018878469062716) (lf 385063)) (node (lf 5839167513) (lf 1026907583170199580) (lf 5839167513) (lf 5839167513)) (node (lf 2007267) (lf 1080969475362652206) (lf 2007267) (lf 2007267))) (node (node (lf 2080563207) (lf 3441023) (lf 8117261023746805940236) (lf 2080563207)) (node (lf 12953526425) (lf 1116976280136253464) (lf 8781713149551467921500) (lf 12953526425)) (node (lf 123710025097375) (lf 1026937269984591900) (lf 123710025097375) (lf 123710025097375)) (node (lf 17114816731) (lf 1026937276695609428) (lf 17114816731) (lf 17114816731))) (node (node (lf 6375596059) (lf 1135014318682636312) (lf 720660608143589402) (lf 6375596059)) (node (lf 17114325179) (lf 131953476108340) (lf 17114325179) (lf 17114325179)) (node (lf 1099008067021611234) (lf 8412580075608140677150) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 14167680482238421467200) (lf 1153019920025387016) (lf 14167680482238421467200) (lf 14167680482238421467200))) (node (node (lf 15503532199) (lf 1008900883859898412) (lf 8707755003485306273824) (lf 15503532199)) (node (lf 1679499) (lf 6641539518842936737816) (lf 1679499) (lf 1679499)) (node (lf 1007723) (lf 1117002670025932840) (lf 1007723) (lf 1007723)) (node (lf 3391773) (lf 135804584968240) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1155085) (lf 3277149) (lf 846751500763267080) (lf 1155085)) (node (lf 1369129474381414440) (lf 1117009268907638868) (lf 8781650081564498575420) (lf 1369129474381414440)) (node (lf 14832853203) (lf 1134999473395925020) (lf 14832853203) (lf 14832853203)) (node (lf 8121131109) (lf 7822257255745224917044) (lf 8121131109) (lf 8121131109))) (node (node (lf 10268893321) (lf 107214464483380) (lf 846753699786522636) (lf 10268893321)) (node (lf 35738222026805) (lf 139647641436188) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332690051153) (lf 1135030259721961500) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224768237) (lf 131956832010342) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 999903581552459926) (lf 125353654517788) (lf 7305757414586021543962) (lf 999903581552459926)) (node (lf 96718788228421268288176160) (lf 131954281414720) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 128108608413863) (lf 9298167906335885885470) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304224686273) (lf 1112511163147206668) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 89464347826477860678582280) (lf 1008913530592428078) (lf 8781650066171335786528) (lf 89464347826477860678582280)) (node (lf 5436465223) (lf 1080958478769815576) (lf 5436465223) (lf 5436465223)) (node (lf 139104396091621) (lf 9372062974519473537064) (lf 139104396091621) (lf 139104396091621)) (node (lf 3326245) (lf 103359462211635) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335443) (lf 3408183) (lf 127555362160720) (lf 1335443)) (node (lf 7315267629) (lf 954865384912748602) (lf 1062958370958917680) (lf 7315267629)) (node (lf 5704933395) (lf 1008916277895102488) (lf 5704933395) (lf 5704933395)) (node (lf 13503584176538181550126) (lf 1135017068803883052) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 87970662154376) (lf 3309933) (lf 8707754990291166740488) (lf 87970662154376)) (node (lf 1515671) (lf 1144037459983581280) (lf 8781650087062056714310) (lf 1515671)) (node (lf 12839492372788973043740) (lf 1116988373152940060) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 991351) (lf 8486457139288823463994) (lf 991351) (lf 991351))) (node (node (lf 837756402512576650) (lf 136352529252472) (lf 8560181039900245147660) (lf 837756402512576650)) (node (lf 139100906021045) (lf 109962438246440) (lf 139100906021045) (lf 139100906021045)) (node (lf 123710025212065) (lf 9150341752166807830558) (lf 123710025212065) (lf 123710025212065)) (node (lf 2089087) (lf 9150621011627589025888) (lf 2089087) (lf 2089087))) (node (node (lf 123705863954577) (lf 963857191004717086) (lf 8707854079378573721626) (lf 123705863954577)) (node (lf 2654308) (lf 1026943870007279712) (lf 2654308) (lf 2654308)) (node (lf 132506789404873) (lf 9150368779262130241576) (lf 132506789404873) (lf 132506789404873)) (node (lf 3383707) (lf 135800021450778) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208302727) (lf 3178821) (lf 1153057309192093790) (lf 11208302727)) (node (lf 59927477723149) (lf 1026926277485690944) (lf 1071978764487606320) (lf 59927477723149)) (node (lf 1761367) (lf 9298185917435860516888) (lf 1761367) (lf 1761367)) (node (lf 141303419363565) (lf 6862999539014284247086) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14295441541) (lf 3473785) (lf 8781650052977196253192) (lf 14295441541)) (node (lf 8120639541) (lf 139654084452478) (lf 1071984262045827152) (lf 8120639541)) (node (lf 69825498701903) (lf 109964048203804) (lf 69825498701903) (lf 69825498701903)) (node (lf 1121531563521933496) (lf 1008916280579457088) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10478164998020239958042) (lf 109964250251288) (lf 8707863078881247084556) (lf 10478164998020239958042)) (node (lf 4228341807) (lf 1116987275252531244) (lf 4228341807) (lf 4228341807)) (node (lf 7315693667) (lf 8486313008707584557086) (lf 7315693667) (lf 7315693667)) (node (lf 9408965512754617893054) (lf 806221308240166920) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6778429485) (lf 131952670761000) (lf 1153009474127396896) (lf 6778429485)) (node (lf 13490503816) (lf 837753097467166744) (lf 13490503816) (lf 13490503816)) (node (lf 8855486620552901755048) (lf 1080966176425066536) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3326223) (lf 135802302988336) (lf 3326223) (lf 3326223)))) (node (node (node (lf 92919001391241) (lf 3293515) (lf 693629112627183624) (lf 92919001391241)) (node (lf 130854635823270) (lf 125357748936804) (lf 999902477678149692) (lf 130854635823270)) (node (lf 8120967253) (lf 1144001175226662940) (lf 8120967253) (lf 8120967253)) (node (lf 2023651) (lf 1080981569990737966) (lf 2023651) (lf 2023651))) (node (node (lf 14429659287) (lf 83572548526104) (lf 8781343810401557757964) (lf 14429659287)) (node (lf 16711622809) (lf 92368640737308) (lf 9445795937305731367006) (lf 16711622809)) (node (lf 140202699612319) (lf 1144030862041055260) (lf 140202699612319) (lf 140202699612319)) (node (lf 9372081034554964132026) (lf 1008923977697722454) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 88521357615255) (lf 98965375057948) (lf 8707583863400931000346) (lf 88521357615255)) (node (lf 1581121) (lf 864793392700719162) (lf 1581121) (lf 1581121)) (node (lf 134156258181349) (lf 131954818400286) (lf 134156258181349) (lf 134156258181349)) (node (lf 141304359002353) (lf 806232303625043980) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 15503581351) (lf 1035935128222482476) (lf 999887084515360800) (lf 15503581351)) (node (lf 1695883) (lf 7895918115857467949080) (lf 1695883) (lf 1695883)) (node (lf 16040943843) (lf 1080980470076440616) (lf 16040943843) (lf 16040943843)) (node (lf 3359007) (lf 129749620252720) (lf 3359007) (lf 3359007)))) (node (node (node (lf 147337511141389) (lf 3211615) (lf 999873890375565320) (lf 147337511141389)) (node (lf 417811) (lf 1008923977362178134) (lf 8781713131959281877052) (lf 417811)) (node (lf 16846151899) (lf 954857684640038940) (lf 16846151899) (lf 16846151899)) (node (lf 8389566549) (lf 9297996781644673400884) (lf 8389566549) (lf 8389566549))) (node (node (lf 12416393353) (lf 107215269789760) (lf 999876089398820876) (lf 12416393353)) (node (lf 68723570860085) (lf 810734804009386014) (lf 68723570860085) (lf 68723570860085)) (node (lf 8657838175) (lf 1117018059967332380) (lf 8657838175) (lf 8657838175)) (node (lf 139105067049149) (lf 138554572865660) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 53328528793629) (lf 136352529055772) (lf 8707709964190497603610) (lf 53328528793629)) (node (lf 141300197744829) (lf 117661167124566) (lf 141300197744829) (lf 141300197744829)) (node (lf 9076870068535266394278) (lf 9150620975343705309214) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141303956119745) (lf 1112516660705427468) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 127555698237606) (lf 1116988374428614702) (lf 9445777888822361391136) (lf 127555698237606)) (node (lf 6375989319) (lf 7822230218754297856024) (lf 6375989319) (lf 6375989319)) (node (lf 139104396091565) (lf 1080959579623637036) (lf 139104396091565) (lf 139104396091565)) (node (lf 3244331) (lf 990895278289027123) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 1106053) (lf 3211569) (lf 1153024867290284083) (lf 1106053)) (node (lf 7181131821) (lf 954870335466537012) (lf 103359462211632) (lf 7181131821)) (node (lf 909391) (lf 9297969744653746339864) (lf 909391) (lf 909391)) (node (lf 8855504637150434525356) (lf 7822257251347178405932) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 918813498284261508) (lf 3359079) (lf 7305757404690416893960) (lf 918813498284261508)) (node (lf 1482805) (lf 1135024766928781398) (lf 1044943972181082182) (lf 1482805)) (node (lf 1810525) (lf 1135001672419213340) (lf 1810525) (lf 1810525)) (node (lf 16980582645) (lf 1144024268595511348) (lf 16980582645) (lf 16980582645))) (node (node (lf 50029859676187) (lf 117657408987222) (lf 7305757406889440149516) (lf 50029859676187)) (node (lf 35738221977629) (lf 1008893187614048286) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510321745) (lf 136355548954652) (lf 6510321745) (lf 6510321745)) (node (lf 141304224653501) (lf 9150548947436481200212) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 53328528777241) (lf 774706006654812190) (lf 8191246166121964421146) (lf 53328528777241)) (node (lf 869299194305118368) (lf 136352864796792) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 57731273498665) (lf 6420241649148895789096) (lf 57731273498665) (lf 57731273498665)) (node (lf 9482770506746634698944) (lf 1153019920293822476) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1122437) (lf 3359035) (lf 130853897093200) (lf 1122437)) (node (lf 7315365933) (lf 1026922978950807610) (lf 127550328799280) (lf 7315365933)) (node (lf 14698602707) (lf 8265096191712208519192) (lf 14698602707) (lf 14698602707)) (node (lf 132507192058031) (lf 9298113870836938735660) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 87970662154376) (lf 3342703) (lf 1044909887320621064) (lf 87970662154376)) (node (lf 1564839) (lf 1117018065000661092) (lf 9445804931310846591046) (lf 1564839)) (node (lf 139103322218701) (lf 1008905279020367900) (lf 139103322218701) (lf 139103322218701)) (node (lf 2089207) (lf 8412724206189379584058) (lf 2089207) (lf 2089207))) (node (node (lf 18143888236557) (lf 83572212072472) (lf 999876089399083020) (lf 18143888236557)) (node (lf 139100905971885) (lf 1134999474738790440) (lf 139100905971885) (lf 139100905971885)) (node (lf 1153045214564941984) (lf 9371720695450234617886) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 115457101795695841518534718) (lf 1080990369707769956) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 123708011454609) (lf 131951999672350) (lf 8707908122574102265882) (lf 123708011454609)) (node (lf 1468229558850871302) (lf 131956697333860) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 136905372803301) (lf 8264952085320225423400) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178765) (lf 846764694902824992) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1122313) (lf 3342661) (lf 630578717843881992) (lf 1122313)) (node (lf 129754989961356) (lf 1116998270033264704) (lf 1071986461069115440) (lf 129754989961356)) (node (lf 1108007568553951430) (lf 810734797835190300) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140753663541480) (lf 7084387489496965791790) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 954862087250788484) (lf 3391869) (lf 9445795890026731372552) (lf 954862087250788484)) (node (lf 8120639529) (lf 1144052853146370172) (lf 8560289170271767347292) (lf 8120639529)) (node (lf 105785658228184424664186958) (lf 123158724870172) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8523833403) (lf 9150593972437638709312) (lf 8523833403) (lf 8523833403))) (node (node (lf 2214846487) (lf 1008913529116033048) (lf 9445777877827245113356) (lf 2214846487)) (node (lf 8523341855) (lf 109962840899630) (lf 8523341855) (lf 8523341855)) (node (lf 860261) (lf 8264979101420431556638) (lf 860261) (lf 860261)) (node (lf 70927023808609) (lf 135798813229064) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1368103) (lf 878300894926897196) (lf 8560136014899087638560) (lf 1368103)) (node (lf 876623) (lf 1026904284635299864) (lf 876623) (lf 876623)) (node (lf 7449976939) (lf 8265006128515753967656) (lf 7449976939) (lf 7449976939)) (node (lf 3490073) (lf 12013142064) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7379382255801213173892) (lf 3260753) (lf 8559982879317617229832) (lf 7379382255801213173892)) (node (lf 35737416622125) (lf 139651399639166) (lf 8191345264005464424508) (lf 35737416622125)) (node (lf 6376104027) (lf 109962437394460) (lf 6376104027) (lf 6376104027)) (node (lf 2056371) (lf 9298185929530488422446) (lf 2056371) (lf 2056371))) (node (node (lf 7895918115861830975622) (lf 107212988088350) (lf 720652911562194956) (lf 7895918115861830975622)) (node (lf 138001394393243) (lf 13422952476) (lf 138001394393243) (lf 138001394393243)) (node (lf 8265145767599913156766) (lf 1117010363385823260) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70926889361469) (lf 1135030264822464608) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 122606218076311) (lf 13423370268) (lf 84667764441114) (lf 122606218076311)) (node (lf 70922862567473) (lf 1116994971833925690) (lf 70922862567473) (lf 70922862567473)) (node (lf 108203214755541699262988326) (lf 9150539910550412492830) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304358904033) (lf 891789700019830796) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 2751782921) (lf 1144021519279570988) (lf 8191345248612301635616) (lf 2751782921)) (node (lf 1925259) (lf 9297870665461944008728) (lf 1925259) (lf 1925259)) (node (lf 1639370194860933164) (lf 9298167911833444024360) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3211553) (lf 130849870561328) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1597573) (lf 3375413) (lf 135802974240838) (lf 1597573)) (node (lf 1342130966965370924) (lf 1116991672963498036) (lf 1062952873400696880) (lf 1342130966965370924)) (node (lf 184724396580942) (lf 8412553050711841521688) (lf 184724396580942) (lf 184724396580942)) (node (lf 1957999) (lf 9371783753541599313964) (lf 1957999) (lf 1957999))) (node (node (lf 5301985311) (lf 3178857) (lf 8560136001704948105224) (lf 5301985311)) (node (lf 1098981675520925874) (lf 1026943873429831776) (lf 8191345269503022563398) (lf 1098981675520925874)) (node (lf 68725987057749) (lf 864786790262095900) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980549861) (lf 9150620987438333214772) (lf 16980549861) (lf 16980549861))) (node (node (lf 50031738707987) (lf 125353990381668) (lf 8560136003903971360780) (lf 50031738707987)) (node (lf 33538661785629) (lf 1134993977180651550) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332555735073) (lf 1144050653250650140) (lf 53332555735073) (lf 53332555735073)) (node (lf 139104664395965) (lf 1135039061720793172) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10625756967207516225564) (lf 878300893987373086) (lf 999883785980477466) (lf 10625756967207516225564)) (node (lf 1153027620231119008) (lf 1026937272937513044) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1621353597059760168) (lf 1080958479843557416) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3195139) (lf 98416625844250) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1543577607) (lf 3522875) (lf 140746079264848) (lf 1543577607)) (node (lf 7315267629) (lf 1135009370007896122) (lf 999920069864292400) (lf 7315267629)) (node (lf 696403) (lf 9298122867041077215256) (lf 696403) (lf 696403)) (node (lf 9372026984762366017742) (lf 9371909854331165917228) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1269907) (lf 3506547) (lf 8191345235418162102280) (lf 1269907)) (node (lf 2023591) (lf 131956831969382) (lf 1071977664975962192) (lf 2023591)) (node (lf 1135030266232520908) (lf 864793387331960860) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8658034793) (lf 9150611983537613340730) (lf 8658034793) (lf 8658034793))) (node (node (lf 51129237069837) (lf 774702708119928856) (lf 1152998479011381260) (lf 51129237069837)) (node (lf 1135011022429913260) (lf 864785696119324716) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6913040483) (lf 8264925058224903012382) (lf 6913040483) (lf 6913040483)) (node (lf 141304358756543) (lf 1117024664419237990) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1008911880453079184) (lf 1134993976845107230) (lf 891800691847594016) (lf 1008911880453079184)) (node (lf 8486466157489772093634) (lf 1135043455203901560) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835899561) (lf 9297969753449839362088) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293453) (lf 98417028759584) (lf 3293453) (lf 3293453)))) (node (node (node (lf 84122371432583) (lf 3260743) (lf 8117197971152999383048) (lf 84122371432583)) (node (lf 7449485359) (lf 1144019867797536832) (lf 8117459208518689669180) (lf 7449485359)) (node (lf 9076798001593970114710) (lf 954849988058529820) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 111830139851395718072385586) (lf 8486340039101441851438) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2080579607) (lf 3359103) (lf 6936669403027247153164) (lf 2080579607)) (node (lf 12416622745) (lf 864774701003046936) (lf 8707908158857985982556) (lf 12416622745)) (node (lf 140202833862871) (lf 136352864600092) (lf 140202833862871) (lf 140202833862871)) (node (lf 16980599003) (lf 1144046259633373248) (lf 16980599003) (lf 16980599003))) (node (node (lf 2080595991) (lf 131954482806808) (lf 720660605996105754) (lf 2080595991)) (node (lf 17114341567) (lf 864790094165835828) (lf 17114341567) (lf 17114341567)) (node (lf 130307766132963) (lf 900825489194090526) (lf 130307766132963) (lf 130307766132963)) (node (lf 70926889590849) (lf 135798813491208) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 11342766243) (lf 878307491996762156) (lf 891800692518862880) (lf 11342766243)) (node (lf 1679555) (lf 1134990677302804504) (lf 1679555) (lf 1679555)) (node (lf 8255299691) (lf 1026930677478359080) (lf 8255299691) (lf 8255299691)) (node (lf 3277083) (lf 120958292295728) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7379454317793767399556) (lf 3178845) (lf 720650712538939400) (lf 7379454317793767399556)) (node (lf 11215908654132681343016) (lf 1008922877850550356) (lf 9445723861019995635772) (lf 11215908654132681343016)) (node (lf 6376087579) (lf 1035920280117379100) (lf 6376087579) (lf 6376087579)) (node (lf 9224480056518695862450) (lf 1117024660661141550) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3825475609) (lf 107213927612460) (lf 8707583855704349605900) (lf 3825475609)) (node (lf 1126003273486450842) (lf 16107307036) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9371950412022486253726) (lf 1035951066443415580) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 114852675792889672658288700) (lf 1117018065336205412) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8191210140627843104918) (lf 117660831105052) (lf 1062934181702926362) (lf 8191210140627843104918)) (node (lf 96716463925156082222497824) (lf 963875883037933632) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 128108608643239) (lf 8486511167091189219358) (lf 128108608643239) (lf 128108608643239)) (node (lf 141304224751841) (lf 135799081926668) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 3825541129) (lf 878307492130979886) (lf 9445723845626832846880) (lf 3825541129)) (node (lf 15906480269) (lf 8486258962213521129496) (lf 15906480269) (lf 15906480269)) (node (lf 139104396091627) (lf 9150620980841263448104) (lf 139104396091627) (lf 139104396091627)) (node (lf 3195173) (lf 140746079264816) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204363) (lf 3506485) (lf 120952453726259) (lf 1204363)) (node (lf 401453) (lf 864793392365174842) (lf 990900775847247920) (lf 401453)) (node (lf 184724396580942) (lf 8265006119719660945432) (lf 184724396580942) (lf 184724396580942)) (node (lf 13503584176538450182222) (lf 1008916279237279788) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 148439304618014) (lf 3195245) (lf 891787498379329544) (lf 148439304618014)) (node (lf 1515699) (lf 1117015865977405536) (lf 9445723866517553774662) (lf 1515699)) (node (lf 12839492374438441861204) (lf 1008901980485435420) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16443547829) (lf 1008916280176803898) (lf 16443547829) (lf 16443547829))) (node (node (lf 10404369013426366930962) (lf 16107307147) (lf 891789697402585100) (lf 10404369013426366930962)) (node (lf 106115557187757) (lf 810740301567524904) (lf 106115557187757) (lf 106115557187757)) (node (lf 8657838113) (lf 900812295054360606) (lf 8657838113) (lf 8657838113)) (node (lf 9445872513900345000124) (lf 1080990368768245846) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 106113677910169) (lf 109961767116830) (lf 1153006175592775706) (lf 106113677910169)) (node (lf 1859779) (lf 1008923973939626070) (lf 1859779) (lf 1859779)) (node (lf 128108608659657) (lf 8264925063722461151272) (lf 128108608659657) (lf 128108608659657)) (node (lf 3326211) (lf 84667764465690) (lf 3326211) (lf 3326211)))) (node (node (node (lf 319495) (lf 3440961) (lf 1071977664975962163) (lf 319495)) (node (lf 4094009357) (lf 963877535526600768) (lf 1153042459476590640) (lf 4094009357)) (node (lf 14832804051) (lf 9298167903037351002136) (lf 14832804051) (lf 14832804051)) (node (lf 9372026984762097385646) (lf 1080989266438029356) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12147957907) (lf 3408249) (lf 9445723832432693313544) (lf 12147957907)) (node (lf 4362543157) (lf 136355549569144) (lf 1071978764487606352) (lf 4362543157)) (node (lf 53332690034719) (lf 131953878056988) (lf 53332690034719) (lf 53332690034719)) (node (lf 1153058410315284712) (lf 1135039059975962682) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 51131384602653) (lf 837753102903230488) (lf 8781641047976964751372) (lf 51131384602653)) (node (lf 4362592303) (lf 1008900884195442732) (lf 4362592303) (lf 4362592303)) (node (lf 15504007331) (lf 900818892124225566) (lf 15504007331) (lf 15504007331)) (node (lf 9445881521099734106302) (lf 1144050660901109880) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 3557138473) (lf 109964250382376) (lf 1044923081459892256) (lf 3557138473)) (node (lf 8486466157489704943750) (lf 756688302966538264) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835670185) (lf 7822257249148155150376) (lf 136904835670185) (lf 136904835670185)) (node (lf 3244303) (lf 1071944679626792992) (lf 3244303) (lf 3244303)))) (node (node (node (lf 84122371432581) (lf 3195211) (lf 8781280757807751200776) (lf 84122371432581)) (node (lf 516143) (lf 123158725222496) (lf 8781541995173441486908) (lf 516143)) (node (lf 8120967255) (lf 131951998779420) (lf 8120967255) (lf 8120967255)) (node (lf 2007251) (lf 1008916279371497518) (lf 2007251) (lf 2007251))) (node (node (lf 5838725143) (lf 3539327) (lf 8191048000041778364428) (lf 5838725143)) (node (lf 16711688377) (lf 1134990678645768216) (lf 9445804943405474496604) (lf 16711688377)) (node (lf 140202833862815) (lf 131955623100444) (lf 140202833862815) (lf 140202833862815)) (node (lf 17114816699) (lf 131955624050772) (lf 17114816699) (lf 17114816699))) (node (node (lf 6375596055) (lf 1144021517937393688) (lf 8117288053041151606810) (lf 6375596055)) (node (lf 12819226783) (lf 1116991673299042356) (lf 12819226783) (lf 12819226783)) (node (lf 129757943210210) (lf 963880282023968798) (lf 129757943210210) (lf 129757943210210)) (node (lf 14167680482238421270592) (lf 1153057303420731400) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 11745419427) (lf 1008913530458210348) (lf 8781541979780278698016) (lf 11745419427)) (node (lf 1695939) (lf 6862900447727854010392) (lf 1695939) (lf 1695939)) (node (lf 16040960235) (lf 1135017068535447592) (lf 16040960235) (lf 16040960235)) (node (lf 3440925) (lf 127550328561712) (lf 3440925) (lf 3440925)))) (node (node (node (lf 147337511141389) (lf 3293533) (lf 891787497708060680) (lf 147337511141389)) (node (lf 1466419) (lf 1135023663659057236) (lf 9445732868219250393148) (lf 1466419)) (node (lf 16846135515) (lf 783720896249823260) (lf 16846135515) (lf 16846135515)) (node (lf 8121131093) (lf 8264979113515059462196) (lf 8121131093) (lf 8121131093))) (node (node (lf 88520954929289) (lf 102264246198330) (lf 891789696731316236) (lf 88520954929289)) (node (lf 35738222026781) (lf 756691608480841758) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010329693) (lf 1144037459110920220) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224768221) (lf 1117019164847833190) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 1318945) (lf 126453166161948) (lf 846761397710192666) (lf 1318945)) (node (lf 96718788228421268019740704) (lf 1116998270368809024) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 131407143526599) (lf 9371954882630858309662) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304224555201) (lf 1044912086343639052) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 128104447402121) (lf 1026916381881040942) (lf 9445732852826087604256) (lf 128104447402121)) (node (lf 6376005711) (lf 6862972505321892069400) (lf 6376005711) (lf 6376005711)) (node (lf 132507057823949) (lf 900815594528817196) (lf 132507057823949) (lf 132507057823949)) (node (lf 3424553) (lf 103366106153020) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1597587) (lf 3424567) (lf 135805256138832) (lf 1597587)) (node (lf 499757) (lf 954870335869190202) (lf 1071965570347876400) (lf 499757)) (node (lf 6107586579) (lf 131954818351128) (lf 6107586579) (lf 6107586579)) (node (lf 132507192090855) (lf 1144024268058640428) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 87970662154376) (lf 3342701) (lf 8781541966586139164680) (lf 87970662154376)) (node (lf 2023609) (lf 1144037463741677664) (lf 9445732873716808532038) (lf 2023609)) (node (lf 12839492374438441811996) (lf 1135002771930857500) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1040503) (lf 1080980471284400186) (lf 1040503) (lf 1040503))) (node (node (lf 981871590588432522) (lf 138548129915004) (lf 8707754992490189996044) (lf 981871590588432522)) (node (lf 139100906021037) (lf 954855489643642920) (lf 139100906021037) (lf 139100906021037)) (node (lf 141302345490593) (lf 900814494077648926) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023726687) (lf 1117024664016584800) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 123708011454623) (lf 963877533244899358) (lf 8781641055673546145818) (lf 123708011454623)) (node (lf 21744091220) (lf 131956428898400) (lf 21744091220) (lf 21744091220)) (node (lf 132506789404841) (lf 9297942731852075089960) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178761) (lf 990890334647713818) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355786375) (lf 3195205) (lf 1153049059969204328) (lf 13355786375)) (node (lf 130304812884109) (lf 1026927930309902400) (lf 1153043558988234800) (lf 130304812884109)) (node (lf 6376054855) (lf 9150620972045170425880) (lf 6376054855) (lf 6376054855)) (node (lf 141303419363561) (lf 7084360467899201519662) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14295670937) (lf 3539321) (lf 9445732839631948070920) (lf 14295670937)) (node (lf 4362543145) (lf 1135043454868357240) (lf 1153049056546455632) (lf 4362543145)) (node (lf 69825498701855) (lf 1008911876090232860) (lf 69825498701855) (lf 69825498701855)) (node (lf 1153058410315186360) (lf 1144024269400817728) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10478164998020239958028) (lf 954870333587488792) (lf 8781650055176219508748) (lf 10478164998020239958028)) (node (lf 4228341791) (lf 1135001673762045996) (lf 4228341791) (lf 4228341791)) (node (lf 7315693667) (lf 9150395795362336374814) (lf 7315693667) (lf 7315693667)) (node (lf 2105473) (lf 630578722608611336) (lf 2105473) (lf 2105473))) (node (node (lf 160532187676712) (lf 131954482937896) (lf 7305757417884556427296) (lf 160532187676712)) (node (lf 127556839325832) (lf 864774695634042904) (lf 127556839325832) (lf 127556839325832)) (node (lf 9150634525732254580904) (lf 9150422822457658785832) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3391763) (lf 108856349188144) (lf 3391763) (lf 3391763)))) (node (node (node (lf 110511187435657) (lf 3342667) (lf 6936669400828223897608) (lf 110511187435657)) (node (lf 15973343398) (lf 126457260564582) (lf 1044938474622943292) (lf 15973343398)) (node (lf 6510256153) (lf 774711497837576220) (lf 6510256153) (lf 6510256153)) (node (lf 2023635) (lf 8486511175887282241582) (lf 2023635) (lf 2023635))) (node (node (lf 14429642899) (lf 107212585435160) (lf 9445426597056309575692) (lf 14429642899)) (node (lf 1531963) (lf 94567664025628) (lf 9445804944504986124382) (lf 1531963)) (node (lf 140202699579599) (lf 1008923970718318620) (lf 140202699579599) (lf 140202699579599)) (node (lf 2072701) (lf 1117010368754810966) (lf 2072701) (lf 2072701))) (node (node (lf 105014166282395) (lf 102263909990428) (lf 8781370839695903424538) (lf 105014166282395)) (node (lf 35738356162593) (lf 109963646206010) (lf 35738356162593) (lf 35738356162593)) (node (lf 1892455) (lf 1117002669354844190) (lf 1892455) (lf 1892455)) (node (lf 141304359002305) (lf 98415686320140) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 15503515783) (lf 131952939196460) (lf 1044923081460154400) (lf 15503515783)) (node (lf 1794243) (lf 8264852997332330070040) (lf 1794243) (lf 1794243)) (node (lf 16846282987) (lf 9298113868637915480104) (lf 16846282987) (lf 16846282987)) (node (lf 3408159) (lf 129754385449008) (lf 3408159) (lf 3408159)))) (node (node (node (lf 147337511141389) (lf 3277151) (lf 1044909887320358920) (lf 147337511141389)) (node (lf 1482931) (lf 1026938372113596502) (lf 9445795918614033694780) (lf 1482931)) (node (lf 14967070875) (lf 1008900880973791260) (lf 14967070875) (lf 14967070875)) (node (lf 8389566517) (lf 900825490670485556) (lf 8389566517) (lf 8389566517))) (node (node (lf 101715631349897) (lf 13422952587) (lf 1044912086343614476) (lf 101715631349897)) (node (lf 33539064438813) (lf 864777999537930270) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510338081) (lf 1144039658134208540) (lf 6510338081) (lf 6510338081)) (node (lf 141304224719085) (lf 139654084493438) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 35736342749209) (lf 138547794247708) (lf 8781496940485470027802) (lf 35736342749209)) (node (lf 141300197744801) (lf 123158725263456) (lf 141300197744801) (lf 141300197744801)) (node (lf 9076843046387410583718) (lf 9298194927933650157598) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141303419248833) (lf 1062947927746248716) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 127554691580040) (lf 1116999921649516590) (lf 8781713116566119088160) (lf 127554691580040)) (node (lf 7449731143) (lf 7896017195049270280216) (lf 7449731143) (lf 7449731143)) (node (lf 132507057627309) (lf 9150368781461153497132) (lf 132507057627309) (lf 132507057627309)) (node (lf 3260715) (lf 999902477677985843) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 1138821) (lf 3244337) (lf 108857020432435) (lf 1138821)) (node (lf 7181131823) (lf 1008913530995081268) (lf 990895278289027120) (lf 7181131823)) (node (lf 14966972615) (lf 900822190256504856) (lf 14966972615) (lf 14966972615)) (node (lf 9298240007368015970476) (lf 7896044227642150830124) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 918828891648401546) (lf 3408231) (lf 846751502105542664) (lf 918828891648401546)) (node (lf 11363716799950966136882) (lf 1144031962425442390) (lf 1062958370958999622) (lf 11363716799950966136882)) (node (lf 53332555816989) (lf 1144008871808172060) (lf 53332555816989) (lf 53332555816989)) (node (lf 16712114405) (lf 8486511179185817124916) (lf 16712114405) (lf 16712114405))) (node (node (lf 32437539397651) (lf 117660831580246) (lf 846753701128798220) (lf 32437539397651)) (node (lf 68723839311925) (lf 1026907586123563038) (lf 68723839311925) (lf 68723839311925)) (node (lf 8657838173) (lf 138554572242972) (lf 8657838173) (lf 8657838173)) (node (lf 141304224522429) (lf 9150593983432754987092) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 53330676293661) (lf 783713205909569566) (lf 8560181047596826542106) (lf 53330676293661)) (node (lf 1153027620231151800) (lf 138551888052348) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 66527500754985) (lf 6862963506918730334248) (lf 66527500754985) (lf 66527500754985)) (node (lf 9482770504547611443392) (lf 1153057303689166860) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1155205) (lf 3391803) (lf 130849870561360) (lf 1155205)) (node (lf 7315234829) (lf 131954483085370) (lf 129749620490288) (lf 7315234829)) (node (lf 14430134419) (lf 9150539907251877609496) (lf 14430134419) (lf 14430134419)) (node (lf 140203907735759) (lf 9371900847131911159852) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1204243) (lf 3482023) (lf 1062924286098538504) (lf 1204243)) (node (lf 1564823) (lf 1135032459752079460) (lf 999920069864292432) (lf 1564823)) (node (lf 9298167940976811344076) (lf 1026919677798285340) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2023655) (lf 8486511182484352008250) (lf 2023655) (lf 2023655))) (node (node (lf 33537319477275) (lf 107212584484888) (lf 1044912086343876620) (lf 33537319477275)) (node (lf 864795044787683500) (lf 783720902826508332) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1153045214564941984) (lf 6862972508620426952734) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358985951) (lf 9150621013826612281444) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 864779649745617040) (lf 131954482855966) (lf 8781713113267584204826) (lf 864779649745617040)) (node (lf 12027736550504854511622) (lf 136355549151352) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 132506789388489) (lf 8486313014205142695976) (lf 132506789388489) (lf 132506789388489)) (node (lf 3195149) (lf 846775146974248992) (lf 3195149) (lf 3195149)))) (node (node (node (lf 145137145552902) (lf 3162439) (lf 6936606350433440595976) (lf 145137145552902)) (node (lf 129754989961356) (lf 1116999922857476160) (lf 1153051255569743920) (lf 129754989961356)) (node (lf 1108007568553951382) (lf 837756396002066460) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140753663525096) (lf 7822257252446690033710) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 116560313335940) (lf 3416479) (lf 9445804897225986129928) (lf 116560313335940)) (node (lf 8120639513) (lf 1144052856904466556) (lf 8707863122861712195676) (lf 8120639513)) (node (lf 105784551419033653416149022) (lf 125357748158492) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8255266875) (lf 9371954901322555981888) (lf 8255266875) (lf 8255266875))) (node (node (lf 52229017165847) (lf 1026904287253135384) (lf 8781713105571002810380) (lf 52229017165847)) (node (lf 12953575611) (lf 1008901983707070510) (lf 12953575611) (lf 12953575611)) (node (lf 7852630117) (lf 8412553054010376405022) (lf 7852630117) (lf 7852630117)) (node (lf 70927023808577) (lf 846775145363636232) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 3154452519) (lf 837764098019508268) (lf 8707709967489032486944) (lf 3154452519)) (node (lf 876635) (lf 1035911484024258584) (lf 876635) (lf 876635)) (node (lf 7315742819) (lf 1080969474959999016) (lf 7315742819) (lf 7315742819)) (node (lf 3162395) (lf 7986610224) (lf 3162395) (lf 3162395)))) (node (node (node (lf 7379454313395251101828) (lf 3293521) (lf 8707556831907562078216) (lf 7379454313395251101828)) (node (lf 35737416622121) (lf 139651400097918) (lf 8560280145480326545468) (lf 35737416622121)) (node (lf 6241869907) (lf 954855485616750620) (lf 6241869907) (lf 6241869907)) (node (lf 1859795) (lf 1080990366083891246) (lf 1859795) (lf 1859795))) (node (node (lf 1253401) (lf 92368641548328) (lf 8117288045344570212364) (lf 1253401)) (node (lf 855787295844221082) (lf 116557896908828) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9371954918371161194654) (lf 1135024762163740700) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 68726792364093) (lf 1144037464077221984) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 122608365592731) (lf 116557561364508) (lf 990876586591256602) (lf 122608365592731)) (node (lf 70922862567457) (lf 1135009370343440442) (lf 70922862567457) (lf 70922862567457)) (node (lf 108203214782563847118569510) (lf 8265105202209998159902) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 141304358904001) (lf 76971183071244) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 3825606697) (lf 810743599766863918) (lf 8560280130087163756576) (lf 3825606697)) (node (lf 8634058124478226382986) (lf 6641584554839210524696) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1639378441399517228) (lf 1080989266169593896) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3277089) (lf 135805658841136) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1138823) (lf 3391797) (lf 1062958375723958342) (lf 1138823)) (node (lf 163834346553388) (lf 1116999922052169780) (lf 1071960072789655600) (lf 163834346553388)) (node (lf 184724396580942) (lf 8486340027006813945880) (lf 184724396580942) (lf 184724396580942)) (node (lf 69826438324327) (lf 8265006130714777223212) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 148437157003270) (lf 3211625) (lf 8707709954294892953608) (lf 148437157003270)) (node (lf 466967) (lf 1035951072684589152) (lf 8560280150977884684358) (lf 466967)) (node (lf 53332555767837) (lf 109962840096796) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980549845) (lf 9298276004821570879540) (lf 16980549845) (lf 16980549845))) (node (node (lf 10404224882845128286226) (lf 125357412974692) (lf 8707709956493916209164) (lf 10404224882845128286226)) (node (lf 68723570810909) (lf 1144001176435408926) (lf 68723570810909) (lf 68723570810909)) (node (lf 70925010313249) (lf 6346436652957855711262) (lf 70925010313249) (lf 70925010313249)) (node (lf 139104127525053) (lf 1144046260975550548) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10625756967207516225560) (lf 837756401438113822) (lf 1044919782925271066) (lf 10625756967207516225560)) (node (lf 1153027620096901280) (lf 131955623592020) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 1621361843598295080) (lf 9371720700947792756776) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3227907) (lf 135800021188634) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 140754065293392) (lf 2617319431)) (node (lf 33538393350157) (lf 1144021520219095098) (lf 1044956066809086000) (lf 33538393350157)) (node (lf 6241820755) (lf 8412724187497681911832) (lf 6241820755) (lf 6241820755)) (node (lf 9372026984762366017710) (lf 1080987067414741036) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1728659) (lf 3539315) (lf 8560280116893024223240) (lf 1728659)) (node (lf 2023575) (lf 1117019164512288870) (lf 1153042459476590672) (lf 2023575)) (node (lf 1135028616763703500) (lf 954865381221548060) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 113643749955258445950943288) (lf 1080990366889197626) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51131384569883) (lf 878296495538143256) (lf 8191345237617185357836) (lf 51131384569883)) (node (lf 1135012671898681516) (lf 109962706681900) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 7181492323) (lf 8486285987109820284958) (lf 7181492323) (lf 7181492323)) (node (lf 140204578824415) (lf 1135039062928752742) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1008911880453030032) (lf 1144001176099864606) (lf 87966299324448) (lf 1008911880453030032)) (node (lf 7896134315035445444742) (lf 1144050654458658936) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803273) (lf 9371756729744811786280) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326221) (lf 87968916832288) (lf 3326221) (lf 3326221)))) (node (node (node (lf 110510650499207) (lf 3293511) (lf 8190984947447971807240) (lf 110510650499207)) (node (lf 3288719399) (lf 1144021520621748288) (lf 8191246184813662093372) (lf 3288719399)) (node (lf 6510272597) (lf 963857187447488540) (lf 6510272597) (lf 6510272597)) (node (lf 2023669) (lf 9150422825756193669166) (lf 2023669) (lf 2023669))) (node (node (lf 5838675991) (lf 3383707) (lf 7305604284502109274124) (lf 5838675991)) (node (lf 16711622837) (lf 109961364504600) (lf 8781695135152958406748) (lf 16711622837)) (node (lf 123710025162911) (lf 138551887888412) (lf 123710025162911) (lf 123710025162911)) (node (lf 16980598971) (lf 9298276011418640646208) (lf 16980598971) (lf 16980598971))) (node (node (lf 52228882915351) (lf 1116976279800709144) (lf 6936696432321592819738) (lf 52228882915351)) (node (lf 12819325103) (lf 954862086713409588) (lf 12819325103) (lf 12819325103)) (node (lf 134706081112293) (lf 7822284265248361283614) (lf 134706081112293) (lf 134706081112293)) (node (lf 70926889394241) (lf 1062947927477813256) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 11745435815) (lf 109964250415148) (lf 8117459193125526880288) (lf 11745435815)) (node (lf 1794253) (lf 6198817661073102192664) (lf 1794253) (lf 1794253)) (node (lf 909419) (lf 1035937876733116456) (lf 909419) (lf 909419)) (node (lf 3326235) (lf 120954265763888) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1155211) (lf 3195229) (lf 8707583853505326350344) (lf 1155211)) (node (lf 1369121227842879528) (lf 1026937272601968724) (lf 8560289152679581302844) (lf 1369121227842879528)) (node (lf 8255135771) (lf 131952669949980) (lf 8255135771) (lf 8255135771)) (node (lf 2007157) (lf 1144046258425413678) (lf 2007157) (lf 2007157))) (node (node (lf 10330428900450345598984) (lf 95667176431662) (lf 8781370831999322030092) (lf 10330428900450345598984)) (node (lf 1126004372998078618) (lf 136349106503708) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1843297) (lf 131956428505116) (lf 1843297) (lf 1843297)) (node (lf 114852565098911132447113276) (lf 1135032463845720164) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 999903581619609754) (lf 123154631229468) (lf 1071941381091885082) (lf 999903581619609754)) (node (lf 96718788228421268288241712) (lf 1008911879311720512) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 131407277777095) (lf 1080987066475216926) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304224751809) (lf 990890333708189708) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 7046766601) (lf 109964250431534) (lf 8560289137286418513952) (lf 7046766601)) (node (lf 129757137707148) (lf 1080956279746527256) (lf 129757137707148) (lf 129757137707148)) (node (lf 132507057873069) (lf 1117024660258488360) (lf 132507057873069) (lf 132507057873069)) (node (lf 3227941) (lf 140754065293360) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335435) (lf 3522869) (lf 120958292295760) (lf 1335435)) (node (lf 4094042157) (lf 878307492936286266) (lf 999907975236206640) (lf 4094042157)) (node (lf 22549364817) (lf 9298023787849274884120) (lf 22549364817) (lf 22549364817)) (node (lf 13503516619794991923246) (lf 1026930677746794540) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1216014783430770694) (lf 3244397) (lf 8117459179931387346952) (lf 1216014783430770694)) (node (lf 1564857) (lf 1135030260728823904) (lf 8560289158177139441734) (lf 1564857)) (node (lf 12839366271999406669852) (lf 1026916379263352860) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16443416757) (lf 1117002671233892410) (lf 16443416757) (lf 16443416757))) (node (node (lf 10404369013426501148690) (lf 16107724944) (lf 8117459182130410602508) (lf 10404369013426501148690)) (node (lf 139101174472891) (lf 837761899331797032) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010214945) (lf 7822176178857304195102) (lf 70925010214945) (lf 70925010214945)) (node (lf 9445872513899808129212) (lf 9150612004428334268512) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 123705863954585) (lf 109964250300446) (lf 8191345245313766752282) (lf 123705863954585)) (node (lf 21744091220) (lf 131955757809750) (lf 21744091220) (lf 21744091220)) (node (lf 128108608659625) (lf 8412499016312405999656) (lf 128108608659625) (lf 128108608659625)) (node (lf 3514795) (lf 98416626106394) (lf 3514795) (lf 3514795)))) (node (node (node (lf 581639) (lf 3522881) (lf 1112516666208354398) (lf 581639)) (node (lf 7315365933) (lf 1008911878976176192) (lf 1044957166320730160) (lf 7315365933)) (node (lf 16443482325) (lf 8486529178191163850776) (lf 16443482325) (lf 16443482325)) (node (lf 9372022478413690945710) (lf 1144046258291195948) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14295441555) (lf 3424633) (lf 8560289124092278980616) (lf 14295441555)) (node (lf 3825639465) (lf 138554572365948) (lf 1153043558988234832) (lf 3825639465)) (node (lf 69825498701911) (lf 1116994970222805020) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445854497302812360888) (lf 1144046259230720058) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51131384569869) (lf 878304192119652376) (lf 9445723834631716569100) (lf 51131384569869)) (node (lf 4362592287) (lf 1026915282704957484) (lf 4362592287) (lf 4362592287)) (node (lf 8634112179769926238370) (lf 8264952079822667284510) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 9445881521099733975230) (lf 1144052859924365436) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6778363945) (lf 1008913530189774888) (lf 1062937480237809696) (lf 6778363945)) (node (lf 128106595147913) (lf 783709901133414424) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579048063176) (lf 8264979106917989695528) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3260687) (lf 103358119960624) (lf 3260687) (lf 3260687)))) (node (node (node (lf 110510650499205) (lf 3244363) (lf 9445363544462503018504) (lf 110510650499205)) (node (lf 909359) (lf 123158725681248) (lf 9445624781828193304636) (lf 909359)) (node (lf 6510272537) (lf 1116979577059786780) (lf 6510272537) (lf 6510272537)) (node (lf 2007219) (lf 131954818531374) (lf 2007219) (lf 2007219))) (node (node (lf 10268893331) (lf 3277185) (lf 8559982881516640485388) (lf 10268893331)) (node (lf 12416524441) (lf 1143997877900525592) (lf 8707908159957497610334) (lf 12416524441)) (node (lf 140202699612375) (lf 1117009263874179100) (lf 140202699612375) (lf 140202699612375)) (node (lf 16846250171) (lf 1135023667752697940) (lf 16846250171) (lf 16846250171))) (node (node (lf 6375858207) (lf 86870746972188) (lf 8191075029336124031002) (lf 6375858207)) (node (lf 17114325167) (lf 1135006071808557108) (lf 17114325167) (lf 17114325167)) (node (lf 134155989721314) (lf 1008916278297755678) (lf 134155989721314) (lf 134155989721314)) (node (lf 14167680482238152835136) (lf 806229005090111500) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 15503515811) (lf 1026915282369413164) (lf 9445624766435030515744) (lf 15503515811)) (node (lf 1794255) (lf 900806797093486616) (lf 1794255) (lf 1794255)) (node (lf 15906726115) (lf 1144024267790204968) (lf 15906726115) (lf 15906726115)) (node (lf 3490077) (lf 127551335628848) (lf 3490077) (lf 3490077)))) (node (node (node (lf 17985404941) (lf 3342685) (lf 74772159791112) (lf 17985404941)) (node (lf 434227) (lf 1135023667417153620) (lf 8707908141265799938108) (lf 434227)) (node (lf 14832853147) (lf 837764092583575580) (lf 14832853147) (lf 14832853147)) (node (lf 8121131061) (lf 8486340042399976734772) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805780617) (lf 107214867136570) (lf 76971183046668) (lf 10805780617)) (node (lf 68723839311931) (lf 774706006990356510) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690051105) (lf 1035953265466703900) (lf 53332690051105) (lf 53332690051105)) (node (lf 139105067180253) (lf 1144040762612105318) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 18144022470681) (lf 16107724828) (lf 8117414153830718210074) (lf 18144022470681)) (node (lf 96718788228420168508112928) (lf 1135012668878323776) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 131407143297191) (lf 9150611968144450551838) (lf 131407143297191) (lf 131407143297191)) (node (lf 141303956250849) (lf 1044933529236733964) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 128105521160329) (lf 131953073414190) (lf 8707908125872637149216) (lf 128105521160329)) (node (lf 7449747535) (lf 6862999526919656341528) (lf 7449747535) (lf 7449747535)) (node (lf 132507057823917) (lf 8264925065921484406828) (lf 132507057823917) (lf 132507057823917)) (node (lf 3162411) (lf 103362079621180) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597603) (lf 3473719) (lf 129754385449040) (lf 1597603)) (node (lf 368653) (lf 963877535123947578) (lf 1153030364848504880) (lf 368653)) (node (lf 12470404365078758055954) (lf 1117002668952191000) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 140203907735787) (lf 7896161321232462676012) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9731932296) (lf 3211631) (lf 9445624753240890982408) (lf 9731932296)) (node (lf 1564851) (lf 131956697292900) (lf 8707908146763358076998) (lf 1564851)) (node (lf 123709890978005) (lf 837768490630152220) (lf 123709890978005) (lf 123709890978005)) (node (lf 974951) (lf 9150539925943575281722) (lf 974951) (lf 974951))) (node (node (lf 981886983952621706) (lf 138551552508028) (lf 8781541968785162420236) (lf 981886983952621706)) (node (lf 106115557138605) (lf 1008898685172187176) (lf 106115557138605) (lf 106115557138605)) (node (lf 141302345474209) (lf 7822194193255813709854) (lf 141302345474209) (lf 141302345474209)) (node (lf 115457138711704186634747998) (lf 1135039062526099552) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 106113677861009) (lf 1008893187278503966) (lf 8560289133987883630618) (lf 106113677861009)) (node (lf 1630279) (lf 1117015862554853472) (lf 1630279) (lf 1630279)) (node (lf 136904835915977) (lf 9371729708147047514152) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211529) (lf 1112511164086730778) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355901063) (lf 3227973) (lf 1153057309863182440) (lf 13355901063)) (node (lf 12617883788) (lf 1035935129564659776) (lf 1062977062656868400) (lf 12617883788)) (node (lf 122609976631495) (lf 9298194924635115274264) (lf 122609976631495) (lf 122609976631495)) (node (lf 141303419347177) (lf 8264952088618760306734) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 98966248243332) (lf 3187075) (lf 8707908112678497615880) (lf 98966248243332)) (node (lf 4362543129) (lf 1135043458626453624) (lf 1071986461069115472) (lf 4362543129)) (node (lf 52232909938719) (lf 131954280759324) (lf 52232909938719) (lf 52232909938719)) (node (lf 2056315) (lf 8265105220901695832128) (lf 2056315) (lf 2056315))) (node (node (lf 1302559) (lf 963853892469833752) (lf 9445732841830971326476) (lf 1302559)) (node (lf 8523341883) (lf 1144008873016803372) (lf 8523341883) (lf 8523341883)) (node (lf 827491) (lf 9297969747952281223198) (lf 827491) (lf 827491)) (node (lf 70927023841401) (lf 806232303356608520) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1315106070263595048) (lf 1116999921246863400) (lf 846764696245076000) (lf 1315106070263595048)) (node (lf 127556839325832) (lf 954846689523630104) (lf 127556839325832) (lf 127556839325832)) (node (lf 9150666052579047833768) (lf 9297996775047603634216) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3490067) (lf 108863664209968) (lf 3490067) (lf 3490067)))) (node (node (node (lf 110512261177481) (lf 3178833) (lf 7305604282303086018568) (lf 110512261177481)) (node (lf 15973466287) (lf 16107765955) (lf 1062952873400860732) (lf 15973466287)) (node (lf 8120868889) (lf 810740295393411100) (lf 8120868889) (lf 8120868889)) (node (lf 2023603) (lf 1080987067548958766) (lf 2023603) (lf 2023603))) (node (node (lf 10671546503) (lf 9664815132) (lf 720652909414711308) (lf 10671546503)) (node (lf 4094124059) (lf 95667175669788) (lf 9445795942803289505896) (lf 4094124059)) (node (lf 140202699579551) (lf 1026938369496236060) (lf 140202699579551) (lf 140202699579551)) (node (lf 68727732019293) (lf 1144031966519083094) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 122606352326811) (lf 105562444922908) (lf 9445453626350655242266) (lf 122606352326811)) (node (lf 70922862583857) (lf 954865385248292922) (lf 70922862583857) (lf 70922862583857)) (node (lf 61029942616135) (lf 1135017067864358942) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304358969585) (lf 135799081664524) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 8486285992611741450374) (lf 131954482970668) (lf 1062937480238071840) (lf 8486285992611741450374)) (node (lf 1925315) (lf 8412426949922274918424) (lf 1925315) (lf 1925315)) (node (lf 1126030764565946594) (lf 8265105207707556298792) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3440927) (lf 129750358917168) (lf 3440927) (lf 3440927)))) (node (node (node (lf 95117487743109) (lf 3318163) (lf 1062924286098276360) (lf 95117487743109)) (node (lf 1532083) (lf 1026938375871692886) (lf 9445804925813288452156) (lf 1532083)) (node (lf 14698569883) (lf 1026915279751708700) (lf 14698569883) (lf 14698569883)) (node (lf 7852564565) (lf 8265006135112823734324) (lf 7852564565) (lf 7852564565))) (node (node (lf 828750302635278472) (lf 13423370384) (lf 1062926485121531916) (lf 828750302635278472)) (node (lf 68723570860077) (lf 109961767157790) (lf 68723570860077) (lf 68723570860077)) (node (lf 70925010329681) (lf 131956831207452) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224719069) (lf 1144050658216755320) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 53328528793625) (lf 138551552344092) (lf 9445579727140221845530) (lf 53328528793625)) (node (lf 106115557171361) (lf 125357748519012) (lf 106115557171361) (lf 106115557171361)) (node (lf 9076870067985174806694) (lf 1117024659587399710) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 9482770506747171700960) (lf 1071933684510515212) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 127555698237576) (lf 1135014320159031342) (lf 9445795903220870905888) (lf 127555698237576)) (node (lf 647239) (lf 8264952076524132401176) (lf 647239) (lf 647239)) (node (lf 139104127590573) (lf 9297942734051098345516) (lf 139104127590573) (lf 139104127590573)) (node (lf 3309867) (lf 999902479355985980) (lf 3309867) (lf 3309867)))))))
set_option maxRecDepth 524288 in
private def p38857 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bc04f8fef00ba48ac494850508c2115c22e92351352266c4cc86890d7210d435a829b076e11229eac06f013d4f4e282922a932b01d44ca53d18142238a9e7c34b071a0a6c0b4407580ea4f1a9e6c92d00ed4d162da9344a79703849e453c7a78e237a9e4c42108914f1e038917100de440c1f183d3025604b49e39211246a1c3c25492470856089c4b5c079125b0e6438fc7af105e211203ac07122e201bc8818fef000e005403a871f025604940969211237648d4387870d032602fc92383250512089c35c89d313c21184496471f827e3fb47f484bb02ea06640c9892512be0afc38f88c10f664f342adc091012a00d4019855a8e3f01bc88187a700ed12ee03780a086e70d5412c82ab02d1081642588b10f6901d69e393cb1fda0f8c1e98981095a25bc4be86c1246a25ac07084bb096601d4202871f119a233c2848831237606640c9895f124a0ce415f837480eb4f1c9e5898112d6038425d84b300e245c41e983e3095a48d4235806f220625f4360813f1fda3fac03a83c90b9e1c7c46688cf106208144ae811306a21f34173816911420bc40ba81990f6e257c04a833506e508169e3806f22060f4c1f184ad246a01c48b8846b00ea0f2416e8207040a4bd404a44bb80e245c41e983e3095a48d4235806f22064f1c4b7813f247a05cc25d835106aa01d44ae93c9040e0f224b5c96f13020f8c1ed84e312d612dc91e53c780e245c4037910307c60f4c9e353cba7964f361fc922aa79704fc9e688bf0f4a4f2a9e6c07122e20f8c1e987b10f8e0244000811108d612b491a53cb80de440c0389171027e01d440b820480eb214c42a8859117e230445087a50f661f3404a8091000201d4100810e840b01c48b8806f22060f8c1e984ad246a04b4235807b12ba08141e453c980e245c4037910307c60f4c4ac93c7895a04b491a53c5844e4f0e1ff803700f64bd404853c1906e20e44654c2782ea01c400c8017000e003c1ed93c102d6137c1ac8169184e24240c488daa783238c0c08908a77f238c0be88daa77b01bc02f809ea77722e440853b9919e20924f5c333066a27aa9dbc35504b12ade46f8ab711c54ed62ce93b0a76723e448c874712414ec60e9857c8f831f0414353af90660db29d5c34927554eb62a6866ca7074e0c14353ab839e09629d4c6a30b5a1ada9a4c279067a040c34d82c7019a4d229d3c34b07194e9635182d90d0a16c435b53a386ae18c29c2c68d27094e3e1689343869a0e1a51bca3726854d260ac829326921f7a51bca37271d4e5e4b7874b12f9205e1a993968f331e6440b428784ee0a1a9d0c6a50d921cca55bc17911f1290655b874d14814e7e48e874d11f14e761c6939b853209629ccc07109aa05aa9cbc071272b09fc36a82eea72701bc11f53918bf61c5a9c7ca4d0ea22a6a9c6c835116f22e445b4a378e8a1d1c51b538b8b4e191a9c4c62904b94db6038827f26d94e1e2fd8712a70b17cc3895383901e22d20b7c16f152e1d3451b416f8e961d44524416b82d60a9c0b753818f4e4dfe46087e4914f0d64453537d85be455a9bdc6910e294de63cc8836a6ef4664898812523cd4db61a382e6914f01c4070936c9113229c44453758d461a1c9b882990d6d4dce351868b059e1ada3e0c80f0f814dc6298857ca6df20cc407c8c7101d206636a87368f371e6c40c82928feb20d445c87f4910b233c44247c590620db23cbc7970f894db626f8172a6d709fc35286d50cd94da613e828ca6cf01bc560c21f044243fa55ecabd15821d0c52253658e9e2af29b1c2271b63172c2f3425f8d921cd212ec25d054a097a38cc47702391c5e38c86510e2d318e6318da305f236c29b0c27f0d9e0bb2980c6a30d0e30aa614c27f05cd156e19a837505264c0441845558d4630a21c7c5550ca6156a1c5c38f052e0e2a97ed2fd10a53b267648f330e863cd29afc0ad02394d763498550a6b71da41a68736a69b01bc9a6535985a6065407f4891908616343c9c79311214d5e997933326ab225c9a9c8b1107d4d461528386a69f0fac9a6c02701094d2e16a86bca69322e440e43b187220ec29a3c6a3268b0b6435e534395822a4c3a48a4483ff1944331843881af0b5c14180d725d107f60fe829903fd30ae16c86ba984f036406b84e507c60082612cc25184e30ac2278c32a6830b6c35e4c2985b61aea612cc23185211446124c2388aa116c611533f83b614c42bd533d8d0e1ad299dc22b00f24ce613793378f4e23044025335917e1fda999c54107354cc603c87918f521e4441f839aa65f15042f2532d8f564cae4508872a65315241cd532783de0122992c7930ffd4c8e07b80bea6430e6c0e1931f90861fc643f87f0a63b11e433647f991821fe298dc03726330944049531781264bbe97787f8a62b11f41f3531383d24c460188048a61f173c126820aa61b1a1435c530b83d615140e04489891217a2984c2d307194c1e46388a8908f22fc42353058b961792981c293101a4c064678818a5ff1fdc97ec8bf0f494bee01b8092a5f3024c97bc3c504154bd63d292f3917e1ec207ac0f505614bc645f87c6a5df23043d952ed913621fc3d647ef8f520a4645887ee851f0a3c1488370a5d7123433d86eca5d31a9c0e982b0a5cf0d4c36a82eaa5cb0b4c0cf80fe9e5b076c2bf4def9e5a16146f752e381b6111a970c52d0ac5) (ReplayFast.packedGroup 6 0x12b428d83730336237c09590fb02a6264418589ac91bf0f4c1f184ad0342066c28f80750a3612bc1b98007002a3eec9048153017e10dc4c889ad0e9a26a416786b886e70f8c1e9806f06e6237c0d284ad124225744c08999933204bc09690f2933343e40959206930301c4037936e92bb24849b6837311be06640cf81a512de24944ae899900ea26043b1846112f126064ab896f07c601c41ed84e9130212f490482df22d126664be873d27a24fa416a934292430dcc46f81a5033e001c00a838106fe01d4490939712f2265434480c0932b1a8c35c492192420dcc1c0807507a6237c0d283e3095a06640cf89950a0e01c40378007002a43e48b380bf063e087c4e3810313092656038806f000e00544cf8a210206432c05f831f043e274a490c37311be067c52248df86e6247449081a3033a265446f88e285c309e4361833d02060b84412c825119e1f4409d48df91be01c40378007002a291447a8103219602fc18f8998948b001c00a93e69243247455b807506e60f8c1e98071000e005448493db0e820b544908915102e0d349c488f5070e23bc25688df0922459c1008a4511d6065418f80bea7cf0c4c05f53458d464d129f2c8b10f414f6e48c874b12114f469cb89788d7b1a8c16a85af0d794efe35186bca6df4584865813722cd2ade1b9838126da247447a8995121224741f183d3095a237c2488301240d26569b688f500e2067446f88e30602040c8b0437387ca0f6c1b984bb156e4dbc3be899504ba0d249ccc25903b618b24cac8f907ca0f6c3198994a6df12ec47c8071229a01d49df936f071a0d1c522ca4511c54dbe1b984bb156e0b549f3891c956f205c9cc8ab711c50dce03780a111f201c48a6837302a646cc51b8817156f23e4038914d148b23d408188de9333087c475437391f201c4471816b277e0dcc51b8729132b23bc12b91b891f3266455b88f902ea26549b793d111f205d43ae8a37148926569e8899507c60f4c9ed897ca7a32adc4ca891d13322adc47c81750eea4dbe9df88e293332adc47c899502ea001c00a899927ca05ec9e8891d12121464251838b0642031a55bc175097528de1f183db09d24fac271494f8f662416460889491f305d447c806f146d23e60ba806f0142265448e894f156e01c40ba816b099e4f6447c936f00ea1db446dc919120a236a9b7c73d27664c36351930c929f23e455b817500e203640b48995123a0aa40b5894f00ea14649e888de929f1cf49f793b286e701c41b94943a6de0a1a49fc943129e24fa47cc17511f24e6455b48f982ea01bc05088f8956f05d40378ab6a7df0b6c98653ed84ae49024a7c455129d4fae038834b01c205a29f4c96f0e822602613c689125316c449448f9984e23e29f1c34d0ece0e32522c17500e205ac522499580de05d405089950dba0f8c1e988df27b712b49e84a378142242447c818711bd26560ba806f132a4f6c1f193e302ea28dc1c6834d055201d436e83d300de4f949e884af086e028435c93e792321cfc49053e582ea01bc9eec0a111bd28de9f1807505aa0b4c0ba8a37133201bc050891911b61cfc49084cd120b11644824a37a7ba28da9cec34927394f8e4ca817500de4f8c9ed53d180e201bc9e890cb0266459a9f1c77d02ea01bc0508914a7c309e408182e0a7bf09e417053dd932a05d4038806f02d6133c9ee80a1120a23e41a5877b02d2246406c845911b54f760ba899500de4efc9edc0a111f14f6603893cf85360a5c0b453bf80e24f3a4cac17500de265403a8743277e4e640508920a77f4efc51b53d380b6026a4cac73d277e26540ba806f014228dc9cc93d311b6060c46f53d392421b0434e807102ea05ac259806f01b205a4198835111ea1c8c13c82f711be2344463882705c24f46092812921f14f1e41888cd919e23329dfc35b02ea01bc09f8ab781422ada4cac17500de26549e38519014201d49df87430e9a245449089190d4a4d042d788fca78f2654522c999146f05d403793d0933301c40a5814122d126560ba807100de4e640b58519014201d43a1892092bf05bc52249298d460b6435b47c388da054c088455b854e0e32046c6b9146d01d62ad892907c601c48b887c300de440c1e984ad00ea040c095810524221c3c92382270b9601e43d687af10fe20bc3ff885d041a02341e440759fde156c1f1807507b601c48b887c302a648f427283d3125212a42108feb09d212b4364868f0cda1b7440b806f22060f9400c801712ba01dc16f87ad242221fc387889b248e089c2e585e9133214e412e862b0a6d24a62ad807122e201bc8819235025a4f4c4b747c38ab626549e3471f8e3e01e22add3c71fda01c48b8806f22063fa400380150f8648d44af93d9024a46ec0cd81a1034a0304494855b13214f6603891710f8648d44af93c700de02840cd895692bf05040a991bb0a3648f23e1d3c700e245c40379103025a4f640ba819b03420694492895f12ae033415f833706ea20d445c809f0f86011407753d980de02849e3c8df278e238c03a8fed00e245c403791031fd2001c00a81252376065c0ce80c111b623e42adc42b24560afc1fc855b27af0e643d9883d918220f29e3c07122e2054c91e8141237601bc88193c70a3648d409688dea5fb01a404f499992b2257404682070402042c1e492fd00f5265603a899f132a)) (q (ReplayFast.packedGroup 6 0x192a0bd11902564612a0ac24906b609c2a09c231250d50461fc91cca81f179c943540d846208bc88e540b905e1eba3f3c8a10fcd50264028270a80f1fdc45f8802a80b230443754038d521122a00c86127ff144c20b53fd85be08329fdc47109d14fe623887290a3213a29f6c51b27d94fde28b8416a7db0fac23884e9095212b439793e98d1e1c4a9cfc071015a1c629cbc5e7112a230443093658a22105a7d1c13100f52b16056847d02392af603d8ab38f5e20bc4348416949b24fc4334a49878a262a520c6a90d4a13b2516c6a90d4a138a514c2a10cd215ea448c89107351f3645087cc942b1ca427449fb84b218da4f8c1eb267526b61e883cb0c7a15bc31649a990fe202c4d2c1e904dd262e4c580789323179c976807a87070df41c182b0931f0a0c140802093174bb42f349858a0a144c8f247ff80f21eb443f87ff0415257e36e85e6927f21fc405491d923a24fc27c8505259524fe48e92af09e24ada48ec4fb0a22141c95348ef802a00241f6808891b707dc07d8068906f072497048198a1a105a408c87f113513ae16b80fe89cf13ac1eb84e68e6f0f641f084e48d73189c30f83e686ef037422342e78d4a0d4c40c428d8d4a1cda0b7c31d0d9e1c4a04dc27f06320a32046c37311f20f8c1e9806f000e00541739397011a0a2419480bf102e03e407d82db27664f6404d86b9095a01d446d88e2811b02340b78377106e26a44088777134920461b9808d11f24e5c1f183d300de204241bc16f011a4e5c1b988f907c60f4c03788db102312b49d981ab035a1bc607b809e86ef05bc046939706e61aac40883771322040c46d86f1142920460b7808d272e0dcc4d6810311b628b4378c8170f050dde0b7873d05ce0bc447c82c106ee20dc41c88cb106a22e440886ab011a4e5c1b98671050e1bc440b878311b6262c4d783190d82261437585e126cd236e47c806f11b64ecc0a985192365236e28e851f11b604b40a9922c91b701bc0a990fa8de305bc39e808d272e0b9c178837311f201bc19582430bc21bc43758485025a124436193b31442263c0a9851d21f505be046939706e601d40b793e902061ae440b8a15145a1d3451446b9957a257c524873f149905be1738007002a1a8c35c828b0d12031a046d39705ce0dcc47c806f1f464ecc0b7891d0516236c154808d11de24fc03a48ef811a0b9c1b9806f11f24e5c7d193b302de247446d83510656090c1ac82a9051627c2046c2e706e601bc47c93971f464ecc0b7891d11b60d44195824306b20d5415282a9051617dc046863f0c7607ec35d83730f06066c477891911ce24342c493ec811b0dcc17388db00de23e49cb8fa3276605bc48e835905520a2c09f808c92bf1d1c3a68ac491b70b9c1b9806f11f24e5c7d193b302de2474145813f11b601d44ca9364927f1ae45208ab291b70b9c1b9806f11f24e5c7d193b302de24744af832b048601c40b980f105560964070828b07ca0f4c1ed89fb127e18049cf86310a62155c2c988db0f114e7e03788f9272e3e8c9d9816f00e205cc07889fb002a001c06082af03fe1cea49fc7650ebe18ec49f49fb85ce0dcc03788f9272e3e8c9d9816f123a257c195824300e205cc07882ab04b20384157828b13e218fc31d806f11f24ecc35d893f11b7066c46d49f186e60f941e986010f021e140cd86bb0b5623f2046c075132a4e7c046495f86e60b9c03788f9272e3e8c9d9816f123a09f403882ef002a001c0b980f103fe030248ec071000e005419480bf06a203c40b9416f80de23e49cb8fa327660b9c1b9807102c605bc32b865105160bbc194416f80de23e49cb8fa3276605840b18373123a064c0cd895f02de01d43c487832712229c394893f80de24fc4fd812d21ee4404282825713e127ee919825713f611844f8495f800e005405f827d0d460ac435c86a306e61aec037809f002e001c00781f500d216bc2cf878503be1ca412e491d80de23e49cb8fa3276604fc1b9895f0d461ae428e81af01ce03dc48e8909092241e491093f580560fe49f9c09127e3011c549c7b1117e1e724afc06f11f24e5c7d193b3027e0dcc4af8a9300ea4d969cf816e952701bc1b9851d0f121e0c9c48729152644024afc06f11f24e5c9d98373025a257c03a851d0f121e0c9c4872924662a4e12b88ee92bf0dcc9f8816f92be05bc9b28a92a7e30dcc9cf53b3a1be04b48d84fa386e623e41f183d300de12b4257843727e2146c28c84d51f4601d405093b2a7e30f4c1f184af086e12b409f837300e205ac28f819b00ea4fc40b982a906b24eca9f8c07506e60abc35c939ea7d70a6c14b8172a73f4fa40cd939f12314fa64c889ad0e9a26a29f3c51b09594f6e01580790f4e23043cf8046a7671ae49d9539780e201bc865821f22ca4dbe1fc916980f23eee3d7882f10d2104255bc7af0b9620bc42ec85d0791291620789998732260641e886085cf23e41f183d300e201bc173914d22c2432c4c08223095a13bc28d916922ca0fd44aec0791243103c46fc7af105e21a2173c8f900de0b9c86f812b23550b9e1e983e300de266425784ad06e6001c00a851b0a3e01d446f82e71f7648240a98437273e238c48c81970d720b3c05f42e786e601c4037812b1eba43ec16f815312420c2c4d682e7145924860388991142a0b9e1a882e691bf01bc4cc83d307c6) (q (ReplayFast.packedGroup 6 0x230441040039182000a3f6c8c10fd902a644180a88faf220c3eb487f918e22a23c6c8c70f1921e646388c4904f231c41347d3918e1f4a3edc8cf0fb521ae43f88d890b7228446b478f91621e3a425c8b11095207645f881c8f1722fc3c54859917e21e2326c8af0c99215e456864c90ab22ac326441f90d6107a1e4c8590791214e42b83c8904321541e4481f90b60f2240ec85307910a4e41082929037207c14947bf903a0a4a3dec81b052502a63df80a88f1b1ef405440038f1a000a3cac79500051e3e3c780028f171e2c00153b1810a0f3c08e52fb87fe4bea9d4c6a327dd1af63bc86bca74b1a9c9d844278d4e4ed21bbc42706ed097e352825e85b30b649d453758b264dd29b8c6a726e14e3e3b3938ea6b71a949ad471980e21c629a0c6a326814cf6351933ca6971a8c9a54c2b8d4630aa99fc6a7267d047e038811e823701c408d412180e20482091c07102450ed61c883b4875b0e441d647338d4a1cca177c27f05dd0bb613f82ec8e771a9439d47358d4a1cd208ec071023910a61c98428810f01bc043408980de0222041c06f01051aee35186ba8d6f1a8c35b46b58d461ad239cc6a50e7115f6353857c9e5b1a9c796457f8d4e15fa2bcc6a70af115ee353857a87670e441d943af87220eba29bc3950a6d06ce14081b2810b01bc04252e38d524b8a222c6a908891136354844c888f1aa4223444b8d52112a514c65f14514c063b593a48b5b16b4980487d914221f2a5dc83d0f3d52e6113925ea96f011c3d3879ea96b52a492f54b388120f9aa45c475291552c63d387b2a95f0f2c1eb84a8914721fc45154ad8e3a1862a55c0f7035d526607b9498a95308e4a1954a78f3e1ecc0238091294b039c09f81a8a94300e4a5047a791821e9ca51c23900f116ee2ae85ba8f4702643d154a180760ac2a4fc0f717855266a4c80c0a93b157c2c5549b881611c428d84e4a933004403154978b9652561cd93550bc91e8e03783eb00460212036c82f0f4501ae7dd8076800b01ac002806ca9271b9c24c5491806251c2983c2930c9a4c1c40d548f85a602faa46c2cb017d522e239866ca6bf4d7c1fd83fd256952269f3862ca90f07dc1585453a90e04c4a295487a1ca04ac8a94823852620e441147c991821f229bfd37f025e04d48a9537fa3b2049c8c5486fa6fe21ba884c5c10b7e14c42bf50cda90e438486681292211521ea438125026645daa43d1c1025a453aa42c79f290723043d3548186d62dcaa3fc39307cd2b160388ac4a5cf09fc973487390e6228442050d5a8fe44bc09790d4a8ff04ac09b9196a8fb1b4c146547b8dce179a94ed33704e51fde94e87f6a8f34cdc1385477804a018aa3ad4110959519e1a5946702e150be1b1942e85d709fc1a882eaa8e71e9c460879f28e303ac023546fa8de04c4093813521a551bea378137025e4322a37d0e702564552a36c6610bba15f431b546b84fe0baaa34c2df1c15519e14d8384a8cb19b49f3839507cd112635483930891518e1b182708f5f0ffc3d753eda7f24fb2a30c1ad03520b4c1c3545f83e24c42454c8a90c99517601380ad018d516e16f9060a8b30b7c8ca54578efa32023f0c8830fc1515621b843527cd514e09390d0a8a31504998544f8a12125a3d7c7af07f2492aa26c3c30862105c24b944ba80a2182a24c861103150563c294150c652af628681331579511e5598078a88b224c45f87f704151e8645887a10095510e09b944188624f32a1fc2a707094d3e037934ea6b303649ac53cb8d524f2aa10c6a901c2112294ec8bf10751ec60e7825a85d309fc17447af8f621b743d783f9250e4a74371943f28411f1e3e388bf0fc550fe945851907d650f623884aca87321a43f4c82f0fd1505e9f383e6a7931aa49e453e78bba176c33647af8f621ebc1fc929da50e1b9c9404fa386c606323d7c7b11f461ebc9f394210dba0fd488c92990dc64a7428f943908ee505c258943b88564f32a1cc6dd09594f9e36e889b88e24f9a3d7cfa3079e226ca10940d0f621b741fa911925321b8c03c929d0f5e20bc422851f286f0e6421584aa91370f3c7d1940d0f620fc41e283f9250e4454371928b2872101403c92890f5a285443f815f11364604997812b286e4a12a1cc6e32516146c1e786dd07e20f1403c87ad10fe226c9979285080a4a2450a87290c7a06643c254378c7a2bb2a1ac3f92843100c9414fa3a81a0fe488a91cd1f460d8c3d6880b90fe202ca1054338a924cc2a17c2451659504e2a485e4a6bf29249448401250529261fb83f525351ec61fc87b124952266125808e912b086c2f347b187f2504c3d8483f8a0e12523d8ca49112a0fe41e292870bce100c44b8899250622c4450883f10e61ec4a17934d25020f0c1e7935f230204bca18c43109354d7e037815f26bd50be1f5851b08e212a421593fd8a920e723d8c3c507f24a1c2f38893117e1fdc3d88a49112a026484a802b27f950b600e83e6a857039c06053fd88064a0c03783c504964ff4106808f23020b7409f847d023d285628e8a1494930fe452454298e6213a2a13c24b164d50963948632a84709146404a49a50e292488a54118d9e0ba2a07c3950cd9225610b941104960d8c1fc83c504e220144608895281d507e460941ea843092c138541f912a179aa0ec2f303794ff61e293fca8374cd4449541981ee) (ReplayFast.packedGroup 6 0x1e2a89d1070916492c1ff90870062551c93085d5077e18e410f80790f4a4bcc42392fb0746092421e95132a7155260a98090aa8f421c10f80790f4a531697994c4aa8b1fe498755438dfa19b2aa0c3e92a7f1c0c300553d8f1654ee3d2807caa730ffc84380310c6215741d255378f121e1c364873aaa6b0d4c36a873aa75b153c9d655338a6215eaa62c405298954c6444881aaa5f092c137552d8842111aa7ac40529e954ae2ea86390c0954a6a5d8398aa4f4fbc43640fd88ca125a07ac0fd01e954562329514aa4b502c03b550f8732540e423883aa9f715141cd53ed836e0e6a44bc4c710fa213236fc8470f39122e92f848b078a0fc49f692590dbe10141ff840324c2492c92d94fb26ae49742b794ef112e543c931851d2a060664a8785e724c61b74394863d0f09548e12080828dbf122c201925b07fe492c20292610dbe441c9f69259078a497c110920504960904043820b2836543c997926324ba26b639489acaa43009c06354458a9251142f455038c7a22bc39494f2a7db122c1f886df220e01bc7fa8ff907d64fb420292612a06066c1ff84032496496c1c88471113612a41f3868f0bba4f9c38984212a3f1ca427153ed89161b7c8838405080649849f6925aaa1b172c429935329e31524a78448b8dbe441c245950d2a3e497c2e5885d10a64d4c3f982212a42421c0118549073a070c215828501ee0322a90c48b027e5434a8f925f0b9620843d980f8aa3f11ac232917502be496aa8ec7b30121542e04b94f7a5de082a44cc2410111122e92f950d09161b7c88385cb2a16421c04c94f7240a092c1059335264a224c40f950f1131546e0088064aa17542c92f55198056541aa8bc099269954562788496a62b102c98a55138816496aa88c03d0041543e37085e6aa1b1b7c883925f24b21e8c843950b80564814a83c22d0496541ca84c7b30125541e3fc95058b96092c10555038dbe4d3c88354ffa9760e6aa7cc69529cf0b349b454bf8f3a211c1d1541184964c5ca0853ed88164fb2a09c81d112526a6a7c820a8917497c93094bf0b8a1b7c883920529f626a4a7f94e70f6653d48438023010a0f3ca099175023e0b74a089335264a224c245881ea82711ac40e9412aa03528403149a984a21b7c8838099210e53d44d487b8a9ff4984902825104ba2b7aa7ec83b073153ee902821b24bd53e6400885ca9ef1b7c8838213004e020aa5fc6df220e497c0ba92590f46421c902825129ea1ecc3dc8905045a17142f385e50cf252faa7ac02b263153ce1f0862ca9e310c41ce54e984ae082aa0ac83506e14d7e31b84e7074f157421d83a6913353a493146dfa6be496492f86df0786100c92d8227240a505409f815f22ea04b403d87a525e64bc4088800111315056201925b044e5054a6d807aa82b0f1420292610806496c902822707e21eb4408893f0bce179436e86e124c61474457872907c2505431e854324b953be9a994df88620e6236fd25f044e1b7c03c935f24be1e9492c85cb29bd1b7e92f82270dbe01e2a75c47d115d1b7e36f935f24b2497c11385cb29d553b63948784a9d71eb4408940b0bce1b84931885d29d3118c23288af24b5539e48288210917122c2f354139126504aa72c8a30c2d537ea6f93ef22e9537e0af94dea7df11ac40e46dfa4be49849af92591fe63fdc902823300f2094411985c50f5a1e949f78811127e228c97985e704de09c450a86170126025437086df03920cdc15e872300661efc46954e38d2e4da2a70c55f0749537e92d8465103953760158046a9b704b45629174a9b345d4a5cc0ad023951de28f83f11fea3fe41ff84032496496c2b784710e52138c4d6862d087e226c37f93e6a86f03dca3b535fa9724d7c1e2925f0806496c03c84710a361eb43d4881126a6179c36e9436a9af10ac1cc54d5887a2362a69c5cb10395346a149204a99f1024a66c56f0c61532e84380f980560242078c0f101f20ac2a64c409075d531e9cf9174a98b00ac12b8092a98700ac04954c1849a37eaa5fc8a3127e09c4137861906720af43a186c106e24f04376535fa97201e49af813f240a1e94a3ad2f328514d7ea5c946d297201e49af925b240a52e492f93ef24c2092ca3a54bd815a0302a3ad25b1ff2024c97d8095005200ac9258153210e10248ba871906ee0ebc1db945124b951b63d9948300f14d7ea5c92050a3611c49af944d00f21eb449f827106b603dc0d5544d849648129afc073013e01e40d687ad0f4a0d6c49f92f304e24d7c12884e924c20d343949460a853092c04a54118b964fe6125820ca7df1e9497987ad114617141288a15012a130440e53b58daa0d4c174535f8816101c930924b2693094497d52e182a61f0c611c0010121292600d80be942b1714128861891b715bc1d848d9806e0e8a46bd2f3119f092c97d48c78496024a462c27f28e9196632c946c91831414a2648bf87e6104245cc177269122c601288da915f102c50a48ad881650a241bc69f106d22ae10a8ac09153118461148a18d3e4b822b2c69f0ac9159e34f85668ac71a7c2b146af8d361aba391c69d0e451c9634e87248e431a74390488384fe504242ad35f07e6292241cc40b27f120b641c882c8fb320e43ec482f917221523dfc8b90f7d1e564178794900320bc40047f3905e1fca3e7c82f0f9d1eee41787ba9043)))) (q (q (ReplayFast.packedGroup 6 0x1bc7fa8ff908e2481499783f1080a0ffc930924b07220f9ca2a941ea65f220c90280270112084c23880c9237e05040378ff51ff257ec9258391007a101c1f385c3283e10dc21a956f27ce497c93082512b9a02542ae87b3076224141db932f24b9507e2e18883004e02241098471095212bcadd86dd0be21f94a0f925eabf711c401b80910f661edc41e87e72b7657e6a6b84a8ab7703248df84ef0a3256eaafbd0872a5300ac06491bf2bee4964218952928e157de06488832beb028c9a755f38f3e57c62a4883d0735220627e814b080600dc21e84c7110257be3dd9574abdb172c41055eb8e5218b2af4c81d11261792a0bc409282d579e1288094abcb172c10d820aab1f0484ac7811cabc357841cc55c5807a220c03781f724be4cbcae25319880a4c62af1c3eb0109578643980fcab7756ec0c655df85761abaaeec25725f556d610995b48fef083c3fb839aabb712b4254868f0d9619b21a9c6d506a61cd2aecc3510241575e12b9317a62e53a2aeac8790dd5574e12b950aaba303f4aba95cf8f7621daae6c141080a025430b88a30f71572e22783a2aa3b00dc0a080032a39513e218944eab93075c29a81b2ab8f1524a5b55c5a4ba0edc24555c380ba0302ae0c13f297156fe070844aa90f07d4a4355bd88022072addc36b24c51e463c8807cab73086498755b7886a55baadad30f240956ce229818a81fb13dc07e4d8b84ce362aad8c0ad024152fea48803107f610f4a5f559587ce048436b82e8aadb02bc21f8428a9c3173c105510787fa5382441d107019246fc4419259296b04cca2054b182464ed42765473805651ca46dc0fb2941220e06491bf220e52c49258391296a0fa444188daaa274bbc04a48dba96a52c492588db220e01dc3d687a50f524c949799353298e544c014956caa270fa41c8951301225654007956daada0e6a0fbc39103ed55b62a2925d091655b2ad7c14b09fa55d4ad6c18b0fce1edaad5c79d25e655d2a5ad4b5220d56a602082b0aaeb100c0a58090a963441ca5883ff006e55d406491bf2b4645d423b83e9073210ac25786f7297202b409095a786a20ba2abad575107556961ca9546a963441ca58925eab4700dc1ff8141024a564e04892f500ed52de2e285e491b703248df9107296e497c1f488db0722564c0159087076e4974ace8883824a45d40388477015a531caca94b902420d4444182e9095e176421583e70732102441d926125e6568612b8094ab3f0fa43848437095d567603b959b8f5256669a994faab2f175498ac0712629531e06491bf027e0504a635593872252dc92f83e9019246fcac98077024a45d40388477015a52e4090813f06a2565404887b3107a0e642158883095d56561f8840507ce17549305593819246fc3d493e526a60e6c2a2925d076e51c484348dba20e52dc92f83e9019246fc92583ff006e236c3d99483107a01dc1cc8125085645d4ac8c477297202b425781212b1f0d44441531183de4c42a5bd4b1249652dc0159087076e536492e54b7819252c492591bf29b249741db908701d652daac6c2cd01fd562e07594dcab0f1504ac2c79100ed52c61ff80372962236aabad2f311b55366113945091b703248df9513012204fc0a094d88917102446d40c98916032490283ed2a2e421c0f4802b00921e7c3ce87f925e655d4abfc027011155d624580c9240a0fb4a8b90870056084c97cc24b25f1518698587f1108653ea0fbc5d529650326a3080f728c2032401e9587249503268839205045601e43d493530192537c92c40c9a8c20094883848b2aea55fc9029585045601e43d292f30f5a1fc40fb81e11fea3fe41f4958724960e440648437086a4da4ab780bf002a02b405591752b160ebc1f38471088d562e204840724c2496c128957aab13092c1045587a40a55648835585a8c255d4abf9205220e122c11580790f4a1ea49799353004a01a4008803d018202fc925842b0d2e4bec1ce936904a214e416792610c721702a65c68b2995560e256815d11055606a3692faaaff441ca309575240a0edcaac924a874310f41d0557d804a0192abad1072aea4972abdc40302a60252abcc0bf0d2e0302175c6cf05d555de28f84ac87430ff42af83a0aaeb4814ab9c22b2ae31514998556f8bb2175c33655598496556497d54e3817e538c060556daac24982ab5c3a50492157431855698ff253a2ab3c84b10e155963c9858eaac710f41d15561843e53a62e794e8aabf522c33685d907cd5576410887aaab7173c410554daa9a517aaaac1b7009155260f08048a8c3518404f9548a99b17542048639299955269029107045608fc597551388e211dc92d917529b7100caa454cb859e2652a42c3a5040a4bea0dec43107322114a059538819306f414280c3819200240615461a20e421ca309259086251041cc812d107621148ba92f3281601e4a6594db2972496c2318403103a080ca615461a10e441ca899555013e5182a3bc22b03d201e4a428048a8c34814015848b04965564a7a808f0126498409f83f10806175431c856f0c5a18c492d947706ae146ca305559aa961ecaa65c13f02be532c201925aaaaf07bca7d94bb0091555692e9107210e00ac0f780490f3e554ea419551843e01e2aa7c47f0cd955363cf954ba90654e2aa3c3e90c0251fe38486f7291651fc33655398432) (q (ReplayFast.packedGroup 6 0x24a9f8c3f900564fc4049552184fa0a0ca9056bd8e0e12aab5dc3810e0e0ca2b5cc1eb1bcd5ade11996aaad6b217c20852e1a5e24bcc20192e0ad6718ecb1856b18a9a522ab57c0372c655ab62ba83b4ad5708ac11a920cad5308b4114910e9dc715248a04edd8dfe1a4c2554edb8056023a60fc6c12c7a1bb460dc87911a107ce19a8267038e07ca60ccc191db6306c22a8c1e9db7116422b8ee298333b6c60c84611db95a9e3cc864cad4b0fe404a56a3804a009c04f56a1806e0ffc04b569f89f25a761fa8414ad370fe4208569993021042b4bc4112d2b26041cb5693846625aab48c3e1079e18ec30055df8cee577a976c799119533fe2c38cfe9d5f161c7574f13a772230a783c3e107ae3c1635386a50c593c0e015804880870f741f182a30086263a623c93f25d9309662c8c4505f6311a454cc2511523c0c22b84531e0d3c0e782845d1e2522a622f88a908b23c0ab47c59526e15a366e88eeb0b123be2b45c43d21f55a262e283f710395a1e43095faad0b219420956838466179ab40c13f09c959fe6118110acfb008c04c8064a65b4cb424b567b90c21042b3cd67710c259bab3bc46507ea2082b3ac46b0252513ab39c7a929064d4c4308399081e10ac27784aaace300dc1d244b184a2185a255c4ab079e12c2b37c505081d59b610d824b04e22014b35c7f92bc959a606f80d900c9599e38e84c8accb11f40af84e4893721cc24d5663886259861cc8873092d597e1f6934cacbb03ec14480beacb713e452256598f5a01e2b2bc5cb041d595601883a2aca714142188a44aca304b403b41f3857a07cab27c5e104855936a258412ac971ce439982970ca22652305c5b51855180e30183d10c15592636484cd26b51fd623e811e8d9b13349ad866325c50dd6010898f03aa0ac20f9c1f30fea0dd2365c6cb0d9a0f9ab23c19302e10d0e1a18720ac8b160c450420d849a0832245c3b7007a122ab21c3eb095149862a19260ac831b149ef563f8cf6124c376563d8d821c82b1dc67b057e0c1c14356398eb60d5c314825eac6f1d0cb1ac33906e13bd63288655099a111c153828c9ddb188c39c4ee9866e0dc26e9c6b90e6917e62fc84a50e2d373e7748dd31b9e160c6e64ee99dda16242c38ee89ddb3bd42c28eecac670fe42089601012558c62ea8606ac5f054c23695cd012158b6238840b07cd58ae1fb84108b1b157c2c696298f26213ab13c3d70c6d1cee1ac873aac4b142c2065623885255ba39bc3d90e6e138c1ac8734ab4b1754ad283e6ac434f9492d55d9abb252e2b0fc477095158761f084a8ac371464a8f5619ac02103ab0bc51307f2103c43193e52b15237eb0a88df2bf558560998076ac270fcc28994912c2357cc207560f88ee0482a8fc40b2a3d554eaa98860ac1b0f249958494ac17057ca5c56098d4616e2a9ec21f2a79581e3c787a8ac0b1c0c28f84ad07c21802b01c3f92bfe103ab00c7bb10d157fe42f92f301f157f60a08090abf7143420747f38fe62272afbc85f08194c4698888bf2be701b443455b580061e343de55298e06129aa30c84b10c5505e46f8076a5db219c20852618bca497e9768078a4bb22fc902c8df00f146fe2358820a2eb09bc04a9087a5e6200a441c51909591f0e12593352bc9059e1c894168193220c0b380c9237e45d43e147f785ba1fda7f9c57305611f0e3e188832a52421c0119205049602241098ff3007a518492e83b70916498420295132b69496620383b0a4974bcca154ff39fe6492a7fbc47d02e13fce1ff803702ce3fcc7fb87c3012248143d987b5042a092c3fc883d1096542c10483a30ba2174c00183990736041c20d80d1015219fc42b517587d649640949175079e02b409082dd07da497c3fbc5cb0a9208843fb541184360ffca0855e9907a0e62af0c5d50c6554a60229528ab9b1eec42e55c58d2a4da2a72d4e5103d4c7e98f839aab5f1784120555b88625782a09c22d28254fe640e93f8a8271714a0995c6a63f4c7c0e054f187fa556aa68d5f32625531e2e5821b2bd1507e41188bc82cf507c3d9883d1106059c1f6925f07d653c492c544d88d6513aa0fc88302ce0fac92c87c3283e45d41e780ad02420b7406491bf289a02541e183c5289e21d49928210a85700dca15541f9106059c1f5941ea8570ffc04853f990da513a92dc3992856011a7fac5770c6d1f0e06491bf0282531c8ba41679106009c06491bf2bee1f0c8ba80ad1fea4964a63816729a21ecc3db94050fce4fe492d84f701fa062ca15c42b28554fe63e1917502ce53443d994051106009c9028089015a03248df847d02420b749fc83c7289d4fe63fc821327f1059e056840507fe100c930924b24b60e4423e9315297204842ee816705d15346a6894c7819246fc09f814b297211f492d4ff5abee220c01387c322ea481405680c908ee1c6409083512b5e3fd43db87e7298e56ee0b8829b01b2538aa63d4c72b762312ad7c7c322ea02b4441871908ee04841a894c7004e48140448213078a10141ff8403118a4984925925b2b76571448287e49feb531ca1447c3819246fc0a08ff524b611b420195cd0f661edc3e4883d10fa1f0c00084fd2b5e131c2298398ab9b48147fa925b28ab092cabd4ff59fea507e92c846b019246fc997c431289e21c49a983989ff31ecca02944e9feb03248df81411106) (ReplayFast.packedGroup 6 0x4f04375536d95462434038881726da30a417693610f060a9c33181a10a3a251c223845914f930ae31d825d13ea05d431f85e10e7a0bc4382971d154e28ec33882c1066a0dc441988790dd61b0c3608a25102e2aaa046c63b04ba27d4486806f014205d431f85e10e7a0f941e987790ebe1dac51d8aab154e182419a86c127260bc4bd68c2b1372099c04657ad8cde1a2c3758a0911960ad49bc8370af5716c49a357a98d224da2bd3c76f05aa4c32bd2c20113ad5e8e11090ecaf434eec143579f8d864f7abcec3570e715e6e3a197998d821c8abcbc45b08c229bc05e8946af2b054c93a5793869e18ca046c08d12e55e46376973790f222d2a89c4052a2653a23f7c4052e6d070e03c87ef0385581eb038078af1f146c0d5578d895e5e2e29c842b07395e2638384acaf0f1b1439157838d165e0abc2c033006a1efa088c46b022200044635783859e1aeabc0c2cf0d164da2bbfc3ff2ad52a5e19284ae94eb0c4c9b64a6b94ea2a5c2498a6aaefb0884a22c5cf04ae5112bbdc75d09d15de61a78c28aeef1c3c30357758432092c04a8103041129d6bba848f092229d2bbac967091a25f2bb9d35310a5266e25b84bd13355dc61c8839327e52426485890900411d663ac930ca6870b543b19342aedf1a242aa576d8e5a058c2745107840a441abb5d40509315da646c885eaecf02548438270aecb218445f57638a2e0dac2098a4d04e15d86aa58412a8eb51d442f575f80460264041575d84de0af413854638452518abadc0650b66018aaa5d54b10c11c3603c948310c258aa017c70d0cd900b6016802eae471c1cb91570584525c12bacd2f32d695b8620196e0aeaf0fe4463575584965d4e463908704dd5d4633693e7072a58b2ba7c3df0c6d23164628120841b173c106572b80625cac45f574d83d25cb2ba5c617114a082ab9bd73701255d2601e8066ae8f217c97995dcae8b00dc883544ba8961262ba1c5a7071d5d061ef8020ae7f00cc0a28090ae7b554c20b573b815a52e423f87192e7355e421c80c0ae6f1ee44518618ae6b185c452c80111495cce01e83b08af314c42bc573187f25cbeaa98410ae5b0fe401584112e5757cc024572984ae2d12088c2df025e0452047c141031a1f943f187c925e6025404783c300020442b93c0b102b60472b92c1351f455c8e1c0832eae4313ccb4e571f84ae4fc2b8ec3810c895c6e13c833d10455c660e4852d0ac95c5e1fb8412a85b01c424082e5285923661ff88d8ae2b172c9ab57138baa0fa4b16947d07cd5c464698722ae1f5a64999556b806e4bcc423956b01255c362e5822505be207cb85d3252cad5c269948843264a20442a482210b964c84b2b85e9050a0b7436e832cae0f0fb411e8086ae0b0d8c13955efa9aa00dcaf78850ae0700c421e889707455a0623581290221524e09a84f708ca524a46cc84725e600dc46c809108765a02aabc02b2aad5c061f483e10bda12bab7fc03107495bf60f48048adf708cc03c56f9873221cc24a552581c2111a99fc591267d21de09984992a4a21dab7bc12d288121c643896f5a6a60e5aa94c4710a3254a2996d32d00f556a601f95a8882b144420a56f38432511ab78c12b25c100be017879aaddf08d403d56858fce5a12b74c51715655b7e4908076a9670e44a5953078a5a4c1ab6ac12500ed4fce06d9402a3530a9c14b80fe96a3218c9f294dc95672acc03b4ae18d221c24347868d0dfe1c3493e96d52dd22d448d490c515c201740d091ff27e6331c65081b918c92b8638486ff23524314b7496d50e1a49f4348868f0d1a03dc8ff93f315c150b6a168120ac23008c04253f382625b7c8a451a996a25ba438486ff258213bc0738cbb80560fe4b08804695c32bac57081b915b52d46b74870d0e121bfc3478b51218a32ec8a4927d046a039c9ed4cbba18a039cb2192c108e211dc01583f925b646a40a993f296a35ba438687090dfe49f4348868f01ee47fc5a8805d2dde4524b6f924707160d8c65d56ef81ee47fc93e82352dde511c9604b518e121bfcb7480f723fe5b54386927d0d224d3c8a48131046a01f43d4935301ee47fc1cd96ef163e06e45a856ef8a264b02b76caef08b62ba2b75d33504115ba6348868f01855b9e1f996e58a26103ab71c501081d5b762d981fcadab1a3c34896d501855b6e1ff88d880d70fe403556d987f2103ab6ac70d0e121bfc348868f2daa5b6cb6c47a18f421ea2b6dd0c501ce49f4b6d879d25e65b74b719149026204ac8ff91a903264e7ab71d6df23fe0684b21847108ee4b0496d91a907f25b860a980f8adbf049ca2e91a8adbb039c86296db27ca218c3ce92f30f3e520c03b91492dba4b048ff83eb218a00ac1fc9575081e4b6c277847109515b760d0964308e211dc96d92e123515b6e0f0804aadb31c2437f96d5218a1c3493e81e101ce012c3cf9483269e4524b6bc23500f15b5638687090dfe49f4030805b01ee5b525c0c58317015b568ff934f229204c4572471189461a3c38856d389aa0d6439c56d1814214acb67c3eb01114966a019259088d5b3634d82c7019a1efa1dfc0610b660efab65c44711515b2627c840ead8f15bc12c8630ad7709fc13e96baad6f5b1cb54d6b72d515b1eb628227044a43cab62d6ab21fd5a2eb4590f4a9ff53fc02356c39aae357422a8d54ad83260420756bf87f2))) (q (ReplayFast.packedGroup 6 0x5ce2a24d579087150a641d94dea7ab0864bd64f499efe51047a48133025a3eac7ca93a30856087c4b54f4984f64f543c587a50f3a20ec42f807907320e6c24796d92aaa3d229eac02b1efe3d229d1c02501ee52f2820c27b2a7940d69d1862c8f2b1e548114fe388e2146c2544f7f87f2594a3cacfe30f2a087c7bf4fe38f2a4dbc7bf4fb5a7aa54e27a8c21928511e56a2480270106408c3ca8f5101323f8c7da479587f209ec01584110f2a21a27f1d449004e022481183f91fc627d482083eb206a49d4afd56758046020aae3c85f2bf55126a248fe2a9334c94b2c5449a892084ca14932510ce1044811544987f2408aa14c2792b1150660188046a77b0fccb7f531b845a571a93fc477095d49b60af926388fa047292bc14b2851484627e843d07f6131a8e5c0252831441e01b83ff220e4c6a244c48924c545fe16d8994a22708fca95448989124ef2849c02529311226a4184892aa2444a551c3f92cdd2a7eb4d87a710c1122693183f9153e12249a7926c8913424c4308aa3280a1224b3a917ea1275b945514a9f8096424c06483f90132472c289840f091245fc02590930132472c0a080c907f251d49084489953e472c06483f92dca012c84980230192122493683eb2422022410988610ff2495c987927ea4fb101c1f3525790be4bcc064848924da0fac908847724ae49f493ac8610ff25eba92bc06f03ee495a244c04b21262a7c8e5802307f2122493e89f52422084c12594490ff2082416e95fb10be4bcc04a813f02961fd493a4489953e472c1fc96870b960fe4482883d044215249fe848910415ebe10d9504a6db0fd4545d6992651012e064804b22264db454591caa94f57b4430536388625452025c04b24c5296601594a680975a6c430883d073210ac482843124da296425586dd26c649f41f484a908ee45fcb4d8861107a0e64218926d290601dc2158a5909560e6c03c886327ca217c42c846308e249d41fa84f92f5e06dc02557b1816a0082bd7c1010856039c229845f0186131ca65936102063aa252cd69b10c220f41cc843124da217c979936d2396146c52c9274894312841f357ad885625aab71c3f52dc55e960159574af2f08cca28579587ce503e1c9940eab5700acad59470ad6f1b2c389566b87d6564292dc02924b558ee056925aa6db58ec064936d2b1558ee1fc80c8ac172b4422c8b96abff1a2435a5257919e495aab1d77f0f39201e1488806a8df093499d53d5a9064ef6430969aa75f18c431783590bba4e7626a828ca73311f4b05536da7ca218cb7253678062275a97ec46b025a4cb2866c1ef2e592aae1fc95ff2bf52a9e1f5961e9547472c54fd2631517484453e927d07da545c8498a2583d208540158a2494fb092c1fc84112cd6218253ac83d29bd2966201802b012212cc52c917f10c220f453794df24d929be09f939e94b349d4bca8a3b88060242512c04914131e74979879f0ff24be231ac4652b7918be31a83d90c5d27d61f6808893d702b408d49d787f6558a376c6c30dd926e63408286934751bc86649738bc61baa4a3c3e307b628dc0ca84e8921b19cc2c48303858a1aba177c3e507b64e6412e41f381c205ca046c1f3011a24341f283d300de001c00782ef0c0a18241818aa32f561a149d486b50b5e4bf2181c9b9141207cc4eb808d121a12ecbd28a3b0606251c545875112e5251e0ba82bb0cee01bc0cd81a1013e268c4a380450f8303343e080ee937307cc1f283d305de18244eb808d121a01bca658aa313d628ec25d89f51516068404f894708b2117c52c8a7d14de017c25189b90a4209a426680750e8e2aaa4fac08d29965e5c55149eb811a532c55181f307ca0f4c1778609121a0c84bd642ef85de2a8c54f8a3b03e6275c046890d13d629d451297a5273a5eba4f5ca9f1476243425d8007002a067c05f42ef953e28ec0f989d7011a01bcbd382d529960dcc4ca86512d6e0bbc4fa826313d50bbe038834905de0cb254fc1f326ce275a4f5c9b92f562a7a4b9c07504d24ef20f9d36d011a07cc5518973147627ac553874d00ea19c49ea890d07ca0f4c2f08601275e27d413393bca75f09749c4860d15560ce4360963d18361baa4f5c06f048617ec54f41f3811a001c00a94cb03e64ea405f41f392e628ec04694cb14120ad49ea890d00e201bc55397b12f5626e412181f30d6a4d049df86510d12251c25d8299052e29bc0ba82ef04b258ec4f589f5101e099c9d741f3937201bc003800f0b0216bc31c825d0142027c4fa8175008a01a40f981a10e9e2a2abd8c3e507a601bc300824292e70234bd8897315460b544ca8689000e00540634973af6228249ea890d2f660c8c18a8aa7144a1b0c4b981a5097525ce4b98aa70cee0aec54597b58e96124437697a111915ece04697ad12195ec6046890d29960c7c55197adaf4a0e2a9eac2f127254f061a78258811b02340378243278228ec046890d00de275c9ea80a0a77b4ef44dc53d580de0e04b5b460b8d12182a9e0d3c113ae02349b3d3d5137209a49b353bda77a29629ead7ad27aa2432bd7c20113e95eb6486805f14b14f06046936d80de090a615c67d050d023654f873d121a01bc31d80a104ba05d44fa808d154630ac9b68a25278228ecbd2c1a5033e2a2c2308946a7830cec2f093c1154e17ecbd253c1858219c417b86c306e2) (q (ReplayFast.packedGroup 6 0x20f4afc580b824a050cc0557178d3a1a7c30a4981a9f62604b8b58a989460ca292dc01124b5629e28d84aab14b55cc95c47a183d21e84a9c5433846650cac51c55d0b7956ce22795b2b14304940c5589f85be5baac4ec5112de5626e1fa84f92ec162661fa989789f22572c4ac07929065002c49c12b024a471a42bc381035502a60548856b1230b24596419186d6064299cd3392df5623e2ae8616aa97552cb15588d85920ac2c45c0af087122b628d84711159622616f820c8c5718a431585b8a9cb1714a72588790764ca2c42c383035d620e9b6907aabef1414afb5881a80613b2c3fc38f1749531e2a494c6b0fb1aa435284e6b0f709342e789a8b0f3151410a931eb0ef144477044998dce04bc24c587588da57b2c39d69f294f11b4a53425f8eba097ac38c28304fa02fac37c1cf03f561b6b8c9328af435e84414586b85ba5fe22f4c39b26aa17a2c0fc36523c55f7621092e3017d1f1e09397dd0f8e607ac1fd30f280e60fac34c549045a07a498f58678efa0e2ac32c93f307d618e21e8a52b0c30d3439c57518dea1bfcba8585faca6485236bc6d705d961760a1846d0991616e2bb83b4b0b3049cbeec2df2fb9615e45f985590c220f41cc886327ca217c42383f32caa114ca0c585394ea2182c28c3f32ca5257e7a898430426257ac27c2411ea122562e58894b09b085c987584b85be049c656488388e2220ac24c56f0769611e11886e7308b17142f3584387d612bac20c363307f0934c1ec21704e160ee48688bb911222eac1cc4cf0a5160de43f8887106d57a6430842b2bd160d6995944cb0674ca4c098842b0631164540582f90be5a7ab60d6c12651606e2a4981aac17582c5d3582d8a922a82a4ac549045a5252c15c28304fa0312055c02501e602ac060582981f60a240615827917e60964c094fab0474ca49a988632dcd60869cf90ca84cb09a41328d94ad334ca41f9969881cb03cc05580e4b03f050cc0b581d8b960884105581b8b8a5252b86c46b2e195796c088842a837506caf258198a0226127f9c3b711623fcc1d8434f869e096a2c5c3b50aba162ac0bc1271f45605616e9656b0271524c08c8112609603e37185e6a60b086c982566b88d6603a54bd45d07d611dc7a88a972cd5603e0948496b01b03640588718b0170dac281818cb007093410d9802b013050c23684c6b00f209c3de580588ee047ac01d4e128364c6ac00c549045a1792bffd5db07cd5ff61a58384a92704d427b949310de3e8abe0c3eb2f815fee098818caff311dcad857f78a1e0d9c0c657f5879e0f84303570187d2180cb808608afe7108421c57f187ee1052496c92d00f95fbe279850b21795fb61fb83f323a947d6279850b23e95fae2a2931eafd31a9c1da555f87d2557abf3c13301f9070e1e581c2afcb5efcb7157e387ea5f86236881cab7b11942e795bcafbf11ac232918cafbb11b40a18112afb709f413f832cafb30a0c13f8120afaf140428b92caafab10c44b5554f8902553abe9c8632dc55f1ea4197c6afa30e64be7c981082d5f361fa9652af970f3cbe4c3e10c112306b0a81332906218446095faaf8f2184b9057c58a020fd449057c387ee594a400c80110d15ef61e583d90c115ebe32886610aad5e6e29484acaf0f1aa407082b0ac131a9cb04577784461222bb6c3e90e1e226aa56c40129595cd6bdf88beae332604b9044418a8a5eba06ec0dd088158be201962eaa3b0ffca8e4a09842a2822a89c2572a255c0e1fd9702abdf0ffcaf7560587d25812930c23924c1504601b9410ac4b0fdcb1257158a3a5db2a6ac3ff29a9597610d9714ac8f0094b2e40438542010a13dc3552c8d02a613d80a88f1b09ec3c656ad86725e6ab38c3ff2ce1590619f9786a9d71614b8c53a988125ab280ac51f2d7917e63b885f8a00b0cfcb204ffb82be53aa41bc585106d3d461f5957e8edb1db49d44f4181b64f221bbc6a906ed0b6634382d883870f64303408b84f6070c045821300f23d043d2802b0f153d067a88f40838740147a88fd50a8a070a045cffb01165ef438783e904f218242e185d50f2a3d4412b8211264a219cb158fc2a00b09ec802821300f21eb43d293250f1600dc80a848b0f2a09e4a4cc5cf041d40167fd808b2f7a1c3c1f4952b0c121e541ec85c3200a00a401b9015076e0ec42ae840504f2095cb9a8210a00b101412b94989ff714e40e1c277043e070a7c5c3f91e912ec65d78b790e9a2ec27a4d7bf08210f261f4977681173d447a49005202a0fa41e4808b1f1601c423b822303ee3fea80acf511f793d261e48f491f9608bc03c948310c25a6c80a57c188ee52cabdfc9810735526613d878f0f6a024a802c3c904f600dc3c587a52dad3fee03c87950f5a173c99282790446083a7dbd4992ac10f267a88fb6822b03640b8408b84f609e4045812b022a3ff4201815308da045c3e687ab0f6e0f2403c8203840655ea08acf49011604ac7fd83e9022a11c428d889b09521c0c2159005019241061fc8fa58a22291208acfa5011709ec13c904100ee1eb43d2932525e2043c08a808b2f7d3e96092812b1f495efe1e38210af7b3d247a88fcaa5ff11dc2564f519ea24bfca9c57bb86d609c2bdcc34904c15ede387927eaf670e64ae596d8af5f0e6cb7fc9812c555a1e12b8210aaab087c4d4553d88564e8a220c0db0882) (ReplayFast.packedGroup 6 0x3f4419384ef005255d44ced2f3131b217cb6c47cf9f7e197c19387cf1e86148c33582a3089a3efc7e88fa111f20a7c13f97f91f1a05b40a1843d1aaa2c0c4ce804e8f9f197c7e8832709de3e8413f87cf1f9a5fe47c6814308da5c0a3e7c0450cbe3f441fa8fa111be4e5c7ae465f9f421f3c7a1865f1f9a09fc555813f028227ac7c647cf9f4223e43e78fbf12670e4401e995c8f9f0fcc32f8fcd1f4257ec434827f05061eec3e78c2328563e3409f847d0245197e193829f052a14641c68feb1266015c1938fa104fe5fe47c6865f1f720d9c093898d19820bec656465f85420a7c14a865f04fe09f4c54990e931b0a8414f82950cbe09f4251990e92670a5419385190cae26547f5829f071a11c47d088f90cca0a8c7a180ff01d624cc46e8acd15a61d343a38ad515ae26345684933a72e029202bc05701462b2a02bc0571fd60a7c14a838d064e3e8447c827d140a24cc02b829f052a0e347d0827d014239f45a788f9050209f41418023004201345fc818304fa3282499c29f052a015c1c6832709de3e8447c827d15f6013c02e8391140224cc7df817d16af0fcc5aac40f16a7492c42f4afb80ae3fac14f8295071a0c9c7d088f904fa28165a6827d11e6199432b829f052a2654294852b16aa11c43a6874716ae2d645a9898d894a374a02bc05701462bea02bca0515f6263402b8fd11f420a7c151827d02e2052c69a4b4f84fa280a02bc05d00ae60aa4c6ca051fa22bec7d088f9053e0a8c13e842b169e3f34caf8f8d02da050c4c6804f1a692d3e7d08bfb02522d3c7c64bfb9fa23e8447c829f05020a8c13e8283014205c40a595d1004626340148020969f0a7c151827f050605c408d4a0595f60c9c28c8fcd1f4223e432b82950cd60a8c13e843908623a0c502804f1e8603fc0758bfa809f013c02b898e95f70c9c32b866b04fa2bec7e6843908622d3a565cfa1052a0a8c13e8f4301fe03ac5654afb84fe1464bfc8fd11f420a7c151827d1f1a05b40a18afa864f3e841938e7f0a263d747d08ae9026604947e6995f1f1939fe193934f064e3e8433486571f9a1434b2f8fdd0ab215245cd4327864e39fc0505397852a0a8c13e8283004e03fc05f4e91847a27d273fc6570cd610e4a90432781423e842898e7f053e0a541f58e9132be3f74cb08471095a1b74383838d1fd60c9c10985cb272d65867c68fa111f20a7c14a8281054609f41418fd102da050c4d08027017e008402680feb2bf11dcbec4e918e1e08f4bed4e7f9f42144c7dc829f052a0e1413f827d32be39fc74882f91979657e13f827d32be39d41828cb0b2bf09f417982f519496576012898eb2b7030416680c6aabf153caaf59598f4a5852cabc0ad05ca0482caac7890f0a1acc39682b0b2a700bc2535951a55e13dc95b56e582625b9403d56b18a9e5ac2ca7c21d0415653605780c6b2530f5c25740d187d264a2054c0d10151652e5d596d31611554eaa9969eaddf04acb7757c5824a5f1403b55558b9e5552ca4c5111e355d2e2e7974ab28f2004206594581b6112aca1c5291e415b96a4196e4b28308840e058e9844a63a2b7fd6ff265164fe41d94fa9eb33d647ab82b0b27b087488257d3a9f64d4cbe9593b8b86082ac9cc3f707ea44f2c9bd10d024e43aac9ac6070c06175c2ab59338dee1c242f89794b2635fc4c97d5bd10bd64b641e9700b257176439a4ef988be3be2c94c70f25fd1bee2678446805f1bec01757d78a1a5f5ac93c50f254d649621a80af01813bce77c8ef30b0e3742c91c3e90951648634984390cce155a089c113078e083ac8fc3670a2a0632c49d89322f604c48ad591d9fee0482ab8c21f2ae15a060ae82e33009308e0a08c232d015f3ebe794faae030e6c1cc853908565c02c8dc37503b20ac2c8cc3e9322f5fd425658ad805620ec422935325e601b443198acb22b04b497054e7818e539c0605913af020312c88c0a70f1d5fbebf790ad09fe42d2c87c0250156031c14182b0b21b1804c85c3e1095d16ee29c85bab1cb25ac9ed83f931c95b9643096e4a8e751cc03b59098dca1272c83c0ad017d64161db83aeb2075f3c1cd5471908a01b4a385901a6a6218cb4d58ada9ba0fe4b6c809101ce13bcc5658ff8e1e0fa4304465d8cba10e2c7ed2f310be1052b33c40508da054cb3358fb8e1e5c02c79d2f331e5236e012806711b60012c7cc0350f7963de22796daaad70ffc205956ab1eb118ca5c550181e65402c79d39f027e50aac78c39b26a6218c9ff588d84fa6232c77c3f92e1d63b69c08076b1d7089cc7058e985be595ac73c0eb27b5639622e895cb1c70fe4430885f10c6520c97993e500ee03e40bb94dcb1c3144c4ae50718a2641c2c6fc2273035637609b812b231550a6ade94288bd315242f458db90c25fc292fd25f0bd56366201881c876700f41d9462f8d4a18ba193c27d04fe0c9ac6bc3f92d36580404a58d58ae218baae5c0370f4a25744b588472b95634e2a498b0b1a30fcc20658cf8a22511ac66c5392661632e1e285e6b1931a8c3528786b18b63140d758c785ba046ac62c0d90359630e1838b28b1830edc01e91cab17f1c6c3c258bda9ae4052c5dc42b3173266420858b78f6a212ca6a58b58aba59c2ba4c3b72e9162cebea90a0b163172c2f458af8b8216fc2988558b15b04fc0d5553b85be04acb75953ab157))))) (q (q (q (ReplayFast.packedGroup 6 0xe6c1f391c30b86122c1db927b07624834128988ea9e70fe484596ab31c2471aa42c0ad08fa04fc08e5415a41a505442f92f307f2422c92b91c6a82b5b8c93bd1c7211749dc3d1910f21164dba93bcf7f24d149ce25c87c2a4e300dc394840b24df18cc31682490aba5212932c7292a3e102ca79524fad664832904c3f92679470e2a2854924ed442ea8d94e29fe700f47f9508b844e08649064fffac9a125a3e1c0c90f86442cbec936e9ffb08648b447c38192493c90482510f86084c1fb8ffd1ffe173ca8994e9264a4cd43fc87b910ce200c44f9319082609c4bae861903021d2419b978528291f0e84580230f8627d493847c3a4ca49bc8e180c9249e0fdcafd885f0f864822937d75f211549967a89264a49f49cc064924f2f6649c2927d08b07da493ca8b91c2a49f03241fc908b303a49bc245924f27fe5f6c904581db04a1042bedc8d710bd557e2a6955eafb308649044b5196a21042a62d62b298a217a845d08b24114fb69f2935327da3c0abd9d9012651422e84596b3ae9a0322b57c22d03815a0e81a8258ace718b481a947ca9eb53d453aca750f6558661b58488abef1714b4155e787b21802ae8c4052bcd4cfe312933e8163089c9ed403f807e02c41d780e10e31560e9cf95832ff155fe267952caa370024a8d557781ee069aaa2d4cb017d081610296daaa53520cb7d55218c520d5c39a551d84725aaaa09c4650806504aa77cec929da53baa88c35504c153b63a394eca9df1cfc76554ed8e9a3cda771c5451dc55386012973a969b092c5a688c6a98753bc3d454718a7263faa03c48132ad4f2e0009397840e045a99ec4f9081e5184a6a53238e0655da432d32b10ca5c8293ec40b0c6e18c43948646a4eb11f4038839124f9492eb0c88c6811f144c0475087847a5b3a807c23d2afd400e49f8270a003200c1384ff78a3a53b27f8c391077223fa7eed4df005651c27e8c38b16dd3f361f495289f7f075c29a857c9f730504a154fb3842a61ea44bc403087a225cb6d4fa9850e04ec3eb88149f4f1de42d286b69f43075c0104f9185aa1a1c3bd89948af7166435a93bf0ca60a642bd4f8d8b4a4cf2296c69f0a5a60da0e1c1c30c651976327865c8cd719ac32b84389f033424682874519dd3df648e8b95173e11445c54b778e7e2dda7bbc5d70a6d3dc6238951f279620e24cec99d2631134626884cb07cd3d8e1f487032d6506462878190947700ac51d4f5b8d1226525a4c02516913d5e1fc94c29e8f102ca124f3f81ce09f41418027017d3a0e6938e832e623cecba68f5c9d07548473fc42b32020e6273ec1eb30f139160f8972c9c7b5d1cb154dd3ac565804a7a4d2f84323eda693c02517792fee2ea83e92c592ef60258b4984fa0a0c9914b418132597a57cc1e91e05204e10f925c80af4c3c126940704dd013e44488128097015c125804f0096015c57c821b04323df258cc3f924ea104a57cc04f00960284150829f04b22aae1218b26809f012c02b827d16322fec02787ad127e0284125826f16962c9c5a085f703722d224c4c24b1695261e02c80510041013e027953900ad013e025805717f60a7c14a804f071a2aac7c2836b01422ef2027c04f00962fec02b824b01422d2a027c04b16322aac02b863b1f020fdc126804f1ede57ec43087f929c1013e02580570c763e041268bfb1556657c289863f1eee18ec5148f81009e14640508b46809f3d5c14f82a31ee205b40a1866b054634bc4c3898915f2157c052804f088e0ecc7b14bfb85420a7c12c4bf9949a105a5b8d67300f12d36843826a9633085402b43c387865982555c04b155517fe23884ae8097015c0258afb0bfe2d647d44b13806e233c3d987b525e620f4425885f2f6517fe02b82a1053e096402585ff15f62c4c125829f052a0e14151827f04fa2b5c0b48b1906c6391471e82f919192c6613f8ff11f220504a8e8d27020e310a589c3ed0096008c11e80888bff012c57d805714fa3ecc8078b4f119d012e02b804b0bfe08f458998331e9d2c4e02b80a3052a0a840fc81e905420a7c12c8b128bff012c05182950542015c0fc86690cae09f410a8b11165206e459b97070ab1012e05182950542015c0fc85ff00962c560f482151621012e02b80a30bfe0a7c14a8385054207e40258b1903d209fc13e8b15162e0bcc5fd4b1994fa400a025c21300ae028c2ff829f052a0e1415081f9169a3e9c0f48b192fd60dac800804b0c7e2c825a6c057014617fc14a82a103f209fc13e8b4d03d22c541798b16969b015c05185ff053e0a541c282a103f207a458c45ff853e0a541c282a103f219a432b827d1e7e3d1c1148363165a2fe45a68b710bfe156269ac3051b4132f6aa28860995b0d8c4e64ca1a5de60725dec24b168505fe5de817f02ee32f25decc1502f62ef25a6c27f04fa2d345ad82fb16ed2c4e1258b1297f709fc13e8c6297f32c640dc8b4c96b3092cb574afb80de2d6240ccafb10be20625acc02303752d3e979885f27fd2bee97992f118452b5e14f82a304fe0a0c08d8ff72fb12b561118fb695a74bccafb4acd804e27d2565c457081d2aaeb988f5a940b1c3cbed47cf87d207da32fd8350f550c9e1f9970c8503087c4ae41bb85020a0c1c8951080af197c7e883f500ae0c9c2778fa111f21f3c1c88a05131e009c7ae895d03765f92502cfa10cbe) (ReplayFast.packedGroup 6 0x480c1c893ff10c21fe441e8f5104264ca48458bfb29d2483a937c47123564ffc42f92f31f7250acae09160a493080c8799235013246ac3e1814b01920fe49ff964d10c2217c00087c9107a4bcc1cc809508562a5c8b0846d272e5f8291ad073040643cc92491ab246a480c06483f907d649bc215839926a662b443181a50332103c20a84f909121f0c4418471080e5dea937d17b152e1f0c8b0925b82a64e0a924c1750145080e92480c907f2080a820c51f0e0612ac215965a840701cc05094a921160fa410187c308e23f8c991842b20821222101c4f93132103c522885f08564bcc9d1916104065f82924c073013d491e03980a0a48751b4aba523d87fe5b6c938843b07c2547a91ac0c9117e41ccc2a80c8a4570fa4845521f89fe1222906d653240d46ee01b83ff24dd46860a595d0a2e30fe441d935325e6211c431942b2db612e42075103839a0082841c533004126e617c89b88e671b443994fef8ff610ac9a993fc878710c41e196529fdb0fa4238870309591e4609b879096a70fe40a08b5308213fae1e8961c9fd319dcaef95d511693c96792922f03d242ba792c1eb03de41e2719d4d52a064ca2716d6a11bd74bbc1044ae18b9e574a569c14b2341237e29981b290e3199c330848290cb422c16f915a903315242a291f68fe710c4438849c8def199c32984388cff036426a816c8897052c0a0919e87570eac6f385831bd50eae2c485871e49038e1bb80210756038c225453b854a0a5c0fc418bb2821fcc98240fd84ae397a01ac035245501d61fc8818807f0c94ca6403581fa3dfc91a83eb0dee545c8dd93ff10c2217c41e92f3007e50ac90f8035073612245438549248d00fe09f81411c6500d61fc80fd1efe48d401f923d07d61bdca8b91bb27fe217c03a840708e20e441f385c3103a4bccb9f88690fd2218441e85131fda3fa41cc839b085619fc2168a972ada12bc8b888650282049c237853b012202540c6818b0c9a00d415f833510451bde07e8f7f246a4d3c01f923d07d611c47a88feb00ea3fbc84180a31fc6226c2158437073220ec4229353315a211c036886306465374b6c84572db6487c1c8840732665ada07ec6f701fa48d237bc6f707d253b237bc6f711be487a37bd22b220600fc91e86f71fc646ecad19171273e587c09f84ef16ad237e03a8391007e48f4238840707ce1bdcab68fe3237648ac7f58fef07f2028446f8ad32b3e55ba569d24924560fe48818643271a58ac9218b8331c60edc84148df807e48f437b8fe3237611c4915910300ea1f3cc7592468def10ac1cc935310c65a6c91545ed8dee17b4384979490cb3fac7f7924715c255ba07ed4c3220601dc01f923d026646ec096939922e100fe01f923524560fd446f917101fa483484140fd90ca03f48dd922b007e48d4a8b83ed30da491a46fc0ad01fa46ec4328027007e48d491584f307ea237c1e79517210600ac207886110c620f4b1048df90ca03f48dd803f246a48ac1fa94b9027e237ca8b908315a628ea46fc0fd237652e409f88652b2a5c9c01f9235245613cc716921f09663fac7f783cb07da491cb0190831fe602642908549071e2e6a432d22b007e48d488197c72aa103f601f923524560fd407e88df220503f601f923524560fd423280fd026a122454392470b966364ae340fd807e48d491584f3096605d4293925b22e2009c0568ae90146219407e842b018201746624865a45600fc4329234a4b7052c0ba84b3020204a40b58c50807f53bc01f910324b648aaa77c03f29db440ca549246a71b5c3c923525bad3e62644308213325a1c3cbbb403f807e46ec3d190832456496c9c1c4f92c05496e09f81531c6500fe01f922aa01f0494807403f87ea140401f91712dc6217c42c98090876218c9f28861107a520c716921f2706492420496d52206009cbe99243091615bc841925b076900fe28083f51c5a487c9c19249081205d42598075273e5fe423b813f06a21f3c92381712c0600fc84183b72e1e490a9c1d38322e248ac2808401328e5fe416e85cf2d0d4e0e0a1922b27065f1488153839ea24cf61099512a01f4b843d296d49c674e7c8b84e2d87f64cf49154e2991b2348e1f0977e95370884a744a8787da403a53cc6c30dd627de78993de93bb09f416582b08b2b1654a9949af8cee4e0caef499fa71a577a4cdc99b153629e4261899e9337266c54384b9135d26ee4ee89bb04c627da690cd211c52348c2618e329a4338b469084b71a4938b625c84bd1c593b26a778ec929da3b32b26d5752c025b8aaedc1e903d64232a77c71b29dd4c8e1f49322abb301c4be055a582ea60628fac50d23e928562028a14a2f7146c8bd530f842a4c3a7d3c2d51f4d565605695d8aadb11e4ab648ad82c622b2072c03901c909ee06c827aaaff0384abf4fad80963eb280fce83203d53ce20496c6a6bf102c9af541580e2565293dc3e92b4949de0d296d0a4d30f84aed52539cbe5e74790524f8a1210c4925c46b2cc1422e84580c8a41b2b4cb7051c790be5b228e1c02b09f2492a847c15308da13e444b508ba116493c847517b88e2590a887c84731ed422e8879253006e50543e183f92116471c9ff885f1efe4bcc93480911f7211c409f94b922f5443e93b94f3221e01bca0a87c3080e00f41c883f927fe3dfc430886724d220f4451847107d6)) (q (ReplayFast.packedGroup 6 0x85c87f51a989ee13cc8d751618346619a76bcae915b212f45794b5da9c2331a329cdef2e7e0d2c4f545bdae7e0d2c6f789eb017a16f40d1838b0eea194cb5583d107be0b34a9997db0efa3b5c037973f2b8a4d34bec81a307161dec3be95c7009a14ec8b04653859a02f4a9997db0b7a068c1c5877d0eea3b5c3bd973f0ca65714a578b5d21160fac8d4961129de016c2e0968d23ee049c8d254af87da1802329c2cd017a54ccbed85bd03460e2c3be87751dae56bc03782cd26d202e43298089010606cc1e69073009a028a76bc9a32d56251c3198ed72b8a55024a3c3cb325116f6b9f834b2fb654cc6f780bd128e0e2c4f585bd134612ac7f594af0e061dcc3198ed7848a3b5ca7682252da26054a6090cb02624532c0ad0db02624572b68c225024e04ac86f94c121dd53b6101821b298245f48e4812522214c161e983e309513b5ea76908a8b7b251c2de83912b1a00f47684b5d96ba422c09a812f22b53b4603797d8930b13e44c24b87970e123c2498ee4970f3b442488ed696bb422c8f48127233516f64a38def2e7e0d2cb64838b2fb654cc2de82cd01fe0b34ae289eb017a12ac0378b5d00ba013402d8b870c7a4c125c3d7832bf2373c7df857d072a41ca5aed34d07960f445d78633328a18f425c83b90f862e1c1808b5c8b7b5b246f7973f069627ac4a3838b2a660b34c0a95c50b7a02f425582cd2cbe4da4bc0805d00b6194c3bf857f0c7e373cafc45bd859a571405e82cd26d25e0432a86530efe4fcc2bf86412da2017402d85bcada3139c2558b992da1605605e96c909565cfc1a589472a660b349c183ed175e028c5cc93690caa1134b68c4b9245a4a9c53e92c6a707028c9a65305af021dfa8b0d68d0b8257e26ecc4f316312e669829160972b37642498de497270c04bca49479bde54ccb9f834b033e0df45cc94cb01ee27ac05e8b93128e139cbb88baf27062e54b68981526f6198c3658407280560565c8980988b62eb2b68d6d106022d7c22d8b64ada3124424491770e96040c5b25383a9962d845cf8ba32da213a423d937b17420c049c156d1880e0eec5be4baf87960f3c2744b9393d62e4c3e190d52cbe1c5c48e8b6106022e825c9c4b925c61954331871517262d845c58b051742040c249830122ed2e4e5ca84bd175e116c5c94b9596022c0e22d8b0a89732e5425c8b0f096e2c0a86ad0d50f852e6605e82cd2da112e625c84bd17315cfe166973f31195f6e1a48258afb30b349b490730ca606caa9dc2232a755f4e0ca834b02d925be4b78978af8f0bfc63e57c58e7e33d2be0c0410812616abd8cf292a6532be6578cb708b632c24b7c96708b625babcac74b09115dee05c8082ae7f193c9b454edb12653b2b68d7a909555b2616697a8ad8f1de49b956b793d65ace0ca9510ad570f44c8556a198f632bc17f8cd8a8a7514c064568798ca331c0db8c78acf7334439f8ccc972b2e8c5ca84c3160959be2768528ac472654bd3877b095547168e2993721ad47168e29179026245628e2c12b024a4712b10c6a30d4a1dfa661ccc3199e123466255f9abf247148bc812924cd57e6afc9159025e479ab0ec2df044631daafcc135024e4662aeacd0519fe31baae9c6072fea588aa88c34b2a21332663285871991571e0299502aacf12bc295442988521b6c33655338d4a0d34c46551f86921a9c0ed988caa23480c0b45503834603faa77c05d25c953b686c812721d9538663285891999523607b83c0a7071cfc24445859a0216146385203b23a046a794c1d7270537be166834724064da21d5c3ab1bde3ca29c1c1dd20e54c162498491171548ae228890692d325b44b4845112f533a61a382e898b7316c6748cdd098633d2674c4bd097233a262dcc51189e12dc62d521fa2c212342488ae6a41f02d405c80bd20e624244819771240f113c48352038ca20ba28d5d16115d21234573516195e22e442478ba0a2070ea4a01423ba20608bc11d9238a20743ec118913aa1e731f4642848d18f541ce05c97b0a08307448814c23839e54424ebc6c5119a09341a14281a6c6559c4eb4203a1e61f0c10192072f9a0322101c20318460a04a54908a8503480c83980c921e61f0c1fa8281235641048b0847726461224906c4ff22d25cb40db9902a083480c83980c921e61f0c1fa82812356054cb019041243d43ce06483f9241a080c14091ab24060fe4839851b08e24d3c8798a5931ca62ac1f4951ca4070324901920f240e11c49c1930521e65a6c430883d2bf252a4915520fa60a43cc14091ab24065a6c4309483241d4e0e98290f3050246ac901969b10c2520c28d920f240d482ea3096daa4071f0c064938324060edc9059397b04a5a7a901d20924054e0e9c182812356080c8e55383807a480c3e1920901914c1614091ab0f46481c06493050f864e0cc36908aa71b03dca70510b800a546ca46910aa7070a045a091aaa60b032414091ab0f46481c1fc82812356080c9a6939907da4584845846b2bda59ea611d34f21e50a066119207040603241fc8513269e0a048794c2398460322937c14b09ee49262328896a46b18a412d4c2387f259bc101886110be520c3e487f925e6585461190f322c2009c9a680832cbe0f3c109908b302a56c2101c0c904063dfc903520fa73259448b042038192080c879806f246a02648d5924924de) (q (ReplayFast.packedGroup 6 0x461a56dc129025a43aa3d0ca87014916161be81cd06420c7c301831305e20b343d096c70b0a02f4c7d80b52d66180c15288990bc22d747928adb164a2c745918b1f162e2bd433a874b067a040c53c4b5fa08a07bc87e4b5d973246aa2c2c0bd039a0c8418f8603059a0a942c2863b01ee0e32581cb0316ba040c574874b15e12d765b3874b16c12c0e582874b16192bbe5778b6502062c2a573cadb15d606dc56e49f7842a43e22c2c1cd06420c7c30182cd054a0df444c87a12d8e27dc9f198fb2e0e2c544b48313016a5acc7948b030b0a2b9c5748c8315e12c0e5cc8b02962b0f4c1f28608960727ac4808b03224644c44c297ce96072c0c09293b32ae6479a581d1992ae6459a50ed1e5225e04948cb49f7ae3a180a4b4c3cd07be18223d0c1cd059a0c8418f8603054a18fc1c680f7039a0c7c1be80bd06420b3415286030c7e63ec31c97071132039c3d08b1f166a06dc5cd47a1a43e25a43d08b1521f125a685a851121411e863d092332e3e4882480d7bd175e5f24274458989ce3df21bec0b9017a0734190831f0c0627d42c481d303c20d6cc7d837d12d207d403096c713ee48bc480913093ef2e145c08b7e92d30734190831f0c060df4c7d89f506b6039c0fe81e10c7225a491990f924420fdcb974969920241340158a09008d2406a9c8219253916260cf93d286fb073418f82cd0642180c152889906fa016c2c491aa9133068c3be838c8b130734190831f06fa016c30182a5059a16241c6877d173116260e6832103462e621bec1cd063e0c8430182a50b12068c0cf8b9906f91626166838d0c7e07f21bec321034646aa0e8c3d3079a41020e6c2cd06fa0a941c281a3033e162405e81cd03a202e405a978111320084484891908b6240244cc019241d162616697a90b111f6622d891a8b131624166837d054a0e140ca819f03460e1c6f780bd09561f643bc89eb11322e645b1830122ee040c5844899859a0df415287d9070e1de4166837d054a0e140cf8ba88fb322643ec82cd06fa0a941c2819f1bde2d94166837d054a0e140cf81a31bde116c5b047d991320b341be82a5070a068c2c483870e7a06540cf8969092619ec180896311961f644fb4a1b867a4f824fbc1750276040c5818b0492d30b341be82a5070a067c0d18ba111320b341be82a5070a067cc044899859a0df41528385033e02f45c882cd06fa0a941c281a3017a12ac0cf8b8b0b120b341be82a5070a06546f780bd092222646b28e9f02060c044f591769133162424882cd06fa0a941c3873d070a06546f780bd0ce222644b4858713ee0c0410181f101ee42224fbc0bd143a286c7948e9a92d3067c4b449d7897a0d14bcc49698e7a12443388303116a21e45af896386021bb244ccd171b6a0cf408183010d8627dc37645898b120df416682a5070a067c0d180bd13ae2ba22c4c2cd06fa0a941c38385033e1de4576437d86fa1604bc1837d0b12160416681fa8b7b258c4b280208b130df444c85bd29f22d74a70805d12d116162c4858519f516262c48c6b0b0631b22c4c5870b1233da63bc3d52e9d25a60cf80a486fb0b341be869112d21dbc4ca496986fa31dc44c85bd2e7e0aa413e896918fe0e0c05080bd18f531fe1be8c7712d216f405e838b033e31ee574845b15cd31de0d18775071525a62de8cf10b7a0df405e89d7033e0e2c3b98d0486fb5e0463b85bd2a6602f41be8c7f12d25f1467849d79a1a2b9a329c59d03f50df6bc080bd1bde54ccbed973f06620d2c2de865311320b344eb8c7718f60df407b9369048e0e2c337877f0c7e07ec2558caf18fe32446418c4d19b6335c0a38c66992331446788c69028e33d2641c48d23ce144c9544c7f99b233cc22d8d0a86fb02f42de973f059a03fc972837d1da1316e259994518b531ee6488c9508b6326c64c8779299531de32985bd2e7e0d2cbed95331bde068c8b0838b0e7a1dec64c82cd017a0cc4ae28d0718ee32cc6298cfd19a633ecad7814718d614ec0308cc698ef0cc468386791a0a32d462a8d09028e31bc29d805b15d9051e13c869b038e0b1418188b3119a1e6cbcc963d028e053c126914c93af194c44c85bd2fb654cc6f78c7f0a72275c64e8c77190645843018c7b1902178cb624c83817a5a8464e84ab199a31ec24690f92c3a459a63dccb90402321263bcdef2fb616f444c953318fe275c10b8c7f017a37bc2de88992a665f6c4eb96a1192e597c22d8c7d22c2320263ac05b01fd275e29c80bd04065f1cb768c8518f6321c63b8c7519061b0c39f848913ae230c9759456addb080cc0a86032dda5f62c0ac2030436422ab76c63f2dd95f661c58489033e2bc4579873f15dd5f1e1018539059a1a2c64b821b2116180c3bc8994992f320456e8779033e0e2a63fc5bd2fb637bc16695c51966325c1008c7eaddb08648864c5d990a31ec6438c7718ea320c62e867b0e7e275c4598302ada316acbc1565f996e342c17f8c82a8af515c63e4c9d9916327417f8c74ab5f19d433d8d0aa9db2334b2048998b7a02f444c838b0346067c768cae729965bb2686c45b15dd25a63a587411a1922662de94ed12d202e4a9185bd29da25a4037804d2fb202e41e6889892d302f4b2f9781009a3b44bb88968a9db0b3413e973f05520e0c07f4ccd99625f1c6794cc999923332a70caeb15de162456d54c1a116) (ReplayFast.packedGroup 6 0x330a1becae7033e0b3407f82cd15ce067c0e68055063e02e458b8089079e2c9c1c6877b06fa2bcc58a83132b622c441b9805b2d1a5a1c2a488190252469258ac1cd16220dcc1908b14964f0dec2954b25879e0f2c1a5834d09d922663bd8898891b123c0db848c962f2b9c0cf80a0962b331c76984931ddd2b9e05c81cd063e020c5888ae706fa0c8458a8b17164a068c5ae4b258a9243b258bc1cd06260c7c1be837315ce02e45888083162a02d4b5b8ae50252152486c4b15962210c45c64b1186e62c445bf8b11039a02d405c8ae706e601541be831f0626067c58a913323d202241e796b32b62466c0a08d58962b2c440e68373063e088470b4b1186e602e40e680b515ce01541be831f06262c4404483cf2b62020c0cf96b30a9247a48cd81412462085468e4b118a9244ca57bc215244d2bce3be864695e3067c63a4ae795ce067c923489991322bda573c373039a0c7c10f8b2e95831b0c50d8f1312c507d697281f494f3123c63e8c85190e1d0496541f58d161a8c0e682cd04fa5e0c4ca838106f603fcc4681f511b50dce02a837d039a0c7c19082cd06e61a2c35e899529de1dec05c8083164a020c5ae9709226526ee110913287572ccc59e8b2b166a2b041d58b3f118612dca7645b987f22d421b9c5b906e653bc02a81cd063e29e421445b98b720dcca778ae7137601541be81cd063e02e40419231044e43e2573c05514f3068c29549bba9de07341908b5c8b7353bc02a837d039a0c7c1908a79034602e4573448fa1e6123c2dc8e30891f124c2488e20891b123c4dd8491091a319a247cddd1bca123c6394ac18e961d0471c4a7986e653bc02a837d039a0c7c19080b9010629e4578822b15812bc62958b5c94f314ac2144373a9de01541be81cd063e0c84166838101fe02e4030805306e629e4573c42901062bc45ae8ac1845a44ca53cc31f01062b0421449bb972a31a22dcc48f1c4910a659a8b3b08b62cc21d5cb3d16562cec33886ec86e7073418f83810172020c05a837b00aa0c4c3b4877d085215b41d5920315cd0bbe1b982ef137515b60e6828b016a02e418f8313064209f4353951f311a075c29a87a10db6503c53c4429839a0a2c05a80b9063e0c4c190827d0b725824a8f988d0ada075c29a87a108525dc453ccf2912e726ec1b947a187ca5d0229ac3e307ba008202ac1cd06260c84166827d097202f4b55897315d2015453c83dd08e611d423892e326b602e405a828b2c462bcc3be837b15ee0184ae385b92c12008429a87a095ef170497485b695e712e40d18af314f3073418995b1039a0c8425c81a3017a12bc1e68ae912e6251c58a8519017202d45918af700a2018482089872a6659bc53c95c90cce496257bcb17039a12e40d18b1512e61464591805529960c842c0831f163a068c18982cd071a0284198834d0692051e5938b3d16562cec57b8b3f162219c439f8146962f085458b4b23869605a258bc1cd063e25cc58e837d15812c560e683210972068c05e805515d225cc4a396ab0a521da43be837b0ef62bac353960900c216da575c1cd051602d405c831306420b3413e8aef1fe665142144055816a0b340e683210972068c05e8ae9162a1aa4bb880b915d65e0c366831f12e62c744a396ab06fa2c5cca28529007a1df41bd8375004218ccc46805503ae0eac5918b2595e22ce2591d141224e5bfc8a14b17963a068c28c864700aa2c8c58b83ab07520ee2591cb3915822bc41169140962b2c5416681cd0972068c4b9831f163a1a8c15682a90d4e0e3444c851903f60eac7ec9037203a626c7bd4b158972068c58a834d059a1da41c64b15839a0a2c58a4b1d80465b3a02ac0552d9e028258bc38d0c8e0a940fd968c962b073419084b9034602f45748973128e5aac18982cd04fa1e8405c8aef06960decb378af388e214a2578c21915812bbe1ca827d311a52840d8802095d741040fd4ae987a60f8c2574973897224060d1958c8f43522c21444b9839a0c8405e84aa86fb073418f837d017a63ea1bec1cd063e1e842c284b906f9161601189f4897307341908313063e5f2cad8437d95de09f416681cd06420c4c18f837d2a661e842c297cb2f7a0bc448084b9162a2b6476b8af115c62bac56e8af315d21b0c19e86790e8225cc60d8722962b0734190831f06fa54cc13e83130f4216140504b03a46e086462e44b984fa0734190831f06fa54cc18987a10b0a02840e68321063e0df4a998aef04fa0b34bde97cb06261e842c28901097129e60d9907292030d2cbc384e302d912e613e81cd06420c4c18f837d2a661e842c282f115de2c0c30196c70bc2240453c84b9311a0dec48e44b98d5212e47b99031025a3e7a53cca79160a0cf45b04b038c061784166863f071a0cc41a589010142532c48e8a79960a2e845cf8b611746040c338873f14f12bbe13e81cd06420c4c18f837d2a661e842c286030efa14aa573cae715b74ddc56d90d70266456256dcadb26ed1616be581a3033e06541bc80f50702047c48085848f430df4a9981cd06420c7cbe583132b1a068c0cf819506f20e0408f8901311a161635186a909723e7c81d8b0315dd0df605e8585059a07340cf8321063e180c152838d0f420154c7d89f506fa0174156827d294218fc3bc97cb162a25a4bde83131e5256c46e783b12d0e4ddc56d918f30a2)))) (q (q (ReplayFast.packedGroup 6 0x53c2ca82ef039a0c7c18980b924ee020c29285ff119311f4ad840ff859a068c0a78899017a015434a81cd063e0c4c190827d01725fe493b80ff128e068c59188c908e212bc52097430ab20e3c46d86672e92500c59248c9834614a244cc14f034602f402a8695039a0c7c19082cd1132540c02988c90a562ba42ac8395139314cc83948c9afea559c1f4852a9133073418f832100aa1a540fa81a3017a22640a7852a91335aac1e498af071d17fe44c821f2f4604a411090d88beb14ac29485f50bfd209e1e686070ab11bb6b5583c88ceb2a1c1c74595859a068c0a7856d0b2a323ca778ade8b2b0bbc0a781f5039a0c4c19082cd0b2a08045714595834653bc1c6834d0b2a098c6324595806a59ec66742ef839a0c7c1778add29de31e22b6c34907190bbe0e6831f06420bbc59e94ef1c350bbe0a781f5039a0c7c17780b924ee2cea177c2ef0346073418f8313059a15b47058d870b2a4f8c7064595839a0c4c18f89c7139219ec02a82f10e7e1b04b1f88c9116e0c0c701858708a238247038f2907525a3a2b6c2ef0cf6124c0e6831f06260bc416686c30b2a363433a8d8f0e7e15b4b1f88c327722334588467583464f8a2cac6c304f21a6c33d8493029e068c05e8055039a0c7c19082f1058a165419e8a1b105220b446589630dde1cfc2f086752a661b340e287bf01aa38ac3768e128ceb01540e6831f1c6e5d0c70e4595829e073418f82f1059a209c2ca8674904f053c0d182cd069a0e32376c52b0a52132c25785f52e8519d60d193a71a49165636181a30e7e58fc46188cd2c8212cc29442ef829e068c05e81f5039a0c7c18982f11b12388c70282c50d860bbc713873f0b2a121433a8a1b200a347c0808b228ceb209c468964109661492177c0bd039a0c4c18f8e0504f207d4711869b029e0bc4a9986cd05de071470f8d1f067a286c06a98068b2b02f40e68313063e381436181f51c4619c4178896311864ee450d8d1f016a5aca2b6cd871582343a177c34d09aa0a34a0397d2829f053c17787690efa1cf405e81f5039a0c4c19082f10b2a15b445993b9119a19d42498f3716663ad233acf0f1d3a1b1480296411436040425997d31ac5165679984931e1515b60a782ef0efa073405e8321059a15b42ca84931bb62c5c76a45958efa37c458b8efa8adb073419081a3017a1df42b6814f05de1da41bd873d059a078407f83030b0e16542498ed5162a3c222cac1e10ed21df40e6837b0e7a068c05e8321164e3c322b6c6750ce23c320a7c77d039a0c7c1898cb51902053c1008c98829f0734178873d06f61df4166832106260c7c0fa8769196a34146408d091a0e1b0c0a788b30ce2547c2b68c6f162e332a2b6ccff0605053e19f869b04f24ee44668201200a59043908c99020212cc30697d304b631540e281cf029e31bc162879a85df1df40e6831305de32d41778aeb15de1df439e80bd03ea073419082f11a0a33546838c6f0cea1bb410088c9193222dca8f95d506050bbe57581cd0e7a0bc45798595166219ec2b686c30dda232446188b72772233450d8b3f0ed21df439e81f5039a0bc41778d7f16223cd2177d51f039a0c8418f877d0ed20dec177873d03ea0b3413e83030b0e3bcc2288d79155a540c0298f1520e60754bc34b3f839a0bc4577856d16621b0c39e85950cf61bb446193b90402286c46488b715e61df40fa8b3f0606161c2288e571cb634c473383a9099e651259fc2011cd915b62ca8b3115e62bac3b4877d039a0dec39e81f506260bc459f86a7311a07742b64b3f9d6e19ec360963f119222dc7598eaf06052cc63be81cd06260c8475a877d0e7a2cc49dc88cd1666073419087690efa3cda599c1cd06420bc43628a1b200a590408084b32fa63602598c59515e62bac3b4877d039a0dec39e81a303ea0c844598f33164f073419082cd0cea0c0c2c38efb1e5e03fc58ac0530ad916563be81cd017a0c84786877d017a07341898e9d15e61df405e81f51e161b0c0e68321063e1df43b4837b15d60bbc39e80bd00aa0bc433886ed1192230c45b88cd06063c3c5388587067e1c8476a8f090c1a3ca42ca4af395d61df405e8af31bb52bae57781cd063e0b3405c80b515d62c9c02d8b14964f07e40e8808913ed2c5e030950295e72bbc0e681a3063e0b3407f8aeb15e653bc58ad67513ed2bce0e682f106420c4c0fa8aeb1baa36cc3b4873d0cf61b0c37688c32772233450d8af31be6346c588d0052c82040425997d295e7068c2288d151b96133c2914aef95e62bae0e687690efa0dec0d180bd00aa1a5418f8321059a5aac28c80ff07922bac32d855895d707341908ae9128e5aac05a80b900aa1a54166827d15de522c575855295e7073405a80b90ed21df41bd81a303ea015434a831f06420b3407f8b3900ba016c02682ef0ada16fc779903315de155a1bed77106f907d60fa877b299507d60e680b5017a02e402a96d10d2a3e9c351831f06420b3425581f5299616b41bd876305de2bbc57388191c3227de10f89f695cf2a1c2ac49bb896612346904899843e26ea246c34d05190df61ca83cd2ba615621b9c34d0ec60e320e1c5d50385015605e8055039a0c7c19082cd04fa0dcc05c80b516222b9c0cf8b1701122c541be8af3091a2c9c44c838c86fb0734588837306420df440c4af380b607440fc4819970e) (q (ReplayFast.packedGroup 6 0x6ee1bd9025080a0944012827d037606e44f389e9131e00a42e789a915c2118c235813f29723e5a0ddc1e706520dec812840504a2009479c8669054209d413f827d1bf202341798e411c9617ec0dd863f1cca40242bf902b0dca19f43618e610b9e26a4615856108ce5a9a194c37b204a0944332829f0a721694179863f0bee17cc39a902b1bfa380439f8dfe85e7101413f901f0b8a52dc449881d08c611acad88f9685070a0c1798f688507009413f97f91f2e4094150829f054609f414187a3269e02fc7d6805d04c205a412881411a510bce012827d050625ac21580c684db09fc13e83810651096e2148e8304da1cf41bd827f04fa409412d901f0c8217142c0852506b60f6c1b4817505e60324b5d8329202e1d6c3b585e71126123c15a85351b8236f44cf96348a6b0ad41998371106a20c445b88cd2bbe37cc31a9640891f09fc13e8da11b5636bc31a82c12c6a4f1cb2042f384fe09f417982f51a690bce13f827d18be0bcc63043698a4a3eb41b180c906d20d6c1bd825b0c821604136873d04fe09f419487070ee21dac80b85091b4a26bc6f143db8a4a0d6c13f827d0dba123c1ed452586f6096c320826d0a4a14d42d787791b8514d62c080c90e7a09f429a873d054609fc13e828307021df47d685891b4a317c0bd95111a211626151827f050614cc6f18c7102f6544468d45359b463724299c2bb135d1496136852504fe09f4631827f04fa1dcc6df8dad05f231ca292c27f04fa14946d0830118bd149617d830f18c1096e1bd902504da18fc12d901a891f09fc13e82f7060e368212dc37b0c7e28a432b82a1053e0a54126825b1b0a36642fb8d970b061aec6cd426d86f6199414f87350c863a0c8128fc520560dec150829f049a4c3c12d8d851b3e4cd42fd88031b3a1d0c136437b9d060dec1e98a251f890dee214848f15f60dec7419009006e0ffc80d84b9849607acba9448f88520dec2478e830971139e97796be897355cc80d448f9d063da2214ce831f890f4e7418f4a86f718e41bd863d07a610a4247863914fa407a247cf431e7e16e2214c37b1e963f14125802b085207a4ba944299f8a092c1bd8f4b0c7a40ac31c83d3203e10a442194df0f72405c76d813f07fe40241c8840320320fc4037827f07d6601423886b91f2e4fec0a0851b1f5910a61e2827f04fa204449f85e704e21b74371835b07b70ca406443d3a03e0f4c7e294331ed10f4e9b78f851eba3cec015975725e6217c9b243ab882621844828db086f7122c31c901f004a2ef47e281cd201107d62888034839b092c65088ce8387137c1ac80e1051a198c226414f868203343cd41478ff257b4001810d821a595a07fc02b07f21e7c424886129ba2b2c1d14055805653fa028c05125ca015205cc4d728f902d675481031ae101560e6831f2ef6073402a80ff03ea0c7c19080bd0171015607f84b880a303dc0284053a36646a48d84051828e0734028837b01fe07d402a8695063e0c4c19082f1059a09f405e96bd03860eac05a803b00a60134a5095330d5220640a743ab92de29ac4fb89d113a6116c4f041c3872a0f7c2ab85590c7e209a0a7c9f7075502d605a80bd01fe073402896bd028e07d418f832101732d744fb8428816b015416680b50172008429980510d2a2bc402e8557029e18fc2ac414f81fe07d40e683210efe5ec42df414780aa1a540e6831f00de59d40118089009a0f344e48ae680b31c7c1ce405180aa1a5402c8557039a0c4c18f8055059a15b402c8675016a02e405e805101fe07d4190865b0cce0e5433085310a665adc5918147069a070c029804d007a4fcc273814f1992316c5819138829f12ac0a783da8387073419080ff095607d4010896f14d628dc971899b1439051e13e988d2942077a02cc2cd00aa01641c682a511bd016616681cd0626015405a805901720c7c0fa80ff00a202f42b6838d2d6e0d2c19893e30386139c51b8baf2ee20224010804d0b020c8418f83130a4a051a0e1c27d059a07341898055016a016405c8321063e07d407f8051017a169c1c682a92d6e0d2c9f1859109561a540e183d3009a00f404199450a4a123c6908a1c8a4b169c19084ab103227da1edc4ab091e26ec50e43d38a6a1e8436d940f00420f6c0378a6b076227dc50e99451375070e05e827d12de070c02685350f4200841bec6db281d070e25580832e92316c53c814f96ba27da02cc2cd00aa02d405c80bd00a203fc0fa8695039a0c7c189832104fa12ac1c682a9054a0d2c1a6834906fa27ac4b980590cea053c029804d007a4dc47798adb1f022d74968414f854a226202cc2a50552016402985fe80b316fc2988ae70ab2070c88480a12e91014602a8695039a0c7c19082cd04fa016402d806100a217d405e8525016a053c1e98597071a16242ac860711be1e822c4c34b039a0c8407f80bd095654cc0fa866724b216221e9d935071d053e29285f500a201641e940ff80aa1a540e6831f06420b3413e81a3017a053c07f80b9016a14942ca890100a217d4ab383d387a60e3444cc2a906fa17fe46f80208beb0a941c645958b2a015407f80b501721a541f183dd2082156432d8533311a261c29d4595839a0c8418f81a3017a0b3402a814f01fe1494376852a8a4b16a41c682ef854a07ea07fc14f034602f402a81cd064222642fa80ff0346) (ReplayFast.packedGroup 6 0x1f860e4869f0c1a09dc3f080cd08c23a94724883717270d04a9847e183921a7c3068c0d17ea24dc41b83410d72222c26b882301aa302234ccbe91b6e11846de4273869a1d9c60d938f27260e2c0cf8199276a548439a87530c1a0a343fa84b3070e0acc14d81a502ea4d0c352871b03760d6c5c98273048217ec2fb8699281e1ae426b87e08d330a349da87350ea617ec2fb8175172612cc34c860d0fc202e45f847e18392202419e82790d3e2ebc5e280cd05261f840ac810319be115c6754bf183ee4f225e2cc3b178a30bc61c8be78e960c3c2444baf98020cf413c869f019a0a4c3f081590206216e6518457194920260e4869f106e222cb8d80cd01aa06e45fe4753810217f41224273867a09e434f821310121d4c1398c711b362fc40e580cd260626e2139c58304e62ed42308c6884e70be40818489040645e41398639100a24fc84580c9120a219c20b84110e96632a404cc5f17ce36ac6298d908ea7084c61e8489040609cc4048c5910b631c46f18753020612445d74c5997be31a45f58d9518a7072c45c4c3d85f20bec639938518d52f7e109848904061d2c1398805120a17ac84585fb0bee37a25c9cb931a3634642308bce972730dc5c98bdf1ae235dc62b85f7270a0be46c18491187a30aa5efc67717be31446b582f90bee4e14244908b1ae60a1c3708c3d902a1f5c612c13d00e609125efcbdf18a64e1462c8c252f292f7e17c84890e9611845ef938517c92e4e69e8d371a7231149c28b931a7d30de0dc8bd31a7a118469b4bed8e6a188c14687f50966548462a8bed1af62f842308d6c97db30dc6f08ded08c22fb261bcc03187a3c9c61b8e6118b633da61ec33d04f231747348d01187a071c17c8103137203347c9930298bb31746188bc705f2122428880c898bb31742308cec98bb22e40e384611cb9300e7218e8d1952300c62dc1c7117131566078eb108c23a9a60dc2c9063e0e1a5dec4cd09192ebe33e830f1f512e8e2d383b897434f3cbfe4b9f8c5a076c319457d9f7e15f41ca80209737175431c862c9733143cc844b95886a10dca324b9186ca085cc1f4b8d8b9608849ab4b8b8b96262a5c3d4c32df5209e413839c970b1504c5846ed8e1e1bb25c0c9c92d551bb61e489c90dd92dfec96976496cf3c7478f874d1d852d9628f9788967f4c8c31f8b3e96c32e845cf874d16dd248627c89212df52d763838b5187023fda59fd6b12c092cee31c96308b2310ac2c84b338b8a2072598c24b26752c9ea4597fe875b1aa435383ac964b1b74afb4b2390c22c5e109992c962b0a6c14b8170962311c428c8f71094d2c0e1ef83cd047a2bce37c86068e171a3c21c46f98df21c2ca0747a1842a1e82578c1e9130d2bbe1f6938295d71b2c9f44ae78e1e0f2430082133199136626c952495c7072c30988a095c30cf49ef81590fc220aa565c34b02e12b061b2983c955b1c74a56861b078e1574262843b07652a4e238978894f3172cc6c4a6b881620ec69189d0946f1714930489d846652dc44e940b2df528a623b939f2b2a05c250ec03d076e01a24f4c0ad2b1d279e116820293c3109426b848293a71b0c50d49d190764d4c46c886309de63424e4c3e12b3e56da4ddc5191fd9267e01593ed0f6a5afa42ec41b229a086410d8217219221748ad40e380de008c071499b808215dc1d848df8a0a3ffa3d0c24d2e95106e20d91591cfa453225ec4652a2a0c2c24a441ba2a6453420d90c92a721ea49f284bd22ba1e848a8848b15f241623d0d14d08364324a9c948310c2237c8ad84bd22ba175431c83f312ba1054282915f26621e848aa441b91be456c25e915d229a106c8a894cd0916092482c802b15f22a4cb5f47a18a72550220dc3f311be456c1f684bd22ba175431c914d1f1200dc3d08399073614e42a5952b047a453c467824b0f661ed43f687f90006212c105820908360e942e9852d283a2d3225ed14d261e4c943dc84bd119e454225ed14d133607a482c83b7080a453498787f9113e4c9443385cf049a5d2c30c855d2e66454c20391572a2612f420b499b80ae45324c3c02b1e062a4c98c4973ac5625be43089018ff24c3a46fd14d14fa454a44cc5cb044a51ea449c5391e911e8641d91710f425dfa42eca87229d209eab28842903300c4ab180488f43102c8ab475b825a492a38fc227236d1296205863b2849128625284a08d6f0b0433ac1791dd119a616a86b68ccb0b543bd8f5a8cb70d34a3e465787d22fecc9584d08c6b1a248bf43218eba0c841c3428f857e2054407879710660a3c07745ff86421dbc1c345f5884249622cbc7332742181a106c2170419165611e870f322d164629c80588b13128c21c456185420a7c14a82a31eb204a47b74535826604947ce45258b8a101442e448f844a15242e593290bd24c8442182fb2e150f6e10f8fb686f7087cbf54369a5ea28ea194c8212a110a0e0398242837706ec1418e83043e08747b482f3950e0322141c1bb0442407a13ac6e731a507e698793250f724d220ddc1f91f8a0dec81281bb03c20944202975304de00ac01b88051e964024a418afb00f23da20fcc1bb05420a5469381f884b724fc451984507ee1714b8b92f304a2285498c809504e25d7436083392d121304bc29710837710a412d837b05420a7c74181e91e960a0c80b827504c206ea13ac1eb2035))) (q (ReplayFast.packedGroup 6 0xa3426d8649178a1ae2130c6270c3e1cbc325816c823f0d343b3819f18361cd45e2811e81df09840778199069a1d9c1c6829b033e034c18a827309a205c2325d42d0c9302042fe824289a30d343b380ef04c2067c069831509aa1cbc08f8a2308c224da139c28d09aa137c1398c0b08aa3022139c45908c23a82130c34d0ece03bc0cc838d05aa067c06983151822098414684d509be3aa422b8ea284c3034c1a6876701de06641c682d5062a28ac14d811f0e5e05c208fc6d10da606641a68767071a4f64c3084e117a903be0698323062a0bc41a687671836047c13082731cf2352c65b8eb904ee0ae40bb80cd1856203440a879701de01149c48e4f09763ac43118643047a027a25dc69f0cad09ce130834d0ece034c18a8c1b05aa4f8c0d28273097619bc32886890d0e548439a860d09a2192473a845d1ce5192616a93e3034a034c18a82f10c92192c3f0880d110a22840e58e4908ba391a3f0c2b9050d192e3b385812695192615c82770d3e392c14381cb123913463448d4508ba350a25dc76705aa2652139c2d50ece0d344ca86510d121cd43118ea708ba3a6a130c76701a60c541a6819f023e304435e8c0683b70b547ad411f869a1d9c0cf80d306460c541788c1b023e548439a860d0c4609840d284bb17ee2eec6098bf5181e302c15d874b0396301c3308be903b6161c13944bb85e20b1c3248661172509861a68767033e047c39a86232a420a340698323062a0bc460d838d05660b442688649177a12ec1308459143d192634d86491b4234cc64f8e7b1c7639dc73a80cd0ce2071c1a0858703b61d2c3258753a83e1aba324c67704ee1a6c143880d0c9236e46898d930caf072c0a746498cee0a1c40682770d3619246a48e4d038e053a324c677050e203413b869b0d561f840e4814f08c23922268c6230c1a2fdc49b8bbb182624d45fa8c0f17d2071c2c382611816076c3a582738c92577c45d856284c3187c26880810141067e0cf9308823f034c18a834d0ece306c08f82bb058e2fda08fc0d3062a0d343b3811f034a12ec13089370a5614a432b872f0c85098622c852b0a5213343978a1f0cae190a0edc46104c2303a08fc0d3062a0c8c0ed834d0ece306c08f82731d2a198602f96dc84e70bc413986bf08c22fdc60986772f69076e51084611269047e36886d30cc21a6c0698323062a0bc41a687671836047c3a98ea71cea35146058bdf04ee19dc0e281db050e392448ec14f10191d4e36886d30cc211846078c1317be1d2c0ed803504962fd208fc6bf0d56034c191831505e20d343b38c1b0fc2047c130827388c22eea130c46117d22fdc60985870cee1d2c24897910d5d047e36886d30d36034c191831505e20d343b38c1b1cea36dc5118c0b1d5609dc0e48c2b08b22034750814f1c9218a4c30864309ba17f41f340d3869a1d9c60d821306b60e2c1c39343271e05d40d2819f03320a6415993b504e61afc364894b0d3e034c08f87e104c239d46588db718163aac13b81c9061e30ac101880d029e03245fc827084c31a7c1308c9f19722eec63082770cee1d2c0e485870d5e22cc0a79235191509862308baf17ed047e34f8e79182236f47548d4b196e3ae413b81c90cfa12441878c2b0406203440a8799029e1f5c4658271027a1bbca94880481a709cc36486d10da60d343b38c1b271e4e4c1c5819f03324ed41c382b3034a4d0c069811f30c2189c3a983e7095a247454a411f8da61b2435f817509661cbc08f86430bc217dc2fe84ad04c21a666388cfb037232aa130c69904c235c405a8c3311730334570469986020be4747426189120324606850b020635dc69e8d830d0226e497686ee81a7252c1a68767271e306c9c98387053209cc36986d10d921afc331838b033e066414d81a517da618434c84b3276a047c0ba84ad17e2137413088b9180230e4244820301a62f743a58be481a703240818ae122fa3034069899c98730c0417c8c04981b1224064850b22ed30065e08455178522e645c84611801300e066971a9803116466e48b9980222e423084591acd30060e481cb08c236525f8c4e507ce0e44a014bed8da21b4c313875307ce2f1600e800d017d252e1a6876727260e1c14c82730cc21b4c3688bdf0716067c0d29343178a189c3a9894b07cd2f161a6876718364d0c9c7838b034a067c0cc838727264ed414c82730cc21b4c3688bdf18aa1b24c3084b304c22fc45e28bed091265240644bf19a76300c6d34bed978a12245f68c310e9630fa5f6c46117cf35b46f08e5d18b633b24a5caaf151e11844a54bdf8c463bb42bf8391080e2f561f386998bfa190a139c34d0ece306c9c7838b033e06649da8387056606940ba934306b60a34a90873509661fd4311875304e631545f685390bee4e1444d869917aa3c6c7468d011af63cc42488bc50cfa040c7d44bd597aa2f7c18082fb19512f7e244908b0dc21d2c8bb8d6d020633b25eacd031afa39ac62d8c3e978b0be417d8d028d3337846d38ded187a2f7a139c34d0ece306c9c793930716067c0cc93b52a421cd43a9828d070e0acc0d2934304e61a642fb938527163a5c7388b9318162eec5d7cbe718252e4e2308e948fc3352c6a2846117a91a6634c87e11a6606e46a347e183921a7c30687e11d5a39e46088e4f106e09dc0668b928fc31f8473a846117ed) (q (ReplayFast.packedGroup 6 0x135c0658d7308ae35a2065c34d0ece196c36987350c4654842598c1b0196094c1638f5b1a79032e361865b09ae09e415c844905660cec40680cb1ada359c34f81cb019e1e6a065c2b30f32232c40a87d70cfa124409e86ef00e6593a016c34d0ece067c60d80d30186001c36987350c46548432d84b309ae01fc0d28175023e03bc13c832305e2084c0658273051a2f745e88be517c2124419d869f091a041c25d8c2b101a205401687d72c0e04f225dc2bb056e2f8c6138bce891b2094bcf428d8ece001c32d84b309ae01fc0ba80ef069a067c069832305e20cf4081804100e604e43e893b90fb6274c0ac80d5185909ce0dd86a5069a034c03f837f000e0f5c3b3865b09ae1b4c39a8623051a11f423180ef091a040c020823d0132419c82f827320c112360dd86a5069a034c03f837f000e0f5c3b3865b09ae1b4c39a8623051a047c19183cf113606940cf8bdd17ca1244020823d0132425c83c81cd216101061a68767033e047c003865b09ae1b4c39a862303761a94069807f06fe54840d28c1b2d46027c05f94a101ca006c15881df0cc2521c02040cb97fa2f4c06a80ca84a734dc7458103019a094a224cd2d08ae34aa130c34d0ece067c60d8bb90576098415d82b7179616c45da441b88ae324a161c69f0d423382146d5a9076909ce1f995ed2ec909869a58bca80834d2c60c401798a2313c22b8bb2800f1d9c069834d1836098400b8007013d005e11e84490c85001e1a687671836034c03f8261033e005cb8e86470bfa001c35c401780fe02641a680d306fe005c020876718360c8c077811f04c206940cf828d058612ec4ca82f102ea09cc022841b02061234248882513a512366208f2b05721a0424644bb8bee090a246c48d0f823102246c10309223ea220dc2f104e6360c5f186c3092219f415c82870f32232cb2786ee84e7160415d867708c209cc5f284910e96258cb9b86ae84e7106c50d86bf04e5106e33b82bb2f410b0e1a68767051a0b0a163c46117a50b0e1bf8323069a1d9c60d8995048617bc2fe8639095a618439a81ff115213741f38a0d08c224c2146c65104e71cd431c824281972f4c0658c0484a71b0c57040cb8d8602360818ae0802f01041a687671836034c178832301de047c03f8261034a09e40cf82530c4618a430f86270892005c32a866f0ca20a34272808d058624945e68bb7178e1ae419d869f0396027c2fe927d0b0209cc2458bcb28060aec3a580cb0ea50b0e33782b90586187c314862304f249f42f085fd0d7225f44ac895712ea1b0c25d88c30dde141c37542c3857218a4311860d0b0209cc2308d011936315c34f81cb1806222c22e88a119ae1a4c67d42738c72112434484ab04e60fbc35c408d8c3e18a4311860d188a2ee4644895b1952072c35c869f0bfa49f42c0808d180611844458cab11421694653408d858e0b0c65597ab18bd005e1a687671836034c178832300fe09841298449034a005c24686bf0486188c3b385e10bee17f431c86b90cd2256c4be897512f24f4404685831fd1005e1a687671836047c03f826104a611243138623034a1a940dd872f09ca106c210866d048617dc2fe8f77002e1ae2224c06f01021ae220dc34d0ece306c0cf80c284e7249422e896684a701041a687671836034c03f8261033e618439a86630ca21b4412989250c8617f4bb683e709ba2f0421c844f177d094e1a687670e6a1b4432898610082306c069807f04c20dfc0cf8253000f005400380be84a7190c2fe83e709ba118422b899519c902d613c84bb19c2094c350814e80830d343b38c1b01a60bc419180ef023e01fc0d2819f00822f0c6288cf3194a4e2464a82b9067a033413c82b3101a203c25d8ced0c4615ec678869b04a61ef2020c0d300fe0dfc0d2811f01de09e41a68767033e0c8c18a82f118361a940dd80c304e62f7469b8d7327120ae415986c31a5a2034407833b27724f7c7ad80b508b2359c20d80cb0562355c06184212806010433091032d4629240ef441b8d361ef46ab81c70cc23462139c34d0ece067c60d80d3018610ac03f81a502ea03bc19182f1067a040c1398c351d16033420d87d50fbe20a409d81591436100c23286c72c19106e15c93bb050e26e433b8f191f1a3c8a139c0ef02060d343b3819f1836034c061807f034a0bc44e988292776106c5ff8c2b057609cc619441ba77603bc361833d069a1d9c60d80d305e201fc1bf81a502ea09e40668ae10966123477698610ca218a41598e871c7e072cb6689951d110ace15c8c2a84e71a247d38929185e06e45f54261869a1d9c0cf8bc482f7040c45c40b9a60630aa03fc34d0ece067c0698c1b014201bc11e807f0102190c05c82730996196a05cc76701a6028411e8213069a306c077811f00fe020432386430c52188c306806f071a0b5416882b30536067c13085a70172112432d847d0966106c268869902f619246bb44d188c21154600817b17b5106e268841b0c9620246ef8beb08b2378a325cf17185e1164788441b9ad630dc68c417b820605ec20d4649986e346a268cf1b17ce30c2224c34d0ece067c139c6b9003a02fa05cc61f01721ae4a59844884c31d9c321806f069a0e34168819f04c202e435c801300d2028a130c767069a0e3416a819f1831047e08f8199069a1d9c1c693d90536067c0698c1b04c2) (ReplayFast.packedGroup 6 0x16d41de83cd001a2a1c244838b06c617b41f9841110c21fe4330808912c2084c2fd813514960c04c13949925a218e496a46618bda0fcc2da83dd079a003404485fb0c9762ec25745ed877a16d4543804b07ba0f3400c83d50722404c32585ed095e12b421584ef2fa1192e1c883bd071612241b19295026a2582313c217139916d6313864b150e16d2325c3bd0722475c1f983df07aa104442f92f32efe4d249004627877a189c53e91fe8c4f297c1de85b5122e028c02e894d079a003400e808912ee05dc0c189a714860c5425d95108b6b0ef4244838b06c6290a1dec0350b6a0e4431385810c9602641de81fd03d626d2325c0350cc20e448968b592241189e01a866107ba00641ea86630cce189c7c28f87228a452c3258a7d0736452429c863924f63dfc89b4627806a19843348a250c4d19a601a85b50cce29f404c86692e9a4312334c5b5013219d43338e830cd219ba33ac035072243041de81e903fa26d2337c5b50132198c01a8a25218d19a61ef8395001a00641ea801d0c725dfc8dd8f0510762c0c1cd83990a7210aca5795470d924dec06346678cc600d433085b507be0f541c8928b225a4af49618099215653440f492c10c722062331c03515e2101401a86610b6a189c9a492f310be10448558099225919863308035001a00749ea80c08cc301cc37885b48caf086492e465387f26072325c39122420f741ea917113a244fa2fec5a711fd16d62da80348bf30f349a645b5879a17e42da934d225916d61e6934d0bf217f43138ff1001a0e4c009839120ae03dcbad85b5227e111421e8a808b6b17e42fe905700263fc407b91cb001a018c2da862707ba0f544e888dd1236117c1cc4649add61faa313c3cd07224484a8b909e8bfb0e4402285fc8bf317e430fc3910bfb0eec47f45f99fe203dc47f800d0026018c46e85b5123608ac22f896a8bdf0e441dc457b94a65dc449d455b94da29cc2a9c3930722118422a893d27e629a2275c7d9121113760068393003a03dcb9c44d7ab2a2312268c961142e0c0452544cb84260f7c1c583910192132c06482dd04260e441258e2d04124a2c99a83652001132e8d780352426544c1b39229146246ec31c83b889770a6c2ad4449807a641220dc07108ee1f3a1d5c01d02390dc60af87f48677030cc4580be863f4d24b00962a860b5da4b6c42d7888e49d4a0142cd88ca13d4b7c42c78ede19a2161c83d01fd0ae610c9330851f0e54841428d8806541a141c23304a24ce213fc05b09d509ce16893e284c31cfc360963e84a746c428291ae83a708548db413993fe1d344fe411fadea214a077c4230871036e06c835909aa05b417397f90a4d034e06d80d909d902ee06683370f3502de22e896a816b038437d407faaba1322016c0bb016e3bfc75e811f1e0200b47428efd0e9a19c466882c1016a1abc03f8c2108be116476c8edf0d2e55fc2108d610d6e20c49dc89d31d320c6424480d3053654b428c843881a703bcae28ef080ff160433882cd01de3bc434a85f700fe57142a980bd11860c643338ed927723a6413080d31ac103be48685831bae3bdc0e98652816b1d343388cd1058222d445e887926f219d46b080b5184202f476c84932c7e258c35f8e990632569a05ac74d058222f49bc867501de358203fc2cd017a571476c83190926258c74c402d9dfe3af408f8f010e9a02ec16089af1dfe02ec668811f1e023bf475e874d0ce20b042c081391ac201fc7788287101e20cc05a8dd7005a07f4610804503060a3a05ac2c10b0e3bdc99f8e5904ce02d203fc2851dfe02dc03f8dd7005a3084077c45f08b203bc76c402d85ae00b45c441399dfe02ec668811f1e023af43a686710582250c35b411f9dfa334405d80b70ee217ec129811f1db2128c347871102de3a6429586bf1dfe3a1433b80b71d7a0b04143880d2772286c5c4819b1ac1047e77f8ebd016e02ec668811f063a3a641298e850cee33441608287102a1f5c2fd877104e635840bc8103050604e2139c4511dbe117c61081973071098622f845118423b7c26792e2823f3bfc75e80b70176094c742867705820a1c40a87d70bf61dc4244811f090a080c1b58c2484a717ec3b886dd042613bc5338a650d220c9438985f921161b2c1f883ab019102ee05b8ebd05e202ec7808cd105ea0c1474c8e850d9e1a4477e8771270d047e3b8939081770c2c66840b79dfe02dc7428ee701763b9c22d80bd1db102de77f8ebd1dce047c33b82c1050e203c41980b7030e334205bcebd023e1d44160837106620cd41998e591d3209fc9cd80b6823f0c1466840efaafe3b7a069c2f1064a33444e98f008197009488540bb88c2308205cc2d1070902de5338a6508b6118422a8ed918423b7c7a086a901b6108405d80b72b520ac47d09258816b0cd41b7407f83723a12020c2c9063e0e12016c0d9032631d200bcfbb00f5001e1a68767033e047c03f81a5000e196c26b802d002e034c3b380070cb6135c1a686d30e6a188c01682c3033e306ca90807f034a03bc13c832305e20cf40208bcd17722edc5e38bc104c2072c06a80b88083010442d82b90566203405a841b19290106679845719cd00b61a68767033e306c06980c3000e196c259832300fe0dfc0d28175023e03bc178802d01960cf408180cd02b21f743e9813900e60102065c7670cb6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3400e830b04020ae4378872f124a0ad405f89512af20304495818314560ccc1b689ab06b21354776813c86db0e4c081848d090a10e215ac06d04021bc4397892506b60ae4185874d072219fc4d581790c6a0cdc05e8f41141e252c5418277056a30ac51586a101aa203440786d50f3620cca90836d049e04e231ac1790616003400e80c714e624ac2498a2b0666040c2464201801a007410086350527532c0634201801a0074aa2413d87fa250c34f806d0de21cbc492835b057210ac185874d072a0e4c242843726d628ac13c8333129602f44a882bf0306123408189ab0e2255fc3148a830272033c0e582930fae04f4100896a92970c2c006801d141e02fc15a8c2b101a4ee44e989ab0cff0d640cb867e92871a7c036872f0de20d6c15c874d072610e40ff86971dea54845078a83027209dc15a8c2b066a072c406879b01aa26ac49bc359273924d62298a529263031c31a80be925f2ae43a78a9092570e541c992e705164daa492c3dd003a04843ed811c8e5f1cbc3a68747158d24760d088fa91971a9436481bb281d231634788c3872610e245dd26d05cd1c4e34886cf06361c4a45cca5b11530e442d783b890b72a8450581b9137a4d1452f46b787260e4435b48538d2a156241bc06d07ba0f34006801d12fe12bc3a6897b106318d4aa2482588a62a0240ccab515761cfc55c481580da003400e80bf018e068c31a8188901327544db81b5140d1fae081817710b91f861e6800d01111f7605f82d327c51f6e26a82e68fb30b2405f47d58faa1f6454e873f15311f663a2874b158d1f5655f8ac30e822a523e9c49113ed05ee4d08971144605ec4a247d18b5e23fa3e0c94d08be29c2312c3950722189479647998f322b1c3a48a988f331d3c3a18a9c8de31bc455f875115311e5e006801d01891d4e0dc8aa88e6b114453d45898d1e1622397cac30e862afa388c06d0de21d343a196d315851bee2288a328de31d343a78a948ddf0a649a846d1955206e44e046b7899a111234cc6a50d92503a340c9e30b06276233bc3df07aa09cc168856d0c6d19d65308a630e7e299a09cc13913d9132e26589c08cd30e5434385568c4f296c2c18a6087fb0ff45584605836a280a265c9b30e9a26fa1fecaaf0e9a28fa1deca3114c21d3453143058372282a15ccab9156a1d34521418995222ae43a58ab4814b2aec3a18ab880db01b418284cb03120ef401a80a5043223b2036c675099606241ef83cd1f0a3e1c8a4806d0c0e1be4244821d13bd01b631383050312415c33a9149077a01b426586392296029489683fd11da3d240db972a80db0c140c4806d20ae45143139311225901b601a957300da06ec1de80350cea132c1ef83cd23f640fc15c92de80db19d426583bd07be0f3403691fb207a40fc96f8af30cd101b618280350c4e132c1ef83cd0cee1814303853907362114a05806d00f2517cbbb8f551ea61be233bc305006a19d4313954d218919d6a5485490736211403681890c4e0c1482b83bd292243c2313c1890722448431394a92545189e1c881890c4d0ae633486f90c1214e415c430583120e441829121006a54e43d6867530264a8a33ac39103120c14313d121077a475c01a95392906218411586692026404426583df079a1be4304853900b210ac9458627082d19be16f81128cd35ddc01a84cb077a19a42444305806a0c14265800d003a08644e788ed12d60174215892f018a117ca6589e28cd30e2c656466794c2198e22a8a528c9724ec2308a608b6b0e4c1c8891b08c2115446e93f3120d0c160c4830521ba0ef48788b5322590c160c483bd21e20c148968513031244b45378b56860b06241de90f1226e14241ee83d52bde44fc896852b0609132e2da8189099644dc1de84310722192c89044cb831216d4265839507263e1c7c2802f079a0f74257842b072244841de864ba1e244b44cc96e68c4f0e44809901107ba0f341ca839309de1434ca992948b6b132c10983dd079a0e541c983910c4e4044809928b07f216d494a802f12ba13bc25645b58722189c94585b504262af2313c5b5042601e43d292f32b4650ac09f83ab24ba46521d5c3dd075516d610983bd0b6a478a2f6c0372485132e10984cb031216d41c885ed07f24484b7284888bdb062426582130b6a0f741ea801d07e64974208885f006e59349798847227e3ee4a1596db21ba04fc21d94b08b6b06241de839121e249748eb44cb877a478c01a848903120ef41b1838b014223ea0c4c39103124a2c26592c1039a00d2265c3bd0312478c1ee83d5003a00d42da823d09120e2c1b18961024e4654090811d276a04fc26545b5806a06241de91e3150e12241c583630c4d062601a83bd03120e445ac91d683130e442f6818914fa4a8a0c4c5b50bda190c3068647077a012c1ee83cd072a0e4c1f9866309120624333802f0c95199e1ef83d50cc31a9c15482ad0d4a27ea0c4c5b50bda191c321860d07e6104442f884710ce24fc1e6800d0312198404485f90426001c1388249316a31da0c4c3cd001a02141de80a30cce19a44da805b127605f40c48b568cd30fcc208885f25e619a2333c5ed077a028c2da864707e6104442f92f30b66017429586670cd3099c97d4667925606244db4663877a0bc41b1838b0cc328c49c585b30b3616bc51e89b3147e291cc1d88368bdb) (ReplayFast.packedGroup 6 0x1a4c51940d3814a0144527806d148e1d2c51c84d5014a264c52380cf14020aec33e814f12c1033e02880a5149e01b41ca83932996291c3a58a3912c2033c9b580d3146a04ec26a8993020605dc49c80bd0df504ee0528051149e0234a658a4700da1d2c51c8925027605ac4c9413b87260e5402880a5149e033c9b5808d2996291c036874b147225841ee83cd027e040c0bb8939017a12bc29340d387260e5402880a5149e033c9b594cb148e01b43a58a3912c20e4426681c325c6264c08181771271033e052808d2996291c036874b14720f741e686972acd0236052808d019e034c51c8a4302760b6c51885af277d04ee521893902761174519413b827a28c2069c0cf014a023417b8051149e1adc51a891d1466114c49c40cf811a033c17b801d001a068c06040cf811a01441ee839307aa0e4406782a7053e0d341a5834706fa0de454e8a2f136213a4345844d14262a2417d9272819f023416a8387001a007406780d3183624c2069c051011a0b644b480d329960cb2069c7e1003a22ac4f288bb01a5033e06787e113be0f7c1e686071155033e60d8814811b01b4067874b00a202940468a4f147204ec17384cd146a116448e8938827701b4067874b014a023451c813b033623ea09dc08d019e05d4081c0a51326285c361896109a2286c081882910564eec3eb813b092628cc0bd8939017a280415d8c2a82f70cf413c8051014a293c03682b904025b32046c06d019e1d2c0ba805107ba007c0068013003a071c04687d5031224241a680070332067c4ea89a1023a251418880d3144609e4361833d13a605ec41484b32d9a61847768629151e072c4f9408d80da1d2c0e3817507ba00740ce81a503460474472892311ba023406988f6811b03341a6891704f21b0c180833d1436023441484b32d9a618477686291226072c47841c792e2069447041b9868e0b241898386819f01440528a4715860d340678c1b13c61f8448d897b07ba0f340d28a95095a1f4a067ca0f019e0c3c4bd40cf814a291c50781c7019e06e4159895083732a540528a4700a22b0c0ba83dd003a06544d5811d12f6124406982e11455034e1a69394819f0294523805115860d341ee801d101a4ee40678951032a26ac08e897b13a64e5451540cf81ce2f12028c0a500da1c6c0dc87d51032034c39f8a4700a2033c0e3c1a51235033e0678347001a0074a47838c819f01b439f8a0f0d821a741ee8395003a0e44515833f12f6048406789bf05a2109c33b856d071a2abc4fe834b0c2626ac081824b22dd033e25d82fb0cfa0adc18289fd038e033c1c6834b1356053ebd08a1a819f09dc14b82d312a230ac406814f019e1e6a182c2b705f609dc1a486250ada2abc16981c912a230ac40693b90f36286c067c0cf13562a0c267816c80a306e4052806d01a61cfc523871b0faa0b241de838900da1cfc515897b071a12ec1a5805113562544066817706090e26164834706260e221dec06d0e7e0f7400e8175033a068c4d5811d12a225ec066830514560d1c1898c28860b1b041c983910602023425984c3088a2a0a069c06d03721c6c3ea80a514962afc18283bd14ee034c20cc45f12a5034e1ee83d5034601440698528877b1c6c03681b9103206ec0528a4b060a1a5c1be87d505920ef41c6437d87be0f74154834706f90ef60d2891e860b06e4036871b10320c141de85b30ce90ef603681b90e360ef2182c1b900da1c6c18283bd8bde19d2182c9c114221d4c0dc806d0e3620642d38674854b0a9414c81a5071906e6a65806d03720c1405d8f9110b50c1655c8741152106e616c88b901761af40dc42b585ee29420dcc0bb269616c44da94cb0372280a05dc0a5148622a451840a580da02ec38d87430e5e02944548a62817702ec563806d056a1bc41ad8abf060a2aa41de86b7150a0ae41c8845908a20ee44a98a770b6602f4265836d83722842199c1cb11410c16036835b056a0ef415a806d06b60ae41c88ba2856b02ec15a8a630b5617ba15ac0bb056a2ae217bc00d003a20c215ac0bb056a16bc53142b581764dcc53193450da2284209ec5af2bfd02ee036874f027a0ad405d82f70f3224bca90865112520db217bc0bb027a0ad417b848d060a22a43128a670d6e548432886bf0daa45fc49489b514a2296c49d8a531432297415e81c90cf6033c350841904f20ccc9834305891a0c14550448d80da1a1c8bf82d9014a29c44a686b7104902ee09e82b500da02ec24682f70afe14b405288a914cd14b61ef83d507221adc3ed96d3126e1afc2d2852d26ea0b6431845a587aa17bc454859f275d14b63068a5f136a294452d8a531432188c33d841904f214b452e457fa68a299c49b86511252297a246c06d0e9e15fa1b6c48d06d902ee09e82b500da1d3c05d857f925e5eac2bf836d86da0b64546457f80da24bc246c5af14ad0db64db9373066b06e450340bb827a0db405d42f787261a2441b843885b3169433440bb856a01b41ca8393014a27e44d386b7066a2a04350830515420b6434389bd22fe4dac15e81c704ce2534513817d04f20bdc05d87c4860b297c9a289bd29960c121b6c13d056a22a44b24357872a0e4452e842713690ad6036874d12f5080610086230c520ff40e58138840307140368395072215fc1fe81cb039204e426583570f6104f6036874d06b6)) (q (ReplayFast.packedGroup 6 0x1cf4338839506160dbc41a8833116e21e435782610dd6160452885e126b9013e346804e853b02345308a5b053a0aec0db8a6285770b1400f800d00260074003873d0efa1d944868a3114ce22f419c937906de0ad618585bc853b0234530828794a209de228845f0af502361c983910eee0ad40038a630eda4c3449d829b280624d200cc9170576006404688fe80330a1c00c408d922e0e441dc800d00260eecbad9771011909ce13e86910cd9097e19088c505c1019e16f91648033245c00c806d00ce1dac169408d923648ac481404f872a17cc2ac40198032023447d804f121502360338685011a242a0ffc2b30ab65dc422d873482431a3c34282b2817b19cc2c186ae811b006447d80670e92245c4658922809f1d4448d4019809e019c4818121003202f4164827311ba023412f838712361dd422c8321120d02360338019059209cc4918121009e240c05e808d11c20f34006808507ba0e4c1ea8391054e0d2caca98810352239422684a3067a241a00cc12100ce013c481868f11c20f34006808507be0e5400f801900260f5400e88f31186128c484827703fe0aa414f834728fe23dc12282f9302a23b20ffc12100ce013c481868f00da0e1c14a82d50d32246c3a289228243019c02789030d1e0f340068085064623b4461870f11550236033804f12061a3c47083cd001a02141ca8393011a0c8c476812104ee0a741c682a90cda00bc0ff429d853a1be4455427786fa019a090c01d07ba019c18b8121079a00340428295053e0e3438382771f5902361ca839307160cd41c2866d052a02321c2c29d05520e121bec773122d0cd61ee801d0d9e1bd409089a285b31a1434c428780ce06de1c98588833b1a3c34c404f803e0034009801d009e0674484891700ce1b243528395072606ec33686850b690676033804f2c92241c48b82bb08a2246a027c923122e019c1ca804f0d1a17cc2fe8550809f0a1c0ce890b0576246c027890f00ce06dc22f88ed11ba0c8c8b042bb915223fa0cec06d00ce1d1448d89170fa20672143c067003e0034009801d0eea1dbc275404f91d2013c48b80670ee623fc2d98644809f23a4033839507220a1c0dd84272602246c15d804f0d310aee9d58c76850f23a41ef839507aa0e449d58631274a168c47f41778446080a027c0670d221a343279301072a0e4421381bb02ee4e3cb1c860d05e217e419186f91156276c4e289c313b21a0415d81cb050e013c450408d853e0e12033c08d05b20034009861f00c6019c48b977107121ddc1be85af2f060ff490389b7066a2a321fec2d9001a004c30f806300ce245c1c485af2ede240a1c4c91b07120b6430f801f003a0034009890900c65dc422a890687130b6400680130c3e018cbb8808d00ce245c1c8877d077216041c488fb011a247c1628917120e2384185873d0ce21abc45a88790eca248c13084591206237429980bd11e50efe2a28549247d0ef61c9869708710eaeae2860087130b64474437d8d0e0034009806700c616ac2aa4373872a214a1a9d08b04525b121a1c6a30d4a1e0209cc13915010cfe552894908b229fa19ec4c321a90b6616c89168567156c159845f08ba2a52159c94505662542170c33d12820b8449e433d867a0b8422b8a6c867b29ec22e8a68865b0c8417bc32d05ee29ec2308a82865b25144a8845512810c861ee839307aa0e44222940301c213a2182c3930722038422642f788b2115c54a42e188a6113c4a242d985b23fc216dc61306850b4e00f800d0026007416942d98b6623fa169c5b512110b3e2a49226858f0e4c1c89420814b02940038a4a80a3001c0288ac68573036456542b787c21cda159c45b0aa50a9610b9888850f1a0c14342778a6a1582139c34d0641097e16785fe8403146454941c78efa0a920e1c74113ad06d618089d28347009ca5e419d8d0a0b1a0c4c42509b105ee204899a82ef0d3412f40078dba001a0b6d8c932a9053e1ff9270827b11ccbcd413b8efa49da081c3d124d10396094924e819f14647b840bb826a5fda046c91f000f039405d808d00da033c00381890faa09cc9f182c9020626fc4f181b5141d040e3a5880881cb02ec03680cf000e1f541a68189011a003400e8c1b0fb9001e08180bb011a04ec169856d000e0e441df8013003e0ee42cd81df07760174294839327e606ec02889230d4a0d3426a80e5056104ee028808d017604f409d89550206001c0a7838b027e0c541d589830fd628ba0a7c00d00260e441dd83b924ee5d6a09ec14f124a033c05d808d00a22b0c4aa89b106960e3409e8b14829f033c05d808d00a204ec561895513620d2c25d816d027b133c22c8a88827702ec081808d001a00743ec93e28207001c1c883bb02062534003805d122d040e081805115761adcc18413988b22532081c0cf1569001e52f80cf01760234036800704e619d2003c0bb011a040c4da88ff000e4f8c4e782c90c09040e067867500d9033e05d808d00a20b5406788a927c6299a067c0bb05aa02340288373157502ee05d806d014a0234523874b1472033c29440d382a62172067c0a500da291c3a58a39019e280415d827700a2293c26684d5146a264c0818a170d860bec069410381aa0294523869b00da0ae40288a4f072a0e4c36a936b06a65484306862302720ff41a081cb10362224b228451147a) (q (ReplayFast.packedGroup 6 0xa1eaf99720819b00ac1fc972d0b721044b1981e503da218442f89050ff24bcc04880cd06821ef411085cb2cae179c2f286c30cf214f443f8003083a57b213ec25709ce53a213bc0a3163509ce32a848284bf1bccaa141ff88222184482889883030c94bd4417f8e0664641098b7082fb05fc0c0817d02f22f0a0efcf5108ee026a086c5cb2652210c41d9325103a04343c540d98e7a14a204dc0ad004e56c408e959502e22c5406c9579013602fa0eed60f06364bfa0ebc7430e8e2eb20e3c3250185070eb0091a0836f110c7f941a5800e11dc056958f2b2a4e7c9a783eb004e505425684d3033656ea0cfc3e92f6e56420cec9eb297212046744139861e0c3459e40c58dde5ee205ec00703ae077401040a58076077a027c1e903de48da00cc3810f11004e11b89e6801b052cb524007850e001c027800d014a004c3c28139017a006435883cd07be0314300834307260e4480f940f0e4e1114170804f000e029405e80190d620e4c00983cd07ba12b421c4013827202f40278007014a006435883cd07be0314006860107260f541c884ef0ec2067421584390a32147c009859f0c5a21545228391033d0676143800d129a00345388453009e001c05284ef02720f341ef80c5001a18041c9839108620674222851925224aac90598d0833b00345404139801a0314c16401d87e66344a3083a4803300340278007014a04e43c0400d817a00342d78012801b0e4400983b9009e0f741e6819d001a006400e84af0a4500760278007014a147c009839109ba0eea00cc19d03fd00360ce80190026003400e81a52b8606da0d2c04f000e029428e81a507ba0e4c1ea839109ca4fcc0d541a580320b1c0c982f6833b004c0e1800d07260074a2480130722070c0278007014a03141c9819d0f06147c28c8445067e013c00380a50c7e10ac31e839110aa0e44c5c8549033f477c95995ef250d06760278007014a0f741e687650959031605e80c50b4e004a062c0bd018a097c09cc04f000e02940098789156a070c35b8138818b02f40278007014a097c3c04051b25e5c82003c04f000e004c062800d003a06741ee83cd095a0ef2003c0c5009e0e4c1c886650026070c0d283bd000e2afc4a98459150a1adc222851900a1001e06286650026013c1c8801907720eec02f819f156a03140098393072206941de80070a321114027801907720eec02f819f038604e20d2c04f00260e4400c83b90776017c0cf8a0b009e03143328013072200641dc83bb00be067c0e381a5156a001c39e83910772160429941a5809e03143328013072200640e381c3034a0bc41878273279225ec4b68459124d071e1c8801907720eec02f8ab9033f00640d2877d038e169c25d800700a22aa4a99836d1381031613e80c5009e0a1c0cf8277000d0a1e0e1801284fb0314006801d0ec60a4a0cfc19f157d09de3b482b2818b031402780510ef6004c0e1877d0f822ad20cfc41914ed03160098019033e03141594273853650fa062c04f001a007406286a307be0f7413e868b281e1b6c189800d003a644a0ffc393072207fc2ad82b3152a113c9f98a8284bf16ac00941b78146006209dc0e72831048601b828c809f004c006801d0276070c09086a3017e013c37a94ca824306dc00981c302420cb209dc01300320e4409d81b70242097a0dbc013001a00740e181b7018109a602e80be84c30c8c1c5419d838602fa090c013072204840ce82a3052a4f240e187590cd6128c17b41c38032067e1c8813a8243004c00c8391024204ee02e83ba82431a94364804f0f2d02f62f7801281734dfc064408d85a20bbc05c406d84a25602027c395072609ca00fd3fd26aa6002009ca5f037602340278013003e1d7c16c80a4803f013c00f8a56802728c452b8a670026007e530864b14ae0e4422d8a511e82198a009c74900da007c0068013003a1dac53182b50e9201b43b58a63017a23549bc88d110f21b0400f800d002600749758a51024258dc0c385bc82430af415f89b5127616c4bb740bdad5a070c25984b7132e0c14529408d809e006404680bd069a1d740cf8a5f0376048434c40bd811a013c52b8a6714be1dcc03687452f4e2982046ca63000e02343b38a5e811b298c003804f14ae0c84333877914bd013e52f804f136a0d5c1348a61011a1cf43be87710eca28c45318a670d8202f42d4826105b604ec4f7408d809e26d41348a61037601b40038a63011a28c43a38a670d321a3c14342698eee5eaa130c0070e7a19c41ca839311a221e413b8a510d2610e49ae84850bc21ba209dc3390d82001c39e839307225ab409d8720817b0ce436082c1000e1cf435583930722296c31380bd116622144668ae32d5a1c844f7813b896618342228c2314a6130c4cb408d8ee20e541c88427003206941c5852b0cee1c3c321404f803200340468a6104c2013c1348a630ee201b414e8a31034a0e2c191813a853b1d1c1338a672c7227ba134c08d14c2296c1c98391000e1cf43be8765121a28c453388b304ce221446689ef2d5a18942598a5d088a618ca75404f809e298c00386710e7a1df43b28a3114ce099c13486c1067227bc4e786250bee29741b9858714060c0c1838fe91166525446685c50e4109860468a61058a007c0068013003a0a740278a63000e1df43b28a3114ce16f419c86c1000e) (ReplayFast.packedGroup 6 0xdcb26801d3046071cb73885f11ae48da0e3c0372c9a4d3c0ef816b0a260f9cb738b570a7221840a0883d15a60e542ea86392c261134831404b8f921fe4089401d80de014c238833d0816274400e9699073210ac2898b5702822a5c8d2401d881611c44e8839b0a720e64215803700de0cf4238804b269e3d4422a9843014609042778519015660a40e3801d261a017413f98a288ab102c2388a2d07d601bc19285dd172a3faa226d541087111162ea953e887314a41ef838b1aa23aec02e817c883b529cb714419883a1062213c2132d9d1076c118052883304e420c8053083a0c7c2898b57027e0504212d39f22d9107601b964d25b211c42898b57027e0504a5c91a6883304e420c831f00a600dc1f995f50046421c28993ff003a2184433885f107a21ac979884707324becb6d842b08a21844309882108c610743819842883b00d41ef87568833014c0e5c0370a262d5cc68801d02820514430885f07ce20f4979839925f610b40e588a1110e1e343c543fd87160f7c75d43e7af7e5b9a1efc391006a0d9c10143dd8be22e021eac8a529590e56387823d2e0104e609c8394879b3dfc89941478442051a1dec215049653da1cacf7f00a65a6401b964d258e5b9c42f92f31f720e54a1543a58a1a2c6218dc0ad2b2a0c6a1cbc40b1e0e28b21cad48523350e261dd886327ca00c4aa4886110be20f4423839b0b760e921bac40b064e0e2209cc3f32ca604e42ea805306ea44c431c96e710be00dcb26977f081644ba1bac053072a5b9c42f92f306e90e5654380532dce175431c8861107a0e6c29c94af073210ac42f92f306e600dcb26977f1f72102c8cb413987e6594c02981392466144cba398d082735b9c43087f90a264c3c01b8b572c9a04e4964439396fa14ac31f8b8287230d8cb0c438988163c1498e8302870b5724010437d92de104a1bac3ed006e59347dc92c5067e46621b9c1a32d92517209cc13f02822b148ce40538272014cb9890e285c70b8c4f5436f827e09249af4007800e2c9a1b6c00715d50d5e00384a0869b001cc8d40e3800e038a1a0c00720810cfe0039596867b001c5fd4339800e557a19ac0072e250cb6003898e864f001c3654325800e58b2190c00706e90c6e0039414862f001c98a430d800e1ae2181c00707cd00860038020827304e418187a72ec90c0e09c805314fa437a0e9d1f523d904e618183f3027246dc0e995cb2a7104e609c8303061a1c3c5bf821324b90c0e09c805321da014c18b85d507e66074875863906060fa438786010a725cd218bd0ef063e437a189c861061f1fe4adc430d87e63ff47bf91b0841b1fe4152820d30d62172183c21d29d10c1601b827c86076144873413980a608fc1818305043a0c1c1868477015a5fe4aca8add2b1e0ba409c8b3d0ca22ca4185989126d10c3642e82df16560bb49b08c29068e194459e8297165a4da4c61430780a60282182d0e10cae080a181c05306060874c28925d21cd0c0e7bf91c085df126c1cb422585ba2322088c24b0581014e088934f00a50446051802300a604448d68225210e5a648db4225822246b40298203060646dc1f982250b9638f48dc88bf10c20bbc482980f00690c0e003803700de087413e91b917f60c0a17bc0cf09510bbe430885f2bda4bcc423942b2db604fc25f88392365044602980a30046044484382f684a7085425c411180a62d6412991bd05de001c10b824b00de2fec8e882c102210b6627f8ac105ab293420942c185be37acabd425396b20b620a8c2170b9e09441529325266a1fe43dc881f1006227cae893192af611bc138975d0c320544bc283652e2107fe0a984ff16ad04460ef885c80a7014c08891ad150e46dc8d881ff10ba172c1f988bf2cf2217c8d992f308fa5704a1541ff950e46dc8d883f308d657b4430825331a104460298a8705de0b1c16a4053858246c4101811100a646dc0ff91ac860748248d94053800e0fb48d6803706061754acb805316ae634400e813f10be157497992fb13d652e412493b52c4d0c0e8d683f30606094c2074303a3725d1c8d642c185820bde53e83f91626474a177ca7d23a50b0608882c1000e0fb4acb8b59237a47448e7972110c2217c3fc92f3015a092c10b96a5027e631c10442c185820b1c16cd1d5237a0b4eb1588610ff26132163c8cf25e6217c55142c1afda0b048e7411190ba0b1c08882d3235a46dc8d8832704050b4e088885d05de11ac16c91bd23a604bc37383f905a50bbe16a811190ba04448d691b1040611ac09782db006a053c02991b32db20b86970885e822321741708b59022246f2170cb59239d053e2ea814e85b71b94285944b2db10b661f98037042a541c12588cf10ca37aa16aca7d23d104461fc841110c2217c3e492f30221053e31d814e85a7104443085052ed50b1ebf6885d058e2d648ea91bd239e0b462e7824d042e11ac4d442c7afda46b48dc91b10b9e5774162c46b2b990b0e1258deb119d0b068f59759269107fe1f981fe857f1b6417642bd88d63eca15dc96f08210ad631f95408093217c02488470d3e4ef2159c6a70c5d056621582c30731035610e827c809300c41f9886110be218c979884727ca4beca1593bd2caa01240e5834101aa07b43df88230fbe222c2b1852f104259dc2358158853b594c8f54295827e63d2149c4712c35)))) (q (q (ReplayFast.packedGroup 6 0x42408395b31fc643922dac42b0a5916c611e83c881ff00dc00e80ff20c1034e0a580d2874f55641d345a3806e168a2c8c213045e16c21c3c3e90c021644253429b847e22b42ea83e9062e5db461480c9064a146c7b188eb138e51641b289cb03320e1ca4d930505364f222d5c23f1ec50e9e00e83a72ae248921d3c01d0b5600dc1ff85b5235e18e41f485d515ce0324b6b87a5108e0e9c1d1843d244516d62ea83e911f20c949118639006e490c10982350b630f2406445a9825a16a22d5c2e1086618e42ea801d2ab2537ca20883b025a160c8b245a9a446169e9cc91648b4b521c46d450f815a538a170c01d24421694891850f003a0fb4a8b91d9006e0ffc54380c9118e1ecc3da87c90ff2212c170918b067e535495345a5803a5564910450f944a42820c6c36b0a1e06322d1d8b729b5167e89195712551160e979977f28560f5cae0457f806e0074aba8fb9231910ce219801d244a15fcaab90768aff007421992250afe55c42c1457f806e00741f69517235e53ec41d92f32aea3ee4911833f22c912f6acd807a88df13c425e4433803a10cc2bf92a88867175400e8e7d08620e6441d8845108e502ca6a95392562160c205846f2efd02a6114803707fe231c12581c70f661ed42e885d300061fe441e884b04120e64b6d82df086610bc054446f803a18ec95e803707fe2a1c064822906ca11ba2c3d7af0b0d162609f89ea8b0f21c424186550aad02be05780ad0905008603880ad0041160e00e912721ee15fe10a81eb006e0ffcbaa446f88de231a2bec3b9165d15eeb41863084e70c9c13987148ab7576c10145538ab603222a8c5510aa642922b1cdc31baa0c2c63245619cfa449a2adc3df303e46ba2a9c55103d641da2a8c1e903de489229ec1e916bd05de10c81768a6b084cbd6436f87c20dba25bc0f7096d14ce10c98e08a5f04fcc10452d87d25eda1f3cb7d07ce2e0a276c5d50c7618b2275c035088b0fa431d844489d315042189694893311ac24c42c78bb20b1a1f9c5cf07e502f605e857c89cf2fbc02f8c1c89cb0b7c4e3420590720a4c09f843b040a50aa00ed827003913762af87a089b310acc9144d5881638a2265d8fd226d029e053871887e746fc9cc904282731444863401d803a0e7c5ac881302720fccc2890f887e7007426583e907e60e7c45f98b910be10ac42396db09a33f8cb4544cb803a5a6487f44c3aca644c225fd653225d12e67b98b3f227d12de1498839324a0584a0144a9aca644d2252c8ab12b9128648087b28937033c7e643a7881600dc9798847012650ac124813f0c620e9ca4d44938baa1292248c22b0a16511a1b7c03725e6211c049836f285512364698724802f08cc00b4487919e11be40587b885ef146417b430588ca13cca25972085c3085c08941dd85c25c82023c1e922d500761cf8047003a0564029939f027e0fcc2898b5482b34e7c0568477269e0fac0138193033602fc25681dd2b1d0076b4c8305003a0562226c7b30f921fe4089415980e60e7c9888138803b0c145ac801d22da011c5ac801d02b2423c91c415982b245ea182d699073e0c140298b59003a2d4c8b64305808e1e8c5ac801d2d3241fa089c14105be049c089413b8a36115200ec39f00e611bc00e8047004e1e8c09d8b59304e41f200ed857003907fe3819621167d00760238f5104260c140138047073e01cc2c0801d0f46421c0d28e8300de2d647a2908120b62cfc19e803503fe41ea0a7c22d0452422a023d827029e6144023844c829f01cc1cf814f07da545c237444d889a4b32237d8270271053e0239851029e4c441c4ce7d20f1053e01b922f215e03fe5049312808f01cc1cf8581027211bc0234049827e02b49d84047b0a2011c5ac9078808f03fc0248639008e053cc6899010732443c3ce8486829f0fcc1cf8388808f2a1c02486390baa0fb401b806f0816053c0e58a6b2efe0e641cd879d085614e402394af01ce4dec06140ffb0a203fa243d313241248b207fc0ff21622894918447b8816072c1ba87150ad257aa07fc073073e160409c80ff08df545c1e883cb0132012401383f32d6a03dc97988472efe50ac97d96712eb604fc124855d002200e401d81a70c6e54cc05f4147879e0f2c398816309d903fec2880ff14fa41e207fc03700e60e7c2c0813907e629f4904922d2732459c0a380fe8397102c0e542c788f60c0a024c073073e160409c846f058e0124a8b83ed063f3dfc9694049858e11bcc2b804921850b1e039839f0b0204e41638099063e0974aee82570f664bcc56f94f110be121cc6842c788de615c163431f88de01cc1cf858102721234a8b83ed063e48c2246c46f30ae012485842c7809242c4163907e88df01cc1cf85810272615c71e8a7d2102545c1e583cf265245c44e8923a84fb594c9184049804e27d41098049060a09f2163c0370a0a267213ed081058e42ca024c02700e60e7c2c0813913ea084c0ba8049006209f2024c795144a48cc0248aa2827722fc431846f27ca04ea237c03107e622fcc5c886308566444060446184c63942226ca7d245d072e23d85dd060504e602981cb0271106615782a902d229020e5c60d03950f9e28c86428273007409c80530a264ffc5ab885f027e050497995dd273e436a1decb7d170609fe31f8528803b04e400e8418838f0ef4467401d80a6) (q (ReplayFast.packedGroup 6 0xc1dc81a50a465694662981d251e04d4928443d840607ac21e429b800606fc14d4285837e0054029989505090e7e09392e1305d0d5e10f813309790a6e00a8053000602b41fc82850ad225741f4847709de135a142d11b046b144cbe741bf843e64f20add8e1220900565a080150536122c01e815b07d2106c0df976d0e1e0d5c11a976d0836122c2048285244a463c95883718456100ca9c96590f4a4c94979977525c10a16ab985452eda00f401a916524461ab420184fb08da054ca7d884310761e4c42c84c70876162a11ac48b007a3da47b6912721ee44b486891250a8a07ac356840309f611b40a9858f111e223441e8859073a131c215843b095e4ea4a4580f70516030a0dfc29b02b6106c00a848b019216ac0df80c9046a0a148c7812b2dde1e9497084e525610a162a28235266106fe89390f7225a151411481eb0d5a163c44787ed107a06fc1ce8285085603dc061415b8aaa005414d848b073e155c245815b0b72489495492bd045610c428395390f5a4c941b892fd231d0dc62d183708b7355cc21480352442141c21885b88aaf449c87b9123225a15140f584310d5a209a1cfc48b073e155c0adc48b0b7a489480d92a9256208ac218846509e24cb4096815b231d16f6ab984292442488c21884f10b731d6c0ad91648aaf449c73e90f68aab0054064829b091615542ab94432551155e11a85452ae61e449104555a24e43dc0f5853b84525faa226c2490925005614d853b09160054b98976d0836194c87e90d722725a7c42f92f328a90d5e387976d0836111431d851f07023b743c287890aae155439593a903e606aa00ac29b081214ec2d5848b0baa11341fc83e926de3d2410998b90a72182421587090d6a009407b80ab0182649400a83571fc65b2a226c3f9089a194c87e9145082a219c49f824b1581139619e88ad09c90a26125917482b7009407b973b320e4e8c056957902ba056c144865d2fe65f04158453bae620a6c245853a8b6f04bc235843111bd1646c0e91308a77194c7bf9130889b6074886429b800617542db83e9089a18e429d911515ce000c88a85d50c72484c2c8829b0b724a0a14dc0030536484a2dcc0c900f21e942dc96f1230116e601280f72f5a52f229dc44d0b6e000c2dc863907d21754573821f07d201e43d493530a7516e61fc863907d217542dc870f112618022dcd0f507d2175488282290b72446419e88ad062e433c272c23f185213922dcc3e909f25b64430883d0a770e6c29c9112889b000c22685b7000615fcaa887a929064d4c430839b0a720fe422284150a7516de2c18003222a484c11597d52501168e16e95888b07000c2c180031efe3ed490a45839efe445a226d213089a44522bfc653223515a610f80790f524d4ca7d8f7f251d14ee7fe8034889b55cc942443d842a54ba0eec12f03b910ce0f783a286f743dc1bd9224874f43dca9d916487470874bf5439f8c761c145a842e1868207ea161d64703f5035e28d8a5481530094a804043b1e61e92018c12f21a1000e00e839f000610cc054857f01ae00c402192228503118c9974031803a02a406b90770062000c219863905c217541fd846526ce13c421e9703109a214409f887d0f761314a6d871b22ca46ec1eb94b881af000c2bf80a908660e7c140804387da1754037840b060611e431c8f0503962a1c0138043275a52bc23d86910d1e1a141dd80c3018e16dc2e0853b01ad0a062bf80a915de0074001857f150e03241f680a9086618e41cf85d5269a085c14083a305ba0b0a1d1c0ad004e27acad8819307ae120423f8f070086143cabc82990cda15a42bd4281803a03241d1844c820f041c10440a980060b841d3801d0baa02a487b806f07da2a1ca8b80c9235e04d428484312ab65984911846308160c0a054c003086618e42ea857f07da2a1ca8b80a9067e2b5c2c2809b090211fc78393ad295e1c2c1b940a9800615fc1f69517150e01bc170801d0baa02e4140840b0606118c00e80c90b06168c7ca8f990151168e7fc8fb88b0700747d78fab01510a0600e80030afe0fb4a8b8a8701720b842c180370501160e8c680e523b515fe00184330c720b841d3857f08620e6441d85d50b0515fe00e90d1086618e42ea84310b460e64892956b107504260e593ad2a55000e1f483a7003a175400190f700de0c9491181090afe41dca5f8159235d042600e80030baa0fa41d390f700de0c94911803722ca536c3d987b50f92212c084936720ed04263d18023235e421cc2c80c880070fa41d3801d00060cfc084844d003a16e42ddc15903bd16e682581e926ce1b7c781410987d20cfc00e8109224a15fe3d181de82130fa419f810903be0074af790e4821311dc1ff83e9003a545c991912d087a13ec10a88cf038e092c3d987b7078e1fe443e84c7041203fe09f82dd3009000e2ea83e9074e000c084806f064a007407f844d944a428a07fc0030b4603fa1d1c0ff04a708540884109803a28948254003874e007400187a30046421c064810901a650ac3db887d042e071c12583c70582484442e4109803a0e9c0018023210e03242ea83e900de0c943d1918d23b608a4226857e800700dc1ff801d21a2000c1299126800700dc1ff83e9003a175431c85a3224a102cbbf87e310760854467824b0f661ed43fc800310960e6410483a30856) (ReplayFast.packedGroup 6 0xa040ad811900ea106c2458285002a01bc19e8023210e032495882532449005600a8075091601ac0ad841b02320a04037833d050a05ac3e784750046421c037833d02820324176820f24460d8c0f582df1a82023468942858046421c0649165231e08a41b1854503d6092c0e0880704d50a0608c807502b6106c1f4806b0916005414094530e1e0284142833d110623e4574842b2bfe246417981250456463c2a2805885e7449c356912c850b106c050816b0836122c142812522ca55cc8c742858836122c89390d1224a43dc2a2814103d62c1c4718af50f9e16b458584fd160a2bfc24f80611602117c564428182b6005414093dd06790a0600a807502b6106c0b5811900d6122c140854501425614868814115b10a06893918f201e4ac2107d8592b321f2a0adc06b00ea122c0ad820f255248840f58a870a760322107c11900d6056c14280c9026a0fb403a85d500de0a04a59415b823201ac03a848b02b60bcc89192a9041e462a179c15b023201ac03a848b002a0bcc893918f15b6197cb0a42f382320d5c0ad811900d60394868415b80d601d4245859f023201ac03a848b02b652d4893415b8232056c179847d00e201ac03a8409007a175409981351eda0324a5c8025015a0dd40df42f38a8a56142a2815b08fa01d4038811900d6102401e85d51eda14243f98025015a06fc17980c929720dd6b2395952b9205941da832109be18da179c07500d61024372912d0e525724276415b823201ac03a8409007a056c09991250296119427b81bf327e100c2ea92f310b2025426482490e3608d6ae4863682b71514ac2811900d6556c892411980d601d4245801523ba39f48d7406b80ea01ac0378023091600541fc81190836421c19e816b02b6194c22582f3046a0dd21c2c7e50fc61f24979967e86eb01bc19e841b0916467c01190870f86144cb429816846b0cf428097e50a7211141ef838b04690bce20d916b246e0e7c10142358a5235420adc01500ea0464035806f067a122c32991ef09f2122c20d91b500de0cf48f780d3087a263208cc06b00ea122c00a815b046a04647bf922f2332050428993ff10d22a1c3f495f91f46499a08cc075091608d40ad806b07da0cfc7bf92c50a025b640ad806b07da0cfc03a848b046a3dfc9628501050a175403794b30046102401e801510be4bcc42c8118846b08d40ad41198a460fe4231806f0baa052cb5284c904921c6caf0863b0c6e0f7c1c58d5102320e12107c1252b3901ae17983f900ea083c00a85d50ca601ac8b48f49042651c2035c48b0836471403542f380ea083c20d848b002a0b0411a90d702824ffc42f92f32d4a092c87e42c187f26074875425583d60a22107c07509160fe40ad8f7f041e08d4289895d045648ba107c235226106fe012802082130094084415b87f201d4245801502273dfcc0e91e682135724010408fae3253ea03ac015000601d4047811300de042419e92832426008c84380c90452092c16081df23010426001921307da01bc8e6900d20121754940815b08160c5c181918108f2142421881092cd6084c11e886d0496627c064415b8006484c1799281239a4a0c27b814b026a5c943f2940525024d8c9414113800644548e686390baa087c03c87ad0f4a4c94978815b250606fc1f483172302044c57380c8837f000c8e69115043e402c8039281037e0bc4099821f00f21eac99587ad264a1424218944f00b259ac24e83c708d2119c2a5853f0ffe083c3268255105a5e7a0dfc003222a4734940815b2506032409980790f564cac0018431289e2e641e3928b089a1ffa0adc00300f21e94979814b080602541259212811f0054029808f00460fb40378e8300ea18e400185d5037e08f4b67952b1676153c2a6837502b506fe00a8053011e01bc03a84bd037e0cf421c84e5098e1f0a272c06f067a014c00184d727fe21843e487f9022606948c244d780a6131e0a5824b169e5a9221ed2f304965a9221cc08f00de0cf400a80530006485c28997e50a724d3c0d2844502d610e20dfc05307da01bc7418639000617540ad840b03963c141818479275a52bc23d86fd0716144c1ef852b1d85056e7bf93ff2c024854946800d84960032047c01500ea18e40ad800300a6175404783e90e1e180429c98f0811f0fe414d80531efe023a0adc015000606fc02985d507f2056c21e83e9098e135c0938131219e0c5c23b80ad2b1e5e6a26bc3e907f2139419f98e12242433c9ff814109ad13961fc98e1223244840a593ff09af50e4c8f44c787d21114381853916220fe4c7097e5223110f600181bf00a6000c1fc815b011e04d428683c2811f638488b4075800601d40479213250a07ac001828516624452047c01500ea000c142808f0537087c10a90f4811f0fe414280530006023cc70911a850b008c748408f846a014a03ac015000612f403a80c924264a148e6836303d6092c135880510061f243fc92f302260824105918105ba0f142c4809480eb000c25e829b002a014c1428075243249448c38363024e092c047407580de01d419e8513098e07ac20b8867127e5c1421e44c78406485c1cf916280eb131c0f584d7249a01d48b944d787f25c14402893f0f921fe443395fb0226460a263d21500ea458a142c003050912f610e821504050a6e14d83f9002a17541f6831700a6))) (q (ReplayFast.packedGroup 6 0x553c14c857513f504064f5819d05d2158c14b948d0a1d013e00a8aef001d011e2ea8047001e040431c85b1009e01bc19e801500060604842909920ea08a40e7811120bd073e023800f00de0cf42dd4181808e003c027800303b201bc19e8181144a073c8b141d98006013c023800f00de0cf40c0802b2c9a05640294101801e2a1c001800f008e013c037833d07f20404c0e9251252e461c12992188203003c0d28046809f003c0378047067a3a0c1f685d5081207dc23981010c72013c7828339088904060078a8703ba003c03785d5008e576400a81d9067a04041148e7d03fd0776007806f008e00540ec833d20f64e5c83e41d9801e2a1c0ec8a250866080a0ecc00f008e28942ea95d900de0cf48b59237039f5b840a987b3107a580c1cd84ff0a7213aa047c08f01ad068e056847f0902009c20481ed13d6064ca2481a2808f003c543804682b72a1c007404f8812175431c856f2ce5011e02380150006013c7bf9096809f011c00181d9001e3a0c0ad83ed0baa01bc205830308f2118c0e5833f008e000c02786391e0a4eb4a57847b0dfa077451281cf22c507765128202809f003c0ad83ed00de072c19f8047002a000c0ee82ed144a013a0eed2511c8a080a0adc04700060764001818102b63f047de815483b3289490a4181944a485a0abc02b2c9905560ab8154809f48548b182df025e07f490c81ef18c1011e00a800f07da013c19f80d7008e3dfc0ec404f802a003c02780d703fa011c03783ed03ee102415f810103ba08a40ff81eb030218ecbf782730a4236dc6f2830118d106066c68dbb18de0be417a83011b52371c6f882c90301077683c905b03ba41ea080c7c3040641742ad83f902a6085414440d780de0fb40fb84090baa533431c8100809f003c741804f011f01bc1f681f708fe120420485d50c7215bc7829673275a0794a57404f808e005406b8015009e08a400783c103b20a04bf78521011e38543728ee50bf63b82140c409075a05ec03783ed03ee3a0c2ea863b0af615d4aa786fd2d22648434a945c809f013c83c41ffa16e0444832408fa182023c85e41eda76a5e4c17441e58dfa0714aa741d9871242ba06bc6532119013e83e808f20f5011e00a800f00de0fb40fb846301ae013c31d8639008e5cb20a6c2df1b65013e06b804f001e01bc1f681f708c6102474180150baa07640a681fd0782011c6e841d988121754782806f07da07dc23c81cb09261ca43168b9f0aea096433683490dfa1e0434394ae808f07a479281ef008e156c0e7c035025e0b6a027c0d7002a073c31d86392e5a3c940f780470ab604bc02741cf81ae003c03783ed03ee10242ea8027039e52bc0a68586839f0c9c1398483015e1bf421194e6829b5334080c56f020207642bd404f83d23c94027855b03ca00d2080c4090ade2e6c1da86d313c1035e06b8639001e01bc1f681f708fa0054080814d04262b320a6c1ed0a8a0534ba681ce829b3c94b9640d788121754782800f00de0fb40fb847f1d0605340ff857501ad07b698f81ef03d907fe204857b05560b5cbe041eda63e07a40e78f24829b003c20485d51e0a01bc1f681f71d0652bc0e2814d2a9d073e7eb8fd502aa48da0e2c4090aea14dc0d8857a829b1a3c1b940d7aa9e1a54349945c81272c5c03c400f801e00540018093212a445414092128127003c00a80932096289487b409da9be52ecb7e4093812618e420485d50ade40d45cd8015013a027c2bd82a1122a083a04ec093001e005410f94cd049262cc03c87ad0f5224fc9a989a529be4882049c00f002a035c00a809d2aae0054007809303fa154420d9225231e54e43d292f3013e239cb70833d2561024e00780150126035e8259557224d027600795712149024e00a800f0aa2024ca7d8845281654e41bd4093a55206f4912400f802a000c04e800f20920fe47fe9074801f02740498e83002a000c2ea860d0812106cb988f3d2086035c2c094cd0c7215bc81a862d041e205c00783b5114e411404f857b1222238c47a81c5039e159c0a688e71116079cb8d40978002025a06bc09d002a5cc41fc981d20a1027604980152e6207b41428003013a446401586391d06593402980d7219e054cb0184ef09fe07fc89040d7a23211dc27c95c12c050276001833d093644841dd88fd0a22035c04e4285ae6207b40019557223507b60498e83002a175420482850b02533431c856f173640d4107800f102e0ed4453824900061754306809f0af6244447188f5038a073c34f856711ce222c0f68c0327e10a1614297310126106caab925b21ad0a16b988093002a07f404f853d11ce0cf487d8e4522710a060159476841f175431c8f0507d20c0c19a96b10889024e00a85830126083c1409571050a42b4c4d9078850b1024857856f17361ca485a85112de641e2140c093041e160c866802b28ee48bca6682491eae267ca36420f8a0a5cf4049c583002a3dfc82683f90056024c89795572262533412496bf25e6471a049c02b07f210240499131299a15bc1248b9b2d7e1ca4265409380560fe4993879d27ca4bcc43180930492124c9b2913683cb1b94182415b850e2be20abc15309e6580a0aac02b09e65c84b01886110c605540ab883d27ca0e64781842f03da0794ada4119aae64aa2046c5132de501d61fa853280d70d6cc5f401580d6) (q (ReplayFast.packedGroup 6 0xc26ade9958818b02ec053800323c21c7420091af00060c9c8f040bb8176031427f80a70e7a0c2419cc52906720c42184c0bb018a13fc053873d05af149c088ca87062102ee088871d014e02ec27f873d000614a416b41f790ce217c451885903ed0b5e39e825124a5044605380c50176000c27f873d02220a5c1c591c906ca07fe12e824b1ca50446001873d0a4e2a1c1c58111239105ee1f480790426180cbfa978c818b029c27f873d0a52077205dc0a703fe02ec0bd80c4852f14a419c417b85ae0fa439e8003067e0d2438e820307160f7c76687392a6a1ccc9d082970c0257140bd42d7800646e41a482d6818b1cf400191010e3a031486f80a1061105ee1b3817a818b13fc39e80c486935c1c11e858501450cfe8dc84ff0e7a052cb0190810046421c101838b07be077c0b5916f024e312219cc3e90b2902ee0ff80a70e7a000c29380ba86230e2c1ef8ec2817713fc39e80bb0e3a031205dc3f509fe48cc88091b90296104c4348a870fd202ec101430587ea0876207885f25e65e920ffc21d014e07fc38e83e907ea13fc39e800308262184a41807904260c12184c14b32950c162cb994283ff0fd427f80031fce46e4b6f94470262084c0ff82028553084c0ff42858a52034210ec0a70e7a149c03984ff03b9073e9d082970756073a0f4c4010651035618883090ea903161778f2106b64e84b258b66814f035405380c524461f0c0018b912569031606a80a700064ad491180c5224a5c1c04c8af12145031606a80a700064ad46979222814f035415481e9014e1c7412b873d00062a1c0648365043a5e740628ecc843b39bcc308e52814f07a415480d5050a1e8c5439077040600ac2008257043a173c183950b0ff604fc0a9878f014e4592142d22108ca0a141438202850b1004b838099050a41da0f4c2a901aa000c914800308060fb454380c906ca08a4a8b90a9005607a45a642a985521c74200832706090cd6b6b933715810ca638e832784a20a862e782a1261d0bd611782f4860b035487b83db05510c0612b9554855303540019229055244aa07fd5390f4a4bcc3d693250456092ca9d8209012a03fc8c942a980060706a9c87a525e61eb4992822b0806092c104957b012a0b742c4919281ab000c0e082a906021e8c54387c3060a2e4406a4313949a58aa06ac0d520f50c1691d974d21750c061808003055225cc144430180060aa417dc28907ee0bb6b29922c85530aa417681c105522a1c16bc2d704050be60cd871885db0fd427f837c85af173c12b83d5060d0ae618382028553070415480030f460ae41fa84ff08262184431883d27ca0e5457c82ed21210ae627f90812c0604fc0a9939f22dd0aa60e0800305520fd454382ed07ea594c93542a98f2a0fb4a8b82b88383000c0e082a905ae085465e97f085eb51e403c42d787b643ea154d23b313a44f20e0c1c1000613fc1fa82d706fa0aa2177cf2130c23b0a154c00303820b5c1f482a90e3a0fd427f873d0826217c42c966721960bbcc1096d303362eaa177cf2127424bfa154c00303820b5c38e83f505510b6e189841285af0fd427f82d72de60b6c88882ed84960b6216dc3e90e1e5f447a4842b0a72643216bd5532201070600182d705b60704697912f12de58920e0c1c12e7a43ea16dd23b227a124496442d785ae0fd427f837d05ae13fcb9e993121f10b5e001829909fe5bcc15fcf7f24650ae67f2923302aa420206ac02b01a90ace1b48078855b1c74154c5cf04ae5584150c8a50c310a667bf913485133dfc9644287880a173c12b821d13510a1601585cf04ae0ca2140d12d04e734bc9614265a2423edc952425984b24a22131cb2116e6099c5a54259aab244aa107c3cb2bcd060636b818083ff28143764195832a0ae20fbc4011559065e001927c81b7065c06d41f38a0a0f0a0f6c2ad03d907be902841483db0aa412c82b283cb09942308dc483bb02845ce41d9a20a45cc096924c83a7014c8e641cf86ca05ea007c00f039e074cc9391da83af35d46b9873f1ae1003e007995123c5074e28184f523b1073e28b91f509fe47920e0c1c109ea142c91141c1a45a13fc91041a396422ce41318b4a833b2e9c5d5873f1751064e5cf93b70c6505ee7498e8105f63b2a00ac17b002906069da9793185105765d881d716ee2dd20adc6a92fd1053691797d521f904461b28ec2820326145ce40afa5c65322018c0310191023e0c494c8806363740189122809f1ca428e8786808f2ecc626845f18ad0056bc395a92991003ebeb81d28007000c0078047002a42545129212801f003c03785d50812013c04786390ade2e6c81a80af041d023e0078a87008e0054007804f0aa207f42ea95d900de0cf41f681f70192023c83090a320ee054c15f945b1a26092c6c993b706aa07ccbe0408f808e0054007804f0baa576403783ed03ee0afc064855103fa0f040a68a2522c9013e007808f009d035e21882ee811f035c31c84090baa15bc81a806f07da07dc23e808f015f0a84a79404f82b6011c0648015015e42942a2855120ee08a4027945b049619240e040af801e2a1c02380c9002a154451283a32449013e023804f085239f480d404f809e003c03783ed03ee120423e8047019200542a881fd0baa009c56680af269a068c31d85fb02021024330847d03260574abc850f28fa) (ReplayFast.packedGroup 6 0x9248c896e10f6a4f9457c90a6849360cc02a8007258206a41f5847716ca0c220d4d12903520dc48c8418d82a6100c11595392cb21e943f892f32fc250ac04a95d10b864a1c12492bf299e06320d4d129068a429c04f81a9027e086415941a9a14e147c0d681a90702039c064822f27b50d16894822b2a721eb43d287f125e64e7c09f942b2ba24a1c95f848b03190cfe201846d024e0e14c0b43398a9257949fe42af8b8a007a054c2af01510c9ea5c9595015605c2184c3eb0a3e11dcac142ef839a44520e7c38f048e38d20bdc549071e1e8c1168e35174a091c80a842b00b2073c893405580aa001c0bd92ab07f20bbc8e190b085df0fe417791e9029651d420842ef87f213e4b6c88612906062e00e9291303a54e4966818b2265070e0e1841682f7001cbe6817a831b4c2c95c417b800e01540bd809d214d05ee20184651f664afc0bd848b1cfa4ae20bdd287024310c4a8794d480ab001c1778054818b1024c24405582f6015400384032a32428204ec02b0139015602a8007024205ec0c691d90a92031424592ad067e253c8d040c5818a4aa20c6c09931825974954417b800e119420194c681c70edc22497332b92038a090c007024238cc9404121800e05eca1a812082fb10c49fe8873031905ee00383fb02431194a6340558242001c02a817d003a376488b412180aa001c090823300aa001c03c87a5108e2e1c0bd4055861201520bec3f512410156193800700aa122c0be9123282644aa0bec22d00f21eb43d287a90f5620449a9932b067e119419c8403166610c40be433fa6364ab219cc46508062cccc8a91932a7a4ff202ac327071e1524a19912700aa073e0e7805f1dd50c9ea19986920950c3e3c3953706b206aa184c00705df13e458c42df83d6150cb5742d789f23b82035c6dd00d50aa628f838100324054bb781ae852f4d2495f4285843254ba11dc3772fba031a00cc51f0e0e0062090c121222907a6a19912283bb148c27e8ee0839f150cb5c41c98296524a0e2c58d074106ce9549123146e4ab20c6c46509e21b9c24a400f801e2e720bed1e12fce4ab20bdd4d52501046e15581b2800f001c08d9239171a48da009c01304e9046e003811b031a050e32992d682030504c0b40558a9261fa003c11b000e48e401a810102f6050c1fc801d242e3f4c214848b20f6594c91680270a3e00ac99485491076015497980e72d7e649412494cf0bb6040a0bdc007023648e487d817b20f6089cc72400782fa040408d801d031a4b6c80f90392532147c0e4806f0f460fac85c99011ba60e641cd92d9085614e4204964309563fac23986ff038a001a0e4c3f9227645a4c5c823b08564054845419181ee28720bec11b031a05f20c5c099318105f67bf92c68203046c08091b302fa48e400e92170916050eb7f923a8203050c080818b031a57d4245802323e25b3c10992d904a20974987951319324cd40bc9000831b29f408d418b8236007453e92988203046c080811b03160edc29189851dc1040605185230201062e029801d251a0e9494c41438236050c91c91b321f605ec0bed61720f505ee00e92170916637c91d41438236050c8f883f90a6644ea0a1c11b0142050c0bd817d21d2585c827417d84664dba0bdc3b71705050e00e9433223104f611985c504a2101444e8283263228549a495d12eba185c0e494eb00660d14a984133a8c61f0a08dd2b33066488a088c7b32ba1036644a824b283503160f5818a80ff00748b490f480971cf4053804b018a01fc8ed922306d6044406c838b034a000c95a918d0f86093416f811a8223476c00782d680ff01fc39e80a7018a044428b8338822301fc06280a70e7a149c28b873d022101fe062804b014e1cf400191f3236601fc06c87c307160d940d287c326fa093408dce932ef2394a062c04b014e000c06292b523b64494911836b049a08641879408818b029c39e80c50a2e046c2948310823704cc08d80a702f904ce02580c5000604cc09e87c327ee219c49f8143308243ea0a1c1312dd104f6001804b018a04cc08d870f27ee21844339483107a24fc0bd90fb1ee6093415497ba8267145c89e91a3024a2aca08dc0a7018a1cf4293851703b90316053804b000643a48f9954b236502ee111866e80ff029c025800323e6476cbe191e48097029c39e80bb018a046c03f80d90716069439e83df01920fa428180031ea2084c099871d080204f48b28067024e050cc2e804b10f504ce91487c72325036639e829680ff046c1f480c50a0602ec053873d000604cc38e807f02fa03241c583df031a04f406c90f6827b1cf476687392a6a1ccc0e740d984261cf41ef838b08ee0364001813c831b0fa439e80030b2e3b320bec0d901a101fe05d80a7018a046c09985cf08021c74281807f03d24592099c003026644aa09ecec70e664e841c34133800648a40be919306d640a481285030e7a04f410980790f561f9c1428133019104f61b5873d027a03241c5822f1c2104f61f4870f0a5a0f24301813d0d2655ba0bed80b27025b52099ca6f2ff501fe236814300fd046e0628503014e1cf42938311150e02ec06280a70e7a149c001811b0e3a140c177836b24420c2487b411b8a06000c956922908ca2a1c895813310ee585436e87ab0fce602c0c68191232604fc07380ad297205f408d83152fe9))))) (q (q (q (ReplayFast.packedGroup 6 0x3dfc59f90f882e7053c0aa8007000605cc0cc8e8309723a0c0e2969f10c2217c41e92f30352574409f8153271a43720e2cf83167e452a0ccc155000e000c0b99939097e05540038173000664e427c840f10c2217c41e92f30532066402890d304a2054cb524199a9ae4e8a0b9c14f02aa001c7b4912d1eda2cfc001912b224a448c232912508023eca0a7c155000e000c0a790f721fa440487d84f91301053e0aa8199000e000cc9c814f02e607143299138838b13e42078861107a06a6381851f09565e2cb02417382aa06640038003327212fc0038155029e06640018172829f053c8a2417385325a7c42f92f300a209440b9957b21a506660aa8007225a449c00191250332147c001912b1eda44947b480252646581476e83d707c6522c29c853103d6071488a803d076a0ddc1474199a25603dc89184f10862449c2a28199174a64845c7419988ca10042a281eb29f6047c44884e7108620ec307879310b2163c22c84c482ff0074c2f4155800e05540cc81a902fe00d20d4c19902aa001c00181a907f20704aa592dc82ff147c1fc817e8383147c0bf41a9800e0fd427c9899081e084c430992d0e1e1c0cbbb419982aa001c00181992aa60bea0ccc155000e000c0cc954b05110666c4d815482e703dc012938d274602b4c8395792f065fccb05819903360c3a0aac00700060554140803482ab000c0aa9229244650a4910851f07d21c0c97f916508da101418041559a5e000c0e092b4829f194c896411784a2635a024c22b00d9001e0038055029e05cc0aa9227009246dc0a596e32c9a218442f800103be1f24979916d2d4a11b408b82072fc505569188f7f244d012602487a320fe489c27c9603027e054c2124049a462012483f92271fb63f7c0aa40498132489c9188049243600f48e594372cea0edc0f08213077e4c7a0bec03d01ee641c05691cb286e0b2c0e883668093008c04c84f308ca423c44b804922d905ce0038055029e05f48db8173035241fc0eec157244d06a691390ff236e14041fa900f22da11dc522842b064d05f60a78055006a001c0b9922721fe13e41fa8a45313210ac80a951c82e7053c02a8007244e5f34918414f800e01540a7817d043a06a41a1833f02e657d40a582d703be05ac0ee83b71ab507761fa841d22d505ce0b982d7245e0edc0ee434389f246c41fa96d910c2077cc3a885c83530cfc8d792212b5641dc20181df22ca11b40d4848b245214943dd82572af506a691281a929f505ce2808172867f0cfc02983f5003a5b8c90a886103be61d48b1433fa4420d0c23681df22c90876003805502fa0d64c3691af1fba41dc0a584030862119419f9229091648942a0821c86b311947bf8343a35e2204909433f8a4a1eecad04305803a485427c960302a605648b1417d800e015401a814f26da05f2154d86d1c66485210ec5cb023d032e04c80f7019505f6154907702fa00ac201821d24421c1c28f83eb1ea24bfc109810d22c905f6101817d309e4882159ca79310d0aa63d19221043b1194201950c8353534c41d414f80aa001c1ac83f5029e06a486f85010552087482242a9803a43d40508b8305ae0edc87e4173860a41e20a7c359000e05cc02a803505660cfc0d484f907ea10a40a7840f30a643e20a7c019202a1a2438383810a3e1e141a1809f029e0aa40d698c52d02501cbfc86b3086a1ceca9695a927524daa19fc35900aa0da40d4c00703520d62159c00706b205cc02a803506e60cfc1c0986d21f2147c80a80190566009407b81ab086e0dc21b9c00700aa00d40b98359067e0da600e90f4867f0da419f4371af061aecc8393ea86d3405421583f52cb50cfe1b483f52e1e5f34c6f833e86d300741fa985e86cf0edc0fd435980aa52a487b434987960f5c5b242378e020cea0b9c055040605cc0508247046e2ce216bc3f52e1d05ce0b98055006a001c16b801d035243d41a482b3013e41141fa851f2be229621a4c203046e0d22159c51f05650d2687e8541039d0b5e0038055080643dc113803502e6147c03c948305ae41dc04f8a5885af43dc11380790f4a0b5ca2892250916637c91442d7908e5354909417380aa001c16b8172867f48bc245923285af06a4c3690f88353089cc4c41738406488487b8465026e089c2018ab700f9053e28f8707070206b4c62878506b205ca03ac45719c5015619f8055029e028c9a7833f029e06a416b8007069241bc03a905286930fd4015964d042a625c876414f83520b5c19f800707ea053c8e190c4829f015400381a907ea053c124d8bb2029053e28f814f04910d160ef91a4867f0d24003805503520b5c1a28367076e0cfc1db80a117050d9e003805503520b5c1a284d686af194c96f43498352001c16b8055068a0fd4c0e83f509f2104c42f92f324ae47da0e1c50103850d163d18345313645221a2c3450a3e0acc3d1801d313644721a2c7a307ea6074c4d914084930904124433f83be05ac0698d5a8123034c04842d794fa06a2159c3b705ad092627c8e2e8353015400398330352092415995f4861313f419f42b38566464412491df02962c74109824b2a2655ec95f87b30f6a1fb4425930b2572122ca6a92868567077c124d1df2252052c1159539056659642f687a5214e1fc494392f32616468495c848b257d06a60039833258201540d487a3214e) (ReplayFast.packedGroup 6 0x3dc0d58163169204fc02d804f022e4b4a0afc01d016e4a42088d433070204441fc82490a3a632407b81ab02c62d240b084071fe663bc8984111803a445c05bce7f202901d67bf801a802f005c00d807522925ddc9b740758036005c00e8489046201d405b912080eb005c244823126de006a00bc01b002e29f484540178036053c00b80752982044209ed14709164502088c3f90a3a03dc1238e2f17e61174c5c4075845e01d200bc231016e005a07ac6dd038902de1238e19076e15240e740758a3a03dc1238e2f016e2fca00bc231003601d400e814f0f5e005c7b0911708220a64430886710be447c482825a802f053c00d9399003a08c407a87af0256005a07ad36f219d01d600d814f0a3a091c07a835300e903d611680758a0a38ba00dc14f003601d401a8b4101b3147404c80f7035e0e0400f407580362d0403a80b3b0664b0203ac14f0a3a006c04c81810036007e04c80232a45006e0a7801f003600d428e80752eda0fa438192ff0192000c9148257074d01d603a9220814b0edc224816d2e6501d687b80318222510200dc01f029e006c8968075046e00c4382851d07021e14396878922463db47b4843100b644541c0851d01ee06ac26d84e111b253f203ac14f003644b428e801f014a1c141c08074814b4e640648003225643442028f671ed6054200dc01f029e06cc00d976d08e20324991813c803706cc00f814f00364abc09680d8803700c4382851d07021e14396878904da588400d805b880e009407b81ab02c23fccbc180c30d120cea00dc7050a3a0e043c2872d0f1209b4b10800302f649b423e815f040e5c9c00d80b310ae0974a0180f500b60294b32820f0b2615e20bdc00300f608ac0e8812d02f501ee956812d00f506ce00f814f036608dc0018280846f11c499141b3803e000c139814f0366007c28e8381000603dc0d5813f2a721e9497995d1043b5104956416d888610fc2b585730706097c0b641b3829e03240d9801e83d30d8410e41b3845e06cc03e87ad264a000c15281e8843b079c13541e9afaa4ab20d9d399000607a20bdc06d250101ae0018258803f053c00f803521ee01ac088922102f6032480a842b244e0b3c11c805882f704ac2d34111825a169a035c14f003e00d487b922700d604441139229006a1474496807d08561eb4255881102f504469148405244e1714910939922ca4fbc3d294a280d743dc913811100d6488441c813f21ee489c9e2921280d743dc913806b0223122cac3922480d743dc28e921300d60e041ff803701ee06ac09f959280d7484c1ff8ffb22ca489cb8680c8803f053c0359129225a04440d9912b0b8a094411b801f080a09442e280c904624e64868821d06b609c4bb38805020a208210ec0f704625e3c09f821d012908de89585c50a3a448c01883812256101407b93990356434409f82c50129007e80a842b003d08763d99767120a0c2c2f34031a73200c20d9c111036608745ae91290916449c2a080c90462073a10ec48b1ff600c41c0802501ee013c7fb9783046d044628e9129050608741c081110e0e01d2088c3812256171428e9123080a03dc9cc90d1035646fc09f8110850744a40d9848b224e15041c78cf8843b44a406482312845035e373846b01ad06ce177912883030e04a55417b8dba6112035c06b02e504f609580d9a7324652035c0d900d634bc95f406b829e036409e8181046601ac10e828303c2009407b8a1d02f606ca10ed2ad2f5a4052035c233019201ac095807b0b8a0944b7d898b0f5a0c2c801407ba732464a035c13d030208cc28e807b0f5a204449f88a3043a0944afb8a1500d609c210ec407255a11c4b8a9025007a101c0ad9587257606dc224420782be06b203ac78501ee06ac5e48cef09be01d20c0c181025a4e640f4cd2f232506060c080c9070208cc28e807b0f5a204445181e9030203241c0851d204a00f4203815b01ee06ac0b081631fe6597495d4181846604dc373807b0f5a1eac408932b308e4e648c9846b286104f60c0813d01920e04119851d040e1c1c3c2871b043a28544519658840f4ab41449280838b10ac255413d846604f4095939903a104f6119851d00f61e94423813d2db625ac229844f293d04f63d292f30f5a228c49f813c830306041c0851d038a04b49cc9193051246020e2c51d046601ec1c08207043904f69449007201604f20c0c0c9026e08cc0e2807a81b3053c06c818125560a6424598a4830303640a782330302122c14d83811fee1b743838b8525510a6e064814f01b206042458233029e3fec14d812b28a2463a14dc23300f21eb4992848b029e3fecac398e9231d06060c083811fee1c1c0cc418185360324119818100f50a6e7fd80310533009425b41818f5a4c941198ffb053263a48c040d9829e3fec0c083811fee1b7406c96f7232106060a78ffb08160324117829b232209140c094688537032437380d885331ca428e83ff278601ec09f87a506de22ba144c2510b8a00dc9a487ef0f661c6c4828b250f0907160e2821da8664afa103c7ad114620440f4d5f70dba1e1438d8a1483a3464c0369180838b1e9497987ad1022611c9a4928683334aac0f4922082e700d496094332259053e0038b41029d01fe14d807e82ab2b445cb845908a62e9c3058b8e829f001c0aa814f02e600d421490f71ebe)) (q (ReplayFast.packedGroup 6 0xf3c07b806501565f7c07e8fb3257d03f6bef8855298d019601180990106084c0648275250e4924959405980620126000864100660264011934d01ee0f2c1e783d1010609040558381003255dca5593eb0eca01241dc803d286e61bc7fa81fa80930194002803b03f500c610a804900620164001912b04a21014000873d0066173cba582a1038e157438e9115224a0edc03dc4072e650166c19912880930164024406d804a064202cc00307b601ea024c199000200c439e80330c86122c02d86e104562e2a019c64700061912018c031006644b40009123086218fc894863d055e44aa019c22b000200c4024858102ea03f431f808b255e40b4961806d080a0944a37843100f201640f381e30f5a1e943d5853f127e228c979932b04e24c64ae88033066e208c3df88d5111620d42b28ee90c2e186c23785cd0e4503f6bea92ab255a152444e40498c7a08acbea92ae8063158410c97d50231005e03c87a926a6005c1cd401b80f21eb449f8284802f1524c5240018002006c0018017014e00c43d1976d0a36080c024825d01fe440428880fc81ff088cc674049840648a456a90f68063006c5a080310002012403fcf7f21f1012600080170e7a00c40fa973c8063000487b801b002e029c00080312441000600d8003002e029c000804904ba146c288824b1cbd012600d8b41002e0004024801b014e62742038f7f004a03dc32985112fa244c41db8a1d2e6630742d08ef88003006c00b80a70006000403f87a32eda097412b80c9047e085c6fd407f80362d0402480170036029c000807f014e101c1db97330aba10143d0407f8e7a01fc893912305e615140f58431104d01fe08c93992a721eac995825113e2057c8c740018036012400b80a71682000c203912b2ae608ac95d953908921eb421d932500025db406480ff04964bda000c003225654e43d5932b0f4a4bcc3d69325281608ac8119027255a141c21880590a7e152c12592f90412082c00086c7078a0f1c20f882f012a125c24a882903690126024814f003a0fe40bd87a300fd05ee1fc817e829f01240a790f70036000c035c3db2451012600d8003002e029c024806b003a1e8cbb683f902f634bc9cc8f651ec244140a890ce830309441fc801d0f4606048828c47158106061fc821f03dd05ee00e87a32eda447c052925480d7005c00d80a700925db406483650f4601ac128817b269261943dc417b85ea4452024c01b0006012404c825d1311012602480170036029c00183f9003a4e647da9117223e0af48674049829e006c00b80a70006012203dd12b037a4ab2024d39900f60124891911514ea4d22024d53900921e943d592f326564d248c0815f825a11ac2188507092d01ee895807b0439053e5a0801a80934a0402492ac822f55cc94280492575006e00d814f022e057c1fc87a304f905b639e81f52d81045e08b801b002e053c3d183f90a22103443094831efe062a0b1c01d1efe4a420a7c01b029e057c1fc90ff002e1444252415f8036005c28883f92d81053e08b801b002e627428896d92fa2640c00e8f7f10be10ac771911d226621649d1848b076e43648a398772cce146c89d411794fa006a083c1f70825036600e857e8037005c00d922701b21e8c91086e12ebe084cc6940d9803643dc00d8075a952489a00dc01b3066008c04c808304264d341e780f70f464aac00b8075049610c428380ab232211ac73e92b92cc60364943803d076e59f206cc0370732210c41d9325020e1e2a055d907063256c203ad2ab0e7a032438b83650dca341c765812f2322641c0dc95b0803760cc8948219002e009407b91292faa4aac03a9129004a03dcbea92ab0036146c06c92872ae64ae424580ab1439036603c87a500da135495f40aba57e0784a3740a586ca092c17a40758e7a4e64bfc990705ce532c38981b91d91016eaac9286803744a48c8818d2565005e02d8017003602643d18075007a4d348e583ed076e00d453e835680eb00741fc96532529016e00b8b41029e036400bc01b029e005c02d807507f23dfcc5c9137085611c428d992280eb000c03a976d08e2146cbbb84d912d501d61fc80351a5e594c96a405b80b6006c00b8e830006053c03a80a5046e0afc1fb80aa8223594c91740abad36218441e965329f648ba03ac3f9137605fa02dc14f0036005c741800300b6029403a83f9015658ac430883d0352194c26140ab8ca6450a052c03d080e056c28e80a480eb3ed400d405b8036007400b800300b60fe488f962b10c220f4b2981a9222d016e00d801d029e147400b8e83000603dc9cc805b07f202ac128962b31ae2184902813f290608bcc3e8077167e01d40d540ab803a594c4dd929280b7053c9cc801b00060ee41fc969b10c2520c02d825104ba395a03ac38103b1016e00e9189038259449494017802e00d400d805b1efe01d405b923080eb52a405b90f880b7005c2148035029e4e6407b801b040601d402d90ff24623f848b6801d07f211c4095921b00ee101c3d494832e2a4d4c4308399081e10ac22e845b0156030c5e58ff32f05016ebd9801a809f0dfc1bc82b0803314740c040178036005c53e8fb52291005e00d8017029e01d40888019016e44ca00cc51d070263240af80f70356058c5a48161080e3fcc0279015003210acbc19723042625aa027c51d3192) (q (ReplayFast.packedGroup 6 0x11f4205831a80b31fe41834049803a4272018c801060d007e23e831a80374c6c4a795d0801f00cc293800e80331cf431e8006802f101c1db9733007a0422009c22f046244a2002c34706961fd2000c0131682004c04c8023000a0004b0883cb002e0edcba4859d2e65005e0098099003e006c3d1801707f209f40b682a9006a0064176401f803e004a00dc0131682005c0184013800a005c00080130036000c31f803500920164bb6806b07f2440487d8511081a217c03288592cce432a035c013003601643878017000a0124000863f006a4dbc288805b9646105a02cc017000a012400080dd02f5012600b8001000a006c31f80350006004c87b9229080a0124bb682ad2445012600b80052442000487b804901ba484a024d441024216a200dc005002e006c02490ff003a43d424596ff22010126024801b0026001400b800100b6122c32190150a6a016202dc01d2952486a024c01b002e01fc00d8005002e0fe40bf848b057e637c7bf92308037005c03a90f68027001400b80010026000c31f8035003601241f4805b22025fc4430885f107a211c03d90f507325b6c21584d080b75cc400d40498036005c024805b0405006e00b90f70026080c0018ad52451004e00b801300365ecc87f401baa3a4dba009c001002e080c00285811f8e3f0c87b9227044e004c910801b006a190c371860d0916484c03c898b24be25ac3d285c70b92151c21692f3108e21fc97d9671110e0cca00dc017244e000431e851f245217144c580f512d5004e09b86e700fa26443d583c7265650c2002c0131682004c002801b002e43f40018441220101261fc90f9040601942db90ca8027001400d80010066005c00980490f46405487e90ff08560fe42a096968093001400d8017009201aa009c0050036005c00987a321fa63bc87f406ba1fa43fc87c83f909d21042009c005002e194c101923f002648ba002c01b002e43dc5a08017003643dc0119225013201ac10187a32442489c2a0934d000a05f48b2812f01ad01ae01180171d2200c6baf922704260b3ca4b401b800200cc00b801b0062016c05b820280b7088c9b74031802e006c018865307b64902018c0170036000c01883f931de09f2018c073247e08e40a6401b802e489400b806b002e000ca6c9226802f005c018801b00021e8c02d808b014a08541db83f9049602ac31f806d261e1e841508fb3197a544c99a855d082e12d4401973304e2101c3a4913e80db0edc12e87a3229601b4bb6823f1be901b63d183f9227a13fc2098867127e09bc0f0806c815700043d1805b011602941258215076e09741218df4814b00cc320851f0e060fa497f83f90ca6450c7bc8f7521ae3ecc0a8846316ca4432045c0030916194cc19914080b70854c199129000644ac20294e90f421fec2ae82912616449c1db863f2e66101c02d40598a3e0edc1a4901507021c1c224973308420cac19785990ad61a5c9b5878280373ed410c801700621e8c00080a500b202ac31f82811a5e022c813801b00f2092c0f387ad0f4a0cd449f932525e60324138820b04124be4bb6835f0ba65e1495a88292af64f7a055c2191a5e4aec0f5801a80b3000402c8640814b000c24594333149016e892912b065244b200bc05b002e00c43d18001014a02ac001863f07f2032cbb6801d2242447c194911881570074c19911c814b016c01887a3222a085401b983307fe44a400195d72255016e00b80310f460004052805b01b202ac31f976d07f2007411595392ec209943d684ff264a4c3c94d40ab81b2000401887a30156016a06cc00100621e8c00b805b003a000c31e8a7d313a4a8a02dc05b000634bc12c405ba866016a052d731014902ae0558642814b005c01887a300020324052825904ae016431f833505010296001863d014a05ca00bc0310f46005c06c9115224e60cc1ff84dd01dd005eb98801681df44a4001912a802f086408b8003002d032e3d1801d223e0604890407b876e01b4065859d00f502ae11580790f524d4cc5e822b0f5e45a202cc7a300b2000432180ab01de0edc1a497330b3a01b2077c3b7007a0004321851f037603bc2038471145a0ebcb8a81b681df0004065c3b7007a009407b88b100da538c2ce8377076502ae03c87a926a60e6c03c87a525e6152414b928680b308b41159128806301645a0805900620264011800101960edcba4859d01565cca065c04900b100c601880cb00b200041fc8099004603dcbad801131760302065c059000b026407b83b92cfa032ca8d800500760b0a059c4ff020d016602c803100020074059911701ba0fe42c840dd81ee009401e806d076e1674b9983b3080e03741bb85f5018102ce7da803080cb62ec9d140599efe00c2027d40d211608cc8824039aaf203bc060403180622d0401c9833255500e602c800100ca1cf43218031013202ccb0883cb07a2198404c9611004606ec07b975b002200ec01c96472af2030402782b12fe606bc0a385208167019406486e506ca1cf438b80590002190c24580310132008c07b80cb2eb616cc2d780110072424ca7180bf27920b247608c1708b23b3a032c0b300b200c4032800081570f2ca8b40658c7a026401181bb01ee5d6c008803d007600e4060842b0cba0e0c0d781a709de147409f806525560abc956406590aa008c04c8083269a) (ReplayFast.packedGroup 6 0x24051804927fe2184a41934f2a72414a013c08707f2004403f800b2172009c8618019218a13fc209885f25e6012400e909b2d7e5a94abd8029027e419c06284772e4e01b203fc07f00160074008909b004e430c7a780490a3602648628455011502664d68200811700440059053313a002203fc00b004e0044861908b00fe42e400c90c5010e0fe416c8008810f092c004407f8022002c004802721863d3c02480d91f6a414a024c00914fa002c008804880a3532406283c080933dfc85840118006002c0088027009100460288a870021014601380030016004403f8051034a41a2028c07f0012009c001800b212200447418003269e028c0288253217501fe001802700163dfc859405b849a3ecc15084c12a250046001800b004e415400482190022000c005802720aa01e4a41886100fd009e4b980088023002c001802720aa0044045870f2eda42ec1fa808709f2016a045c0110006002c01390550012424411783f9010f002c001809f02722572008c003004e002c85980112f9a42ea008c0270016000c859905527320042013c00b004e021cbb6808b209e00241fb962b10be4bcc128957b208616d4c5c408b804e021c387962b16461c32043c0090016021c1699046804f002c045904d004e022c005904d2c5621841fb83f28117552c004408782ee1c32028c3e900de101c23883030bae0b1c28d9323056e28b404c400bae9a002a008d069025a0042025c1090605009e028904e802307cc85940098016004405583eb0096416c0458027014a41fc05182212bc6021c004960f05ba0c74b2b8fef24fd029601380110116028cb83408b80160044055804b034a416a013c01101564d3c005802720fe022cc41402780160044025905b07f202ac23b83eb264600d4c5c842b22f649fc01380a70bf623ba025c04b016e002c83d83f5014a2a2c83f40b7802202ac04595f4814b2a1c008408b815603c4008404b815600449a780a300160fe400e90750406012c83f808b30e641ea045c00b0406004400e9075009641fc0558f450852029404590808097004405583eb00de002c7a2842900960424231846d0606101c83d40ab80163dfc83c404b8016000c14390808023002c0089045009641fc1fc98eb20d501ee280969d12ba5f945229417042614e42158131020d012e005804b20f2000c840904500222b54101870f1f6e084c835992d2801012e005801120d62304822401180164114008800b153e41fa008c01100164114005800321020fdc025907b013e00d4bf884ff0e3a01ec433895d320662e443582130a7210ac06a8106813f1c0c2088b2322d1012e1f484711376146c07f4011801641e400197c32101002e008804b07f2002c01a809f151648e401584ff2db2580c430886302a620f49f280cb22d9027e008804b07f2002c54583f9006a43fc90692388097012c06680a3269e012c005803500225ecc87f80d7236d012e06684290a36012c22a809f019a002c01a851b0a2202aca528cba8097033428d800b006a00441fc98b9085645ec04f851101e9002e066800b01464d3c008800b01461cf4066804b07f2001c07b98b908223d248b4842b10c2520c03b80b70e0e12ac277877701de178c5d6845f197503be8db81dd2471012e066804b107204fc05540b78406089c09891b680970044025800b26de585c38f400b8e7a004406684290a3e02dc07883f9000e62e42088f490856217c29c9015154e590c7f584ab25e61bfc07c948b001600641df400b81de19042b582410a6e002cb6740f99fa65b847c740f19cfe45ea05bc0cd0a3e1cf4008809f01e20fe400398b9085612ac3b980b681e339fc066809f01e203e43b9851f016d03e6066851f095503c6066809f085203c407c40fd881610fc2b7948881e320e40b0851f072e1ca4456840b1fc60f445cf80f1310903e60668011314e027c02586f5202a080c2388fe327320f2cb8a946b15da4dbc17e8b6281df007490d96ff2439012e88096ff21fd004606680f901fa042c08b8003006a012c0088644804f0be4b0f4011800603bcc5c842b003a1214013934f1ea217ec255894703420304008837702320c1490b4119876a166c1d7410b819a03e400180fd01de042cafa4117819a57d407c410b8e06147c08540f981fa033400180ef0822217c979973121f65b8429780f8821762ec2554107b1f6080a07ec0fd019a041cafa410987ba3d42083c47122f64c8c21583f91f4a00d207ec003019a03f4a629101237226ecc7193f7006903f607e80cc81ff62acc6d803481fb5db4101847107d2000c7f1939908564c8c1cc803526a6218cbf8910122de04ac9e64083804e4d3404183cf013503367bf8fcf1f9603f4066923081fb3dfc00194c5246503de87d815721bd03d63218b9c81df0fdc1fa923a81bb43e4be19100816f06b405b81ae81b30fac44d917b0a3611c4037840b145a0db405280ce81af638c9fb40ab87f2580c9fa80ab01f1032e013963a816f04fc07393f4815711749eb40a587d601bc19285db081245ec28d889b02060db421f8292813310fc08140958282544a045c2570b8a0fe4b15886110be1fe497996890422042c04a407fa0e25b6203ec01d223901ee1fb96de80eb13e428991f080d7034c51d4021804e27ac035802080db0ddc223847f023901ae0ea834e80cb)))) (q (q (ReplayFast.packedGroup 6 0x2ae0049284813f002488a408d80124a02045c0092425021e004900c80fb0024945407b8012428203ac009215501b6004906c80b7002483b4057801243da029c0091ed9012600480492552014c850922103e2261a029c009009200048ec4049801201248ee8009004e46ba024c04b00121e8c024922515e24292024c7a31ea2084c024802b264e55a43cf404b801243dc0008af120950126004802720ed00c6137809f100900762038471060500460048001235d00360f280108013015c0258049006205d41fc89850a46014cb9880750ca600740ba83f9001a000c0049653259e4b2454383b7029649ac6ab836328ce3aea02bd7310096012401883f900a601d43298513003a002401883f9082621a43f4804b009200340019653259e2a1c00b926b0202467200ec01d001a000cb29929280a7003400196532465012e029804b009200c47da83f9001a000c03d923a80a7012c024803107f2015c029865300b600c41fc80490096144c2098867127e00340048023210e194c001806d076e021a036d2790496518a02dc175001a000c00480a10a2601b48a14057803a003474180030012487491d91011fce140401190872f9e490408483b700f9012eb9880310092012c238800d07d23a0c0048053007a101c0ad8653011a0034001825d02ea0024050824b22860edc5a24053803a0fe400680030012447c01190870a26103492a8869034a1fa40809188809711c400683e9003a3a0c001921d11f244047f3840700950126018817507f20024029805700e60284220804902fe144c08883b700b5015e018805312e6015a02dc3930019015e1fc800d0006144c06e841310c21fe40068a870571014eb98803100a6016c02b408781c60f6403ec175001a144c7a48539056a14a41fe405b801a0024011908707f2144c209886110ce1fe449f805b04a2070c099405b801a002401190870571015e0298031088205d400480a10a26015c02d806d876e0ef4006405ba272070c87e405380a600340048023210e58ac43087f900d9014e018805302ea00240508057076e0034001825d2e51015e00e83f9057643d2029c471088200341f48e830012014c0378023210e015c01e840702b6012a02bc441003a0fe402b851305a9014e4b990fc80635cc403e808700a60fe40068003001202ac04583b700622614291829d001a000c12e83f92ca6395412891b08063002403e808700a602ac04583b7004600340019087016a097401891b909f2092c72a827f1cad00c6006800304ba016c10180312d3d016e0048053076e0fe412880b3016e122410b805a816f09440048053076e003431f8e56816b00340048023210e000c8d991f305a61f0a045c3f902260024011800d210e02d404581a51ea2034c99e40b58ca647ba055c07d010e014c0068003001243bc87490df014213e4220969f04a243ac1db81f7170618fc878407d87f20034001800900fa00f420380ab076e0ec404380b5053a15741fc96530f4246c205ac07d080e002401e815b001a3a0c1f48471011a0fe403e8407001200f405583b707621574043800d000643bc3d090de81570fe404380ab0225022e0068003011502ae03e8087001200f4203815b001a3a0c1f4847105820236037804a8117194c8fc40878002002203ec0090002014a03ac00d000612a2006c0ab001a023405a400d80fa0fe405a97b30012000404380750826218442f87f925e6022c24597b301560034065408baf660024000808707f201d4209885f25e621843e4807d018a02d405b80cd028255ecafe97e308da4f2a043c00900fa5ecc043848b01160c7c03e8009016a5ecc0558f7f27fe217c00b92f323360504ae8408b801201f404383b70916035420397330ad6112421f803d02b6022c05a8e8307d611c401793ff2bd212ba06ac0b52f66002400080a10a260f9c1e6408780fa101c05a80ab2f660024043806f0046194c7bf93ff259a2184b6783eb08e21fe41098303049664ea066d7b30285022ebd9908b00fa0fe405a80090156000404580cd00ea104c4338869127e1fa408080b709160354a318251063d0356a31825103be469a05bd7b3016e002400097b30ca60d12066d7b3211601f405a80090156033424580d5063e0944189946281ab01f420380cd011601bcbd9908b016a0fac23883030b86101c00483b72e6615741fc97b30156144c9ff886710d2228c3f481010962122c00b91a6819b01f404597b3309e02de3298f7f2599022e00480ab00020284b54824701160edc597407d816a5ecc03e97b301560074329929f00de0fe40b193ff1ea20fac43082130ff2092c65e80b704164a8495185c3064a0062065d30f25b1031605a80ab2f66002489d8653038604f205bd763015502d6bd980090002014c32991f7091647f44b980ab87f202ac05a80731156638205ad7b30156002400e921b21fe3dfc9ff923110c23d443fc883d042653ec91f848b29d24912059c0b3001102aebd98009000246da053d751172a129a052c3eb25fd027e3f682de8133591c170408b871e3b8c59b40879dc63e2a03fc141314101b625e94e880af4864c20925080930fdc28982da802300446fb4029816a040a013c1eb042a015a008cd8b1c1d002e1258b4480130024013800b0022194c85f400994fa0022013c00914fa002c008802720de) (q (ReplayFast.packedGroup 6 0x89cbea80790086054200ec48b29b2035a00bc14309160232009c05b01d602c2003c0070026008400b8007003a10140138a870192085c168812d10b9009ec19815e8043005c003801d1a5e063200bc007003a0442003c04b0c1a00c4543801700420974003815104a2032407883630091001e03980068043183412e84310a12121400b804b00622a1c00e84050172032412b802106c6043c0db81b50b9e4fe4646846908ce2e846218149028a173c98780bb264a4cd41ce87b91006152c29f9319012a21fcc7c4021880a008406c4017809600c400e860d00be2b34109825d15de095c00f81510b9e071c0139513011a050c0a58016803f142402f8a8707da032409a8c950a462b14269801e806302ac09594b5006102ae05583db020900862e78020815752d402b404b815601cc081810d028e012c2848431021e043407f8405037604b6a8982951f6504ae6978104821b600c02540ab803a0284086804b82ae02ac039810302a210c4025401f950e007a087c1412cd6573cae8410d84a21834086401b8282006a086c25d11562aaa084c0a3269e0542081c485000d03de28a85090279005e00b8138818b05b4ad180fe8177210c42093252656082c10882ff0939012e08193fc806310c41cc80e5108620ec0c593250b9e095cade8211044a04da010d5272cd500760ba80210062012c062801c806300c405d8001025a119402d84051f6500c60ba8013802600860398030803b00040ba802100e6004c21880bb01ee119400e809d82e602740ab40f7822653d409640ab8156015a05dc0bb02ea008403980130002101407b94f50212032411e88ef24da0af4071410982ea0084039801301ee53d4000840527320b4407140f7804202ec000805b018b00ac2028acd0426575a05dc175004201cc0098431000202eca7a82af02e502ee0ab8175004201cc00984050b8a537c41d881d08d64e6406c40abb1be055a054c2210219025e0ba83108123100c04840198006006204ac22903d1024e09580ba80cf0a8c054405f950e069202cd4830125007620285c5003900c601083db031900861ed804a803b5dcc9fe40078026041400381752be9001e003802307d601bc3068257004200c402c96cf0426017c06490870b9e544c0e3813f029605b4c028163076e101c172801d2e6615ac2ef405f85e2069202cc2570062016406490870376025407f405984ae183412e83eb00de0bc410b83631ea2090402480f70356173ca8981c70212052c06e801d01e9012617881750282049c6218ba1191900c62028157210e173c064994f0ffa4c943e687b9034a03640338141024e025a010c25700461714202842715365df44d487fb0dba118c9a993fd0856610a00dc14b01e9001e0ba800703fa070c1e08276800f001c011908707d601bc0ba860d0192006c06b80c5035e094401080ab0212069400e810b04ba05ac2258127188500860fc80d68037008c843802701920fac0378429029e01643d988492e8a022c08481a5003a036412b957b0225001e3068641071e008c01880d702ee001c1288549003600f4731813f0282008408540318c1a19041c78023006207ac2a28ba51dd6017c6f3403182ae109cc0d40078c1a190400380d702ee07340554007880a00c42af91072e8a055c424884f0b8a150c2138905114601242f586150d561ab436e871b006a001c28c877e8063022c018816c820b04140a6403183d609441168030820b004c02b80d309425742081c843264a2a6a069c13f02824e7c0c54097812e043a024d49d2c525d12009c013020e05440008af100f5004e0248013031a06b4afa81cf02220944202860d020604bc0ef816b01a5040e7d6817b07d601bc3068471080e00742249733021210fc221855d0ad6057c0818ff30a32133caca94e50c86356c42e81051995073e1db95f4835b06b40c640d381a6097469441ad835a074a0e2c48f019106b608895f5004606b484380c9269208343d941ad8222600c0af401380920004009804a82b30c7405240139ea2084c0098a870192095c0ac840500564c5a0acc1ad07a6016c59f8b9100e9004e0e28af10056055c2e28013022658bc0ac80d880270fac7a8821311361b7400941c580b6600c0b94013a88a055a004c0090025019e0048066838700242a841c18012154a0dec00905e502e600480b88377002457b41b780123e620dac0091f2906ce00492be835f002480d41ad80123d320d5c0091f3506a600490208193002406441a7801244aa0d0c0092251066600491e083230024825418d801243920c5c00921a10606004912c82ff0024817417d801240a20bdc0091f6105de00492b882e70024853416d80124a1a0b1c0092565058600492c082bf00248ef41578012489a0a9c009245105460049220829f00247e4414d8012448a0a3c0092555050e00492a8827b0024957413980124a9a09bc009224904ce00492b6825f00248ed412d8012428a090c0092569047600490a882330024956411780124b0a089c0092445044600491ae821700248c741078012476207fc009232103e6004919281ef00247cb40f580124632078c009231503be004919481c7002483040dd8012460206cc00922c9035e004922481ab002495840cd80124772065c00925790316004901c816f002494440b580124a0a059c0092129) (ReplayFast.packedGroup 6 0x2c14005801b011e0c0a00dc14b160a10240568071004a002c181818900725f040308195276e02ac58f400b8c4202e2004c0130036028c9a7802f004e002c1dd8009007e0dac28a8b69097600741dd80a3269e00c40118afe803b068407f801d02e5002e009801b01464d3c01780270016011a011c14101a6008c071400b88e2102c20c80a30a320a4c41c8729088610fc0b4829f06aa029c0058636804f00bc009801b01464d3c01380470a32033c10296bd013e02cc02798e6804f2b5c01780130036028c9a78027008f00fc03181a102e60864c73403f82c201d40118180804f4e7c238840b0a3228b401389ad07822b945be8185030e2b3c9ac8b68805f004c00d80a3269e1214017808d09fa14540b18095003204ca017c0130036028c9a7939f1452603406f80e100a20eec05d8acf16f603ac2299693032100b612296a9165900a60b094330301006e0128013005201bc7a883eb042600bc00d840b08e2072c19285c3005a00fc20c804706d61454033814100966494c38805280cf121c06e405387d601bc5ca93e730861a44061404b86d60fac9a7806f004a039c026818f065a1f943f18b95120a4bcca15895f02d9011e0b080ef00fa0ffc01b80a8807f5fe4caf803f05ba06a4a088086805b11c417b401b87d63d442428013000e077c00d816b005a14a4020836b0a2a354413084ab095a196c0ed81d6808304ccaf7807c805b1cf400c80550772312c0168d57030e01040c28bd68083355cca28d552d86113cbb787791a9d00b639e87770ee21df43b28d5d005a357c03f8d4c805f00a41f58f5100de2bec204803d02b6010423881cb064a2e542ed956d308600bc120404180522bec204803d02b600fc2458013003605ac02085290066015428a8d6e808300a457d8409007a056c01f801b09163d4410980130e7a0154020816302ee100c12a4041804a014cc928afb081200f40ad803f02d6006c24583eb1ea201bc023823b06ee111c0609579054e059c020849f009613f4b2e80d480972f746a8818318a1011e204815b076a4ea430e94b3291610dc37f80c309565e0c14586950efa011c02580c90306049c6a985410215014e01e840907d64d3c03780f300ba5ccca64861d088e11cca59403f87d601bcbfc81df152e019423e82e5172900a6014803f00a603140d040538026019c014803f0012014c031c36b2cd900c6029836b09660284003813f02d200c4198835506960d4439880e901da2d0c5ad8b79049e09e4362869d0f7e1232029c0ef00fa568c0c0403180620dac0c787e50fc6520c979942b2df6027a018c0ef00fa060409280308013028428c80cf10725af40648ba1001250ba01fc02900ce004c0508025015a2b5c05d80530a2a00fc060842b019e018a01fc0ad007e02d205dc1a12ab205b2029d7f9273e02b40128053018202fc21580cf299606e4389806302ba1f6c5b04063ad260602029d39f02ca11c4aca97f9015a03ec01f838d00c602ec2d2864f0d461a94029817f02ba08cc0b78b2e8177018c9cf80b506d62dbc5b984cf01b616bc5b6815d16ea128c2288b6a816b52a40c040638066520405d403f81f6009428c80cf2d7a12ac06386ff26d100a60338013091600a40d0957302ed00a60508029081600f40ad848b007e145405d8293088602d2014c40b007a056c01280290196018a05dc0bb030102d62778293107210fc0b4829f06aa029c0cb800b8752002a053c47108160f941e885dd014d00fe205803d02b6122c0508025016a55f403180cb01ae00cc9a3803f046602ec1b58b7302aa2e7459c838b064613340ce40d78526110c06b40cb88e201c4056939f2b2a02fc1a0816513b902d6245803d014203cc01480b52992035c0199341007e08cc065836b16e62e7459c838b06461b340ce40cba8a2032a06bc519107205a41aa80b984962d1a05ac0a100c202d40199341007e02e405d8b09174e0504356810a81775e5c06540b982d20d541a58262816b146441c8b1f02d20d541a580ab968e099c5b7402981f603cc205803d02b6122c238802500e202b49cf9595037e24cc15883210aee5f040d88197087e00a2033c0b900ce058caf7816c80cf004c050848500ce006c04684fd026e03d405a8233024a4f0a033c025273e5fe45148b152b7e0d44079966900ce02ac2d981548173004c0508485091602ac04684fd016302540b140aba73e5fe45148b1506a20aac0fd8066811b05ac00d8013000e2c14294873d011a015204ac1372f2e0352046c73d003605ac58287770ee21df43b28b0b161a2bf4587807f8ce20d8c1ae8c1e80f313f4284813880e74edc9e08122807f00cc0de8ba6804708ccc734013800e004c0a94021800e054a009c0210026008c24281088047004c011802100e623e41f583250bb611c420581cb029e10a47a88455172a146454b984304c201e401f802e80f3036410186d70382612a039c113002600840ef80d908da0acc0ab40138026015a013c0710816009a025cbe317b211445ed4021800e054c0a8804b02ae039406c84310b9601cc089840308ca49bc08f808b0a820082039c7f71191012e7ee805a8087039407f4031ab5a50aa013c1cb08ee01c45ca961e803b049407598ed00fd004e0ab801d000e004c0a980d9024a568cac3808b0043122c06b401d800e004c0a9801d0116))) (q (ReplayFast.packedGroup 6 0x6603783eb06490046008800480270064009801b144a044a00dc02b080661a405480d880330714009801b003a006400f98690225007e015828d02a200d421886e1059900760048005269e3d449cf97f90336056200dc013008a005e1e0838f03fa070c2a48dcc802b00040024013800a60cc008c00100b5003e11085e880171b8441f40098012002ca548a2502ad002e00481a130d2015a004c005001200040b9943300b5002600280010321001600380050332001400481070862000c0af8339022100260028007033200247a8821300de0fac00583250b86102c23881cb067a00147d6817b02be2e54c2186dd0bd1002e001800b00560024002815f025e100c0ef80a910b9002e0058009000a01b409780cd0916074c01b94d510a21eec0ef80908017002c00480050006057c097933310764bcc0ef806a80170014036800302be59740084009800a001c0cc8009000a000ca54815e80130634002c009000a2a1c0078013000e008407c80c904ba0d8c00540098012003c0098005000e03e40d38141024a01dc3d687a50f564c94978932b289a04641f4847101260324387943b095d00260028013001e001c00a8a87000e03e409080c90012054a00ac1a701f2403c09040138026003c002800700be04640a9825d0496007a009c00f0026001400381a7023a3f74ac5947302321e7c09880590e1e0322009c013001e001c0d394b50231004e0078005000e0fa400a801307e20f649cf813f08ee069c0989593006e02dc93a943b064d00560078005000e004c56b84772b3e5654012939f2ff202b41ec807102fa0324068852d280e591c26984352942045433680bf051e0c64c7f401388ee00141f4800f00e2001c181819f15ae05f44e4400f80060012005c24b00910016005835b000e00140d9966d0025002e00380050366004c00580c906c6005408c8509026a072437381211982005c00780f8802f11f44f44015800e00140d98013001603241b18015002e190c08b85150dc6025c76584a3197e049c54b80f8802f00541f58013001603241b18007000a005c07c8141024e00240908519189250f4175984a802f005400581a4802b004c00580c906c60284016400b800a004c00380150016190c08b836b03fd005600380050366046400680128017002c3838007000a06cc00984ab08560ce2005c005000e002c07c84850366004c2778519011a048405080a3163a084c125950525de55ea005c707000e00140d980130016146405296bd034e10acb49400b800e00140d9801303be097410d82430142509a004c1410611001600480050026002c7ee8173001b10c419c400b828e61a403d40058012004c002800b001a1604245801501ca073406e4015839a005a005c00500120034009800b002a04a42a4944d302221d200ad65d0215003e24c886f020100360218146801759740a14005804a00240098071015a002c205847d000a2b1456b959502ca003c00a801b003a03dc2958a2d290e008c040802701f6656cb239579017e1bdc9e4838b0ab2532c271862b0019009e9d3834d0019008e562816508fa56542058a2d290e56c40568071004a0194044964706320ac4a2e80bf0ae24f247ad805d0b7e0c34271401d958a102c394863d003a0f440c9401d8c7a1ca4562816508fa56540568071004a0194b2381ed05620d34c6a401b95ae003c1dc801b01ee14ac0198ee080372b5c394801d07a22b1423e95952b62102c0568661003606fc01d94a1276e1964b2382e8803b0ee423e95b1015a01c40128065062e0224b238319071e170c170945d017e5dbc02680bd1b9e52540bb401595ae003c562816508fa5654ad8840b015a01c401280852cea0f4400a801d01ee14ac5169487163e008c1c88fd080470094b238315069a02aa00ec47d08161ca431e8f47173e01ca00ac3b9004a02141e896752b2a02b4038866111b60264120400f815a00f424581bf001e00541e8801b88fa57240cb81d500e50056205803d02b611f4aca95b1158a02b401280650112591c18c82690029003e01e81bf0816056c2458ac502ca11f4aca80ad00e20094042967507a20904ae49647069a065a002c00b015a002400980a1001e03dc295802906d62dbc002838b2c8e0e32007c0a1001e0fbc050847d081602b4038802515ae498caca831b02ca591c12188ab0afa18f40f6834d290e068a007c3ef0916006c284800e803705340a397970285003e205803d02b601c4499847d015a498caca831b02ca591c158824311565f042678b348017002400985230016003c03c801b00820dac00e83cf29720c9caca8b152b7e4e9c7ad81151d7e3b1422c8c14803b006c03c80830a4602b40128089013600e407d804d00ba06fc1f083d71d7615b432d8234803701e40078ad70a4602b4038802500320ee400d8089079e52e41939595162a197408a94a105c201a200dc00f010602b4038802501360f5c1f084810072013405e801b13d600746628d5702f23aea00ec31519d1006e13d81150e5618da007c083007a06fc00794b9064e565437b811b02e1003e01e80ad004a11fc01c805d015d002e0048523015a004c050800b01ee003c245804106d62dbc1c584bb2c8e2b2c171838c801700241f780130142148c39e801900aa02c427e800b07722df2005c03d0812148c03884fd0296) (q (ReplayFast.packedGroup 2 0x51c00a809c800b0004002800902ae1e8c5128172800307140008a2500120014009939900020114214800d029e03640a88431002e0e64235883b1082211c995800b006a147439483810c7a3fdc91e8701011603f42b79264801b0fac44d80190dba170c0074001800a004400083d30026002409d800d00f5) (ReplayFast.packedGroup 0 0x1000e005408e8a2502a500060018001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38857 : (runProg 6 (evenMask 217) (s38857,get4 s38857 0) p38857).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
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
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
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
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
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
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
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
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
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
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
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
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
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
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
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
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h7 h8 h18 h21 h34 h36 h38 h44 h56 h71 h74 h78 h82 h85 h88 h98 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u18 (R u1 Z45 1) 18) 34)
  have u10 := (R u74 Z459 74)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s38857 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3525,Z6518,(R u1 Z9 1)⟩,⟨(R u21 Z1044 21),Z4428,Z7488,(R u21 Z1044 21)⟩,⟨(R u37 Z1972 37),Z4985,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2800,Z5430,Z2800,Z2800⟩⟩,⟨⟨Z289,Z3757,(R Z6827 u88 88),Z289⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4636 u56 56),(R Z7770 u104 104),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2322 101),(R (R Z5098 u56 56) u78 78),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2955 57),(R Z5604 u56 56),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z618,(R Z4014 u8 8),(R Z6980 u88 88),Z618⟩,⟨Z1510,(R Z4775 u8 8),Z1510,Z1510⟩,⟨Z2444,(R Z5184 u78 78),Z2444,Z2444⟩,⟨Z3197,(R Z5788 u36 36),Z3197,Z3197⟩⟩,⟨⟨Z787,(R Z4186 u78 78),(R Z7362 u104 104),Z787⟩,⟨Z1648,(R (R Z4863 u8 8) u36 36),Z1648,Z1648⟩,⟨Z2647,(R Z5308 u56 56),Z2647,Z2647⟩,⟨Z3312,Z6094,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3578,(R Z6620 u104 104),(R u65 Z34 65)⟩,⟨(R u21 (R u18 Z1102 18) 21),Z4486,(R (R Z7661 u88 88) u104 104),(R u21 (R u18 Z1102 18) 21)⟩,⟨(R u121 Z2093 121),(R Z5020 u36 36),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2836,Z5474,Z2836,Z2836⟩⟩,⟨⟨(R (R (R Z403 u71 71) u88 88) u104 104),Z3823,(R Z6857 u104 104),(R (R (R Z403 u71 71) u88 88) u104 104)⟩,⟨(R u91 Z1384 91),(R Z4680 u56 56),Z7794,(R u91 Z1384 91)⟩,⟨Z2358,(R (R Z5117 u36 36) u78 78),Z2358,Z2358⟩,⟨(R u57 (R u27 Z3015 27) 57),Z5680,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z669 u78 78),(R Z4046 u8 8),Z7008,(R Z669 u78 78)⟩,⟨Z1539,(R (R Z4795 u8 8) u56 56),Z1539,Z1539⟩,⟨(R (R Z2482 u104 104) u108 108),Z5214,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3233,(R Z5849 u56 56),Z3233,Z3233⟩⟩,⟨⟨Z821,Z4228,Z7389,Z821⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z4887 u8 8),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨Z2682,Z5340,Z2682,Z2682⟩,⟨Z3353,(R Z6302 u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3637,Z6701,(R u65 Z130 65)⟩,⟨(R (R (R Z1143 u82 82) u85 85) u88 88),(R Z4538 u56 56),(R Z7683 u88 88),(R (R (R Z1143 u82 82) u85 85) u88 88)⟩,⟨Z2211,Z5054,Z2211,Z2211⟩,⟨(R (R Z2908 u88 88) u104 104),Z5515,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R (R u74 Z507 74) u78 78),Z3868,Z6880,(R (R u74 Z507 74) u78 78)⟩,⟨(R u27 Z1401 27),Z4726,(R Z7816 u104 104),(R u27 Z1401 27)⟩,⟨Z2398,(R Z5146 u78 78),Z2398,Z2398⟩,⟨(R u57 Z3106 57),Z5730,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u7 Z726 7),Z4092,Z7031,(R u7 Z726 7)⟩,⟨(R u27 Z1570 27),(R Z4813 u8 8),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u34 Z2553 34),Z5247,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3267,(R Z5981 u88 88),Z3267,Z3267⟩⟩,⟨⟨(R u18 (R (R Z906 u2 2) u17 17) 18),Z4308,Z7438,(R u18 (R (R Z906 u2 2) u17 17) 18)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R Z4913 u78 78),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨Z2699,Z5362,Z2699,Z2699⟩,⟨Z3433,(R Z6459 u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z187,Z3690,(R Z6771 u104 104),Z187⟩,⟨(R (R Z1199 u71 71) u88 88),(R Z4580 u36 36),(R Z7710 u104 104),(R (R Z1199 u71 71) u88 88)⟩,⟨(R u44 Z2242 44),(R Z5076 u78 78),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2939 121),Z5572,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z3980 u8 8) u78 78),Z6935,(R u91 Z557 91)⟩,⟨Z1470,(R (R Z4755 u8 8) u78 78),Z1470,Z1470⟩,⟨Z2428,(R Z5167 u78 78),Z2428,Z2428⟩,⟨Z3172,(R (R Z5770 u36 36) u56 56),Z3172,Z3172⟩⟩,⟨⟨Z757,(R Z4148 u78 78),(R Z7332 u88 88),Z757⟩,⟨Z1617,(R Z4842 u8 8),Z1617,Z1617⟩,⟨Z2606,(R Z5276 u36 36),Z2606,Z2606⟩,⟨Z3296,Z6065,Z3296,Z3296⟩⟩,⟨⟨Z989,Z4358,(R Z7466 u104 104),Z989⟩,⟨(R u101 Z1901 101),Z4932,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2753,Z5398,Z2753,Z2753⟩,⟨Z3465,(R Z6484 u88 88),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3548,(R Z6570 u104 104),(R u65 Z21 65)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4446,(R Z7638 u88 88),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u101 Z1996 101),Z4994,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2804,Z5449,Z2804,Z2804⟩⟩,⟨⟨(R Z298 u78 78),Z3789,Z6833,(R Z298 u78 78)⟩,⟨(R u74 Z1345 74),Z4648,(R Z7774 u104 104),(R u74 Z1345 74)⟩,⟨Z2335,(R Z5102 u78 78),Z2335,Z2335⟩,⟨(R u121 Z2975 121),Z5635,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z630,(R Z4022 u8 8),Z6986,Z630⟩,⟨Z1514,(R (R Z4780 u8 8) u56 56),Z1514,Z1514⟩,⟨(R u44 Z2448 44),(R (R Z5189 u56 56) u78 78),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3201,(R Z5807 u56 56),Z3201,Z3201⟩⟩,⟨⟨Z796,Z4200,Z7368,Z796⟩,⟨Z1655,(R (R Z4867 u8 8) u36 36),Z1655,Z1655⟩,⟨Z2662,Z5318,Z2662,Z2662⟩,⟨Z3316,Z6233,Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z88,Z3593,(R Z6624 u104 104),Z88⟩,⟨(R u18 Z1106 18),Z4502,(R (R Z7665 u88 88) u104 104),(R u18 Z1106 18)⟩,⟨Z2112,Z5029,Z2112,Z2112⟩,⟨Z2841,Z5481,Z2841,Z2841⟩⟩,⟨⟨(R Z429 u10 10),Z3835,(R Z6861 u104 104),(R Z429 u10 10)⟩,⟨(R u91 Z1389 91),Z4688,(R Z7804 u104 104),(R u91 Z1389 91)⟩,⟨(R Z2377 u78 78),(R Z5122 u78 78),(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z5690,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z675,Z4054,(R Z7013 u104 104),Z675⟩,⟨(R Z1549 u78 78),(R Z4800 u8 8),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z5225 u36 36),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3245,(R Z5857 u56 56),Z3245,Z3245⟩⟩,⟨⟨(R Z825 u78 78),Z4242,Z7396,(R Z825 u78 78)⟩,⟨Z1799,(R (R Z4899 u8 8) u56 56),Z1799,Z1799⟩,⟨Z2686,(R Z5348 u56 56),Z2686,Z2686⟩,⟨Z3375,Z6314,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3644,Z6722,(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨Z1148,Z4546,(R Z7687 u88 88),Z1148⟩,⟨(R Z2220 u108 108),(R Z5062 u78 78),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2923 57),Z5525,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R (R u74 Z511 74) u78 78),Z3876,Z6917,(R (R u74 Z511 74) u78 78)⟩,⟨(R u91 Z1421 91),(R Z4734 u8 8),Z7835,(R u91 Z1421 91)⟩,⟨Z2406,(R (R Z5152 u36 36) u78 78),Z2406,Z2406⟩,⟨(R u121 Z3132 121),(R Z5747 u56 56),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u7 Z732 7),Z4100,Z7035,(R u7 Z732 7)⟩,⟨(R u91 Z1584 91),(R Z4820 u8 8),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u34 (R u18 Z2560 18) 34),Z5253,(R u34 (R u18 Z2560 18) 34),(R u34 (R u18 Z2560 18) 34)⟩,⟨Z3274,(R Z5997 u104 104),Z3274,Z3274⟩⟩,⟨⟨(R u27 Z945 27),Z4324,Z7442,(R u27 Z945 27)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R Z4917 u56 56) u78 78),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨(R u37 Z2708 37),Z5370,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3443,(R (R Z6464 u88 88) u104 104),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z191,Z3696,Z6777,Z191⟩,⟨Z1212,Z4592,Z7720,Z1212⟩,⟨(R u37 Z2284 37),(R Z5081 u78 78),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2943 121),Z5578,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u44 Z572 44),(R Z3988 u8 8),Z6941,(R u44 Z572 44)⟩,⟨(R Z1495 u85 85),(R (R Z4761 u8 8) u78 78),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2432,(R Z5171 u78 78),Z2432,Z2432⟩,⟨Z3179,(R Z5774 u36 36),Z3179,Z3179⟩⟩,⟨⟨(R Z771 u71 71),(R Z4156 u78 78),(R Z7338 u88 88),(R Z771 u71 71)⟩,⟨Z1623,(R (R Z4849 u8 8) u36 36),Z1623,Z1623⟩,⟨Z2621,Z5290,Z2621,Z2621⟩,⟨Z3300,(R Z6070 u104 104),Z3300,Z3300⟩⟩,⟨⟨(R u18 Z1001 18),Z4372,Z7476,(R u18 Z1001 18)⟩,⟨(R u101 Z1939 101),Z4940,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2778 u38 38),Z5406,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3475,(R Z6489 u88 88),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,Z6598,(R u65 Z25 65)⟩,⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),Z4464,(R Z7642 u88 88),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z4999,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2819,(R Z5460 u56 56),Z2819,Z2819⟩⟩,⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),Z3799,Z6837,(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨(R u27 Z1372 27),(R Z4660 u56 56),Z7784,(R u27 Z1372 27)⟩,⟨Z2345,(R Z5106 u78 78),Z2345,Z2345⟩,⟨(R u121 Z2979 121),Z5656,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z640 u5 5),(R Z4030 u8 8),Z6990,(R Z640 u5 5)⟩,⟨Z1520,(R Z4784 u8 8),Z1520,Z1520⟩,⟨(R u44 Z2452 44),Z5195,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3205,Z5817,Z3205,Z3205⟩⟩,⟨⟨(R Z803 u8 8),Z4210,(R Z7374 u104 104),(R Z803 u8 8)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z4874 u8 8),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2674,Z5327,Z2674,Z2674⟩,⟨Z3322,Z6250,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3614,Z6656,(R u1 Z92 1)⟩,⟨Z1110,(R Z4516 u36 36),(R Z7675 u88 88),Z1110⟩,⟨(R u44 (R u34 Z2128 34) 44),Z5037,(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,⟨Z2855,Z5492,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z443 65),Z3854,Z6871,(R u65 Z443 65)⟩,⟨(R u91 Z1393 91),Z4704,(R Z7808 u104 104),(R u91 Z1393 91)⟩,⟨(R Z2381 u78 78),(R Z5131 u78 78),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3089,Z5699,Z3089,Z3089⟩⟩,⟨⟨Z685,Z4070,Z7023,Z685⟩,⟨Z1553,(R Z4804 u8 8),Z1553,Z1553⟩,⟨(R u121 Z2516 121),(R Z5231 u56 56),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3257,Z5866,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z872 65),Z4252,(R Z7428 u88 88),(R u65 Z872 65)⟩,⟨Z1814,(R Z4903 u8 8),Z1814,Z1814⟩,⟨Z2691,Z5352,Z2691,Z2691⟩,⟨Z3382,(R Z6320 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z175,Z3651,Z6727,Z175⟩,⟨(R u7 Z1158 7),(R Z4556 u36 36),Z7701,(R u7 Z1158 7)⟩,⟨(R u44 Z2226 44),(R Z5066 u78 78),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2931 121),Z5535,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u27 Z528 27),Z3882,(R Z6924 u104 104),(R u27 Z528 27)⟩,⟨(R u91 Z1425 91),(R (R Z4747 u8 8) u56 56),Z7839,(R u91 Z1425 91)⟩,⟨Z2416,(R (R Z5156 u36 36) u78 78),Z2416,Z2416⟩,⟨(R u121 Z3142 121),(R Z5754 u36 36),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u7 Z738 7),Z4112,Z7298,(R u7 Z738 7)⟩,⟨(R u91 Z1591 91),(R Z4831 u8 8),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2588 u98 98),Z5261,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3283,Z6021,Z3283,Z3283⟩⟩,⟨⟨(R u91 Z970 91),Z4334,Z7456,(R u91 Z970 91)⟩,⟨(R u101 Z1892 101),Z4923,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z5378 u36 36) u56 56),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3451,(R Z6474 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3745,Z6791,(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4608 u56 56),Z7724,(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z2304 101),(R Z5085 u78 78),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2947 57),(R Z5588 u36 36),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z592 74),(R Z3996 u8 8),Z6945,(R u74 Z592 74)⟩,⟨Z1500,(R (R Z4766 u8 8) u78 78),Z1500,Z1500⟩,⟨(R u44 Z2436 44),(R Z5175 u78 78),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3184,(R Z5778 u36 36),Z3184,Z3184⟩⟩,⟨⟨(R Z775 u71 71),(R Z4164 u78 78),(R Z7342 u88 88),(R Z775 u71 71)⟩,⟨Z1629,(R Z4853 u8 8),Z1629,Z1629⟩,⟨Z2627,Z5295,Z2627,Z2627⟩,⟨Z3304,Z6082,Z3304,Z3304⟩⟩,⟨⟨Z1008,Z4394,Z7480,Z1008⟩,⟨Z1958,Z4949,Z1958,Z1958⟩,⟨Z2788,(R Z5413 u56 56),Z2788,Z2788⟩,⟨Z3495,Z6498,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3572,(R Z6610 u104 104),(R u65 Z30 65)⟩,⟨(R u21 Z1098 21),(R Z4476 u36 36),(R Z7656 u88 88),(R u21 Z1098 21)⟩,⟨(R u57 Z2067 57),(R Z5013 u36 36),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2830 u56 56),(R (R Z5469 u36 36) u56 56),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z390,Z3814,Z6851,Z390⟩,⟨(R u91 Z1380 91),Z4668,Z7788,(R u91 Z1380 91)⟩,⟨(R Z2353 u38 38),(R (R Z5111 u56 56) u78 78),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z2998,(R Z5671 u36 36),Z2998,Z2998⟩⟩,⟨⟨Z657,(R Z4038 u8 8),Z7004,Z657⟩,⟨Z1531,(R Z4788 u8 8),Z1531,Z1531⟩,⟨Z2464,Z5201,Z2464,Z2464⟩,⟨Z3210,Z5841,Z3210,Z3210⟩⟩,⟨⟨Z811,Z4218,Z7384,Z811⟩,⟨(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R Z4882 u8 8),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨Z2678,Z5335,Z2678,Z2678⟩,⟨Z3339,(R Z6263 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3620,Z6680,(R u65 Z116 65)⟩,⟨(R u18 Z1114 18),Z4528,(R Z7679 u88 88),(R u18 Z1114 18)⟩,⟨(R (R Z2164 u98 98) u108 108),Z5044,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2886,Z5507,Z2886,Z2886⟩⟩,⟨⟨(R u74 Z499 74),Z3861,Z6875,(R u74 Z499 74)⟩,⟨(R u27 Z1397 27),(R Z4716 u56 56),(R Z7812 u104 104),(R u27 Z1397 27)⟩,⟨Z2389,(R Z5136 u78 78),Z2389,Z2389⟩,⟨(R Z3101 u108 108),Z5705,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z692 u10 10),Z4080,Z7027,(R Z692 u10 10)⟩,⟨(R u27 Z1560 27),(R (R Z4809 u8 8) u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2541,Z5241,Z2541,Z2541⟩,⟨Z3262,(R Z5923 u104 104),Z3262,Z3262⟩⟩,⟨⟨(R u18 Z898 18),Z4290,(R Z7432 u88 88),(R u18 Z898 18)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z4908 u78 78),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2695,Z5358,Z2695,Z2695⟩,⟨Z3388,(R Z6450 u88 88),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z181,Z3666,Z6764,Z181⟩,⟨(R (R (R Z1195 u71 71) u85 85) u88 88),(R Z4566 u36 36),(R Z7706 u104 104),(R (R (R Z1195 u71 71) u85 85) u88 88)⟩,⟨(R u44 Z2233 44),(R Z5071 u78 78),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2935 121),(R Z5550 u36 36),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z544 91),Z3891,Z6929,(R u91 Z544 91)⟩,⟨(R u91 Z1429 91),(R (R Z4751 u8 8) u78 78),Z7846,(R u91 Z1429 91)⟩,⟨Z2421,(R Z5163 u78 78),Z2421,Z2421⟩,⟨(R u121 Z3150 121),(R Z5760 u36 36),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z747,(R Z4134 u78 78),Z7303,Z747⟩,⟨(R u91 Z1598 91),(R Z4837 u8 8),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2592 u82 82) u98 98),(R Z5271 u36 36),(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,⟨Z3291,Z6040,Z3291,Z3291⟩⟩,⟨⟨(R u91 Z979 91),Z4348,(R Z7462 u104 104),(R u91 Z979 91)⟩,⟨(R u101 Z1896 101),Z4928,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2734 101),Z5383,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3458,(R Z6480 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),Z3750,(R Z6823 u88 88),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4622,Z7728,(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2313 101),(R (R Z5092 u36 36) u78 78),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2951 57),Z5595,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u74 Z603 74),(R Z4006 u8 8),(R Z6976 u88 88),(R u74 Z603 74)⟩,⟨Z1506,(R Z4770 u8 8),Z1506,Z1506⟩,⟨(R u44 Z2440 44),(R (R Z5179 u56 56) u78 78),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3193,(R (R Z5783 u36 36) u56 56),Z3193,Z3193⟩⟩,⟨⟨Z780,(R Z4178 u78 78),Z7349,Z780⟩,⟨Z1635,(R Z4858 u8 8),Z1635,Z1635⟩,⟨Z2641,(R Z5303 u56 56),Z2641,Z2641⟩,⟨Z3308,Z6087,Z3308,Z3308⟩⟩,⟨⟨(R (R Z1036 u82 82) u88 88),(R Z4408 u56 56),Z7484,(R (R Z1036 u82 82) u88 88)⟩,⟨(R u37 (R u7 Z1962 7) 37),(R Z4981 u36 36),(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨Z2793,Z5425,Z2793,Z2793⟩,⟨Z3519,(R Z6504 u104 104),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),Z3545,Z6522,(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,⟨(R u21 Z1046 21),(R Z4432 u36 36),(R Z7634 u88 88),(R u21 Z1046 21)⟩,⟨(R u37 (R u7 Z1973 7) 37),Z4986,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨Z2801,(R Z5444 u36 36),Z2801,Z2801⟩⟩,⟨⟨(R Z294 u78 78),Z3763,(R Z6828 u88 88),(R Z294 u78 78)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4640,(R Z7771 u104 104),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2325,(R Z5099 u78 78),Z2325,Z2325⟩,⟨(R u57 Z2956 57),(R Z5608 u36 36),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z621,(R Z4016 u8 8),(R Z6981 u88 88),Z621⟩,⟨Z1511,(R Z4776 u8 8),Z1511,Z1511⟩,⟨Z2445,(R Z5185 u78 78),Z2445,Z2445⟩,⟨Z3198,Z5789,Z3198,Z3198⟩⟩,⟨⟨Z789,(R Z4188 u78 78),Z7364,Z789⟩,⟨Z1651,(R (R (R Z4864 u8 8) u36 36) u56 56),Z1651,Z1651⟩,⟨Z2649,Z5310,Z2649,Z2649⟩,⟨Z3313,Z6096,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3579,(R Z6621 u104 104),(R u65 Z62 65)⟩,⟨(R u21 Z1103 21),Z4488,(R (R Z7662 u88 88) u104 104),(R u21 Z1103 21)⟩,⟨(R u121 Z2096 121),Z5021,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2837,Z5478,Z2837,Z2837⟩⟩,⟨⟨(R (R (R Z404 u71 71) u88 88) u104 104),Z3824,(R Z6858 u104 104),(R (R (R Z404 u71 71) u88 88) u104 104)⟩,⟨(R u91 Z1385 91),Z4682,Z7795,(R u91 Z1385 91)⟩,⟨Z2367,(R Z5119 u78 78),Z2367,Z2367⟩,⟨(R u121 (R u91 Z3029 91) 121),Z5684,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z670,(R Z4048 u8 8),(R Z7010 u104 104),Z670⟩,⟨Z1541,(R Z4796 u8 8),Z1541,Z1541⟩,⟨(R (R Z2483 u104 104) u108 108),Z5215,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3234,Z5850,Z3234,Z3234⟩⟩,⟨⟨Z822,Z4230,Z7390,Z822⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z4888 u8 8),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2683,Z5341,Z2683,Z2683⟩,⟨Z3359,(R Z6304 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3639,Z6715,(R Z139 u71 71)⟩,⟨(R (R (R Z1144 u82 82) u85 85) u88 88),(R Z4540 u56 56),(R Z7684 u88 88),(R (R (R Z1144 u82 82) u85 85) u88 88)⟩,⟨Z2214,(R Z5059 u78 78),Z2214,Z2214⟩,⟨(R (R Z2909 u88 88) u104 104),Z5516,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R (R u74 Z508 74) u78 78),Z3873,Z6881,(R (R u74 Z508 74) u78 78)⟩,⟨(R u27 Z1402 27),Z4728,(R Z7817 u104 104),(R u27 Z1402 27)⟩,⟨Z2401,(R (R Z5148 u36 36) u78 78),Z2401,Z2401⟩,⟨(R u57 Z3112 57),(R Z5734 u56 56),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z728,Z4094,Z7032,Z728⟩,⟨(R u27 Z1571 27),(R Z4815 u8 8),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u18 Z2554 18),Z5249,(R u18 Z2554 18),(R u18 Z2554 18)⟩,⟨Z3268,(R Z5982 u88 88),Z3268,Z3268⟩⟩,⟨⟨(R u18 (R (R Z908 u2 2) u17 17) 18),Z4316,Z7439,(R u18 (R (R Z908 u2 2) u17 17) 18)⟩,⟨(R u37 Z1879 37),(R Z4914 u78 78),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2700,(R Z5363 u36 36),Z2700,Z2700⟩,⟨Z3434,(R (R Z6461 u88 88) u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z188,Z3691,Z6774,Z188⟩,⟨Z1202,(R Z4584 u36 36),(R Z7711 u104 104),Z1202⟩,⟨Z2276,(R Z5077 u78 78),Z2276,Z2276⟩,⟨(R u121 Z2940 121),(R Z5573 u56 56),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z3982 u8 8),Z6937,(R u91 Z558 91)⟩,⟨Z1476,(R (R Z4756 u8 8) u78 78),Z1476,Z1476⟩,⟨Z2429,(R (R Z5168 u56 56) u78 78),Z2429,Z2429⟩,⟨Z3173,(R Z5771 u36 36),Z3173,Z3173⟩⟩,⟨⟨Z760,(R (R Z4150 u36 36) u78 78),(R Z7334 u88 88),Z760⟩,⟨Z1620,(R (R Z4845 u8 8) u56 56),Z1620,Z1620⟩,⟨Z2616,(R Z5281 u56 56),Z2616,Z2616⟩,⟨Z3297,Z6066,Z3297,Z3297⟩⟩,⟨⟨(R u18 Z990 18),Z4360,(R Z7467 u104 104),(R u18 Z990 18)⟩,⟨(R u101 Z1902 101),Z4934,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2771,Z5400,Z2771,Z2771⟩,⟨Z3469,(R Z6485 u88 88),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3550,(R Z6571 u104 104),(R u65 Z22 65)⟩,⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),(R Z4456 u56 56),(R Z7639 u88 88),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨(R u101 Z1998 101),Z4995,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2805,(R Z5450 u56 56),Z2805,Z2805⟩⟩,⟨⟨(R u7 Z317 7),Z3792,Z6834,(R u7 Z317 7)⟩,⟨(R u74 Z1352 74),Z4650,(R Z7775 u104 104),(R u74 Z1352 74)⟩,⟨Z2339,(R Z5103 u78 78),Z2339,Z2339⟩,⟨(R u121 Z2976 121),Z5636,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z634,(R Z4024 u8 8),Z6987,Z634⟩,⟨Z1516,(R Z4781 u8 8),Z1516,Z1516⟩,⟨Z2449,(R Z5190 u78 78),Z2449,Z2449⟩,⟨Z3202,(R Z5811 u56 56),Z3202,Z3202⟩⟩,⟨⟨(R Z799 u8 8),Z4202,(R Z7371 u104 104),(R Z799 u8 8)⟩,⟨(R Z1656 u88 88),(R Z4869 u8 8),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R (R Z2668 u36 36) u56 56),Z5320,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3317,(R Z6245 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3595,(R Z6626 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u18 Z1107 18),Z4504,(R (R Z7666 u88 88) u104 104),(R u18 Z1107 18)⟩,⟨Z2117,Z5033,Z2117,Z2117⟩,⟨Z2850,(R Z5484 u56 56),Z2850,Z2850⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3837,(R Z6862 u104 104),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1390 91),Z4690,(R Z7805 u104 104),(R u91 Z1390 91)⟩,⟨(R Z2378 u78 78),(R Z5124 u78 78),(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨Z3052,Z5691,Z3052,Z3052⟩⟩,⟨⟨Z679,Z4060,(R Z7014 u104 104),Z679⟩,⟨(R Z1550 u78 78),(R Z4801 u8 8),(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R (R Z2487 u104 104) u108 108),Z5227,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3246,Z5860,Z3246,Z3246⟩⟩,⟨⟨(R Z826 u78 78),Z4244,(R Z7423 u88 88),(R Z826 u78 78)⟩,⟨Z1811,(R (R Z4900 u8 8) u56 56),Z1811,Z1811⟩,⟨Z2687,Z5349,Z2687,Z2687⟩,⟨Z3376,(R Z6317 u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z3645,(R Z6723 u104 104),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨(R u21 (R u7 Z1151 7) 21),Z4548,(R Z7697 u104 104),(R u21 (R u7 Z1151 7) 21)⟩,⟨(R Z2221 u108 108),(R (R Z5063 u36 36) u78 78),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2925 57),Z5526,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z512,Z3879,(R Z6920 u88 88),Z512⟩,⟨(R u91 Z1422 91),(R Z4738 u8 8),Z7836,(R u91 Z1422 91)⟩,⟨Z2411,(R (R (R Z5153 u36 36) u56 56) u78 78),Z2411,Z2411⟩,⟨(R u121 Z3136 121),(R Z5748 u56 56),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u7 Z733 7),Z4104,Z7036,(R u7 Z733 7)⟩,⟨(R u91 Z1585 91),(R (R Z4822 u8 8) u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u34 (R u18 Z2561 18) 34),Z5255,(R u34 (R u18 Z2561 18) 34),(R u34 (R u18 Z2561 18) 34)⟩,⟨Z3276,(R Z5998 u104 104),Z3276,Z3276⟩⟩,⟨⟨(R u27 Z954 27),Z4326,Z7443,(R u27 Z954 27)⟩,⟨(R u101 Z1889 101),(R Z4918 u78 78),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z5374 u36 36),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3445,(R Z6469 u88 88),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z192,Z3706,(R Z6781 u88 88),Z192⟩,⟨(R Z1222 u8 8),Z4594,Z7721,(R Z1222 u8 8)⟩,⟨(R u37 Z2285 37),(R Z5082 u78 78),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2944 121),Z5579,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u44 Z583 44),(R Z3990 u8 8),Z6942,(R u44 Z583 44)⟩,⟨Z1496,(R (R Z4762 u8 8) u78 78),Z1496,Z1496⟩,⟨Z2433,(R Z5172 u78 78),Z2433,Z2433⟩,⟨Z3180,(R (R Z5775 u36 36) u56 56),Z3180,Z3180⟩⟩,⟨⟨(R Z772 u71 71),(R Z4158 u78 78),(R Z7339 u88 88),(R Z772 u71 71)⟩,⟨Z1626,(R Z4850 u8 8),Z1626,Z1626⟩,⟨Z2623,Z5292,Z2623,Z2623⟩,⟨Z3301,(R Z6071 u104 104),Z3301,Z3301⟩⟩,⟨⟨(R u18 Z1002 18),Z4374,Z7477,(R u18 Z1002 18)⟩,⟨(R u101 Z1940 101),Z4945,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z5408 u56 56),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,⟨Z3488,(R Z6490 u88 88),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3568,Z6600,(R u65 Z27 65)⟩,⟨Z1095,Z4468,(R (R Z7652 u88 88) u104 104),Z1095⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5000,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2824,(R Z5465 u36 36),Z2824,Z2824⟩⟩,⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),Z3810,Z6838,(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨(R u27 Z1377 27),Z4662,Z7785,(R u27 Z1377 27)⟩,⟨Z2348,(R Z5107 u78 78),Z2348,Z2348⟩,⟨(R u121 Z2980 121),(R Z5659 u56 56),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4032 u8 8),Z6991,(R Z642 u5 5)⟩,⟨Z1527,(R Z4785 u8 8),Z1527,Z1527⟩,⟨(R u44 Z2453 44),Z5196,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3206,Z5820,Z3206,Z3206⟩⟩,⟨⟨Z808,Z4212,(R Z7375 u104 104),Z808⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z4875 u8 8),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2675,Z5328,Z2675,Z2675⟩,⟨Z3326,Z6251,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3615,Z6660,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1111,Z4520,(R Z7676 u88 88),Z1111⟩,⟨(R u34 Z2134 34),Z5039,(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨Z2856,Z5493,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z450 65),Z3858,Z6872,(R u65 Z450 65)⟩,⟨Z1394,(R Z4710 u56 56),(R Z7809 u104 104),Z1394⟩,⟨Z2382,(R Z5132 u78 78),Z2382,Z2382⟩,⟨Z3096,(R Z5702 u56 56),Z3096,Z3096⟩⟩,⟨⟨Z686,Z4072,Z7024,Z686⟩,⟨(R u27 Z1554 27),(R Z4805 u8 8),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2523 121),Z5235,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3258,(R Z5869 u56 56),Z3258,Z3258⟩⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z4272,(R Z7429 u88 88),(R (R Z878 u82 82) u85 85)⟩,⟨Z1815,(R Z4904 u78 78),Z1815,Z1815⟩,⟨Z2692,(R Z5353 u36 36),Z2692,Z2692⟩,⟨Z3384,Z6338,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z176,Z3661,Z6728,Z176⟩,⟨(R u21 (R u7 Z1160 7) 21),(R Z4560 u36 36),Z7702,(R u21 (R u7 Z1160 7) 21)⟩,⟨(R u44 Z2227 44),(R Z5067 u78 78),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2932 121),(R Z5538 u56 56),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u27 Z529 27),Z3883,Z6926,(R u27 Z529 27)⟩,⟨(R u91 Z1426 91),(R Z4748 u8 8),Z7840,(R u91 Z1426 91)⟩,⟨Z2417,(R Z5159 u78 78),Z2417,Z2417⟩,⟨(R u121 Z3143 121),(R Z5755 u36 36),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u7 Z739 7),Z4116,(R Z7299 u104 104),(R u7 Z739 7)⟩,⟨(R u91 Z1592 91),(R (R Z4834 u8 8) u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2589 u82 82),Z5262,(R Z2589 u82 82),(R Z2589 u82 82)⟩,⟨(R Z3286 u56 56),Z6026,(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩,⟨⟨(R u91 Z971 91),Z4342,Z7458,(R u91 Z971 91)⟩,⟨(R u101 Z1893 101),Z4924,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z5379 u36 36),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3452,(R Z6476 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z247,Z3746,(R Z6818 u88 88),Z247⟩,⟨(R (R Z1227 u8 8) u56 56),Z4612,Z7725,(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z2307 101),(R Z5086 u78 78),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2948 57),Z5589,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u74 Z593 74),(R Z4000 u8 8),(R Z6971 u88 88),(R u74 Z593 74)⟩,⟨Z1501,(R (R Z4767 u8 8) u78 78),Z1501,Z1501⟩,⟨Z2437,(R Z5176 u78 78),Z2437,Z2437⟩,⟨Z3186,(R (R Z5779 u36 36) u56 56),Z3186,Z3186⟩⟩,⟨⟨(R Z776 u71 71),(R Z4166 u78 78),Z7344,(R Z776 u71 71)⟩,⟨Z1630,(R (R Z4855 u8 8) u56 56),Z1630,Z1630⟩,⟨Z2630,Z5296,Z2630,Z2630⟩,⟨Z3305,Z6084,Z3305,Z3305⟩⟩,⟨⟨Z1014,Z4396,Z7481,Z1014⟩,⟨(R u37 Z1959 37),(R Z4962 u56 56),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2790,Z5416,Z2790,Z2790⟩,⟨Z3496,(R Z6501 u104 104),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3574,(R Z6614 u104 104),(R u65 Z31 65)⟩,⟨(R u21 Z1099 21),Z4478,(R Z7657 u88 88),(R u21 Z1099 21)⟩,⟨(R u57 Z2074 57),(R Z5014 u36 36),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R Z2831 u56 56),(R Z5471 u36 36),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R (R Z400 u71 71) u88 88),Z3816,Z6853,(R (R Z400 u71 71) u88 88)⟩,⟨(R u91 Z1381 91),Z4670,Z7789,(R u91 Z1381 91)⟩,⟨(R Z2354 u38 38),(R Z5112 u78 78),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z5675,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4040 u8 8),Z7005,(R Z665 u78 78)⟩,⟨Z1533,(R (R Z4789 u8 8) u36 36),Z1533,Z1533⟩,⟨Z2465,Z5205,Z2465,Z2465⟩,⟨Z3211,Z5844,Z3211,Z3211⟩⟩,⟨⟨Z812,Z4222,Z7385,Z812⟩,⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R Z4883 u8 8),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨Z2679,Z5337,Z2679,Z2679⟩,⟨Z3341,(R Z6264 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,Z6688,(R u65 Z117 65)⟩,⟨Z1115,Z4530,(R Z7680 u88 88),Z1115⟩,⟨Z2170,Z5045,Z2170,Z2170⟩,⟨Z2887,Z5509,Z2887,Z2887⟩⟩,⟨⟨(R u74 Z500 74),Z3862,Z6876,(R u74 Z500 74)⟩,⟨(R u27 Z1398 27),(R Z4720 u56 56),(R Z7813 u104 104),(R u27 Z1398 27)⟩,⟨Z2390,(R (R Z5138 u36 36) u78 78),Z2390,Z2390⟩,⟨(R Z3102 u108 108),(R Z5710 u36 36),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z694 u10 10),(R Z4084 u36 36),Z7028,(R Z694 u10 10)⟩,⟨(R u27 Z1564 27),(R Z4810 u8 8),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u34 Z2547 34),Z5242,(R u34 Z2547 34),(R u34 Z2547 34)⟩,⟨Z3263,Z5954,Z3263,Z3263⟩⟩,⟨⟨(R u18 Z901 18),(R Z4298 u56 56),(R Z7433 u88 88),(R u18 Z901 18)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z4909 u78 78),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨Z2696,(R Z5359 u56 56),Z2696,Z2696⟩,⟨Z3390,(R Z6452 u88 88),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z184,Z3668,(R Z6767 u88 88),Z184⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z4568 u36 36),(R Z7707 u104 104),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u44 Z2235 44),(R Z5072 u78 78),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2936 121),(R Z5562 u56 56),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z3974 u8 8),Z6930,(R u91 Z548 91)⟩,⟨(R u91 Z1430 91),(R (R Z4752 u8 8) u78 78),Z7847,(R u91 Z1430 91)⟩,⟨Z2424,(R Z5164 u78 78),Z2424,Z2424⟩,⟨Z3155,(R Z5761 u36 36),Z3155,Z3155⟩⟩,⟨⟨Z751,(R Z4138 u78 78),Z7304,Z751⟩,⟨Z1606,(R Z4838 u8 8),Z1606,Z1606⟩,⟨(R (R Z2593 u82 82) u98 98),(R (R Z5273 u36 36) u56 56),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨Z3292,Z6042,Z3292,Z3292⟩⟩,⟨⟨(R u91 Z980 91),Z4352,(R Z7463 u104 104),(R u91 Z980 91)⟩,⟨(R u101 Z1897 101),Z4929,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u101 Z2738 101),(R Z5386 u56 56),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3460,(R Z6481 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3752,(R Z6824 u88 88),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4624,Z7730,(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2316 101),(R Z5093 u78 78),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2952 57),Z5596,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 Z605 74),(R Z4008 u8 8),(R Z6977 u88 88),(R u74 Z605 74)⟩,⟨Z1507,(R Z4771 u8 8),Z1507,Z1507⟩,⟨(R u44 Z2441 44),(R Z5180 u78 78),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3194,(R (R Z5784 u36 36) u56 56),Z3194,Z3194⟩⟩,⟨⟨Z781,(R Z4180 u78 78),Z7350,Z781⟩,⟨Z1636,(R (R Z4860 u8 8) u36 36),Z1636,Z1636⟩,⟨Z2642,Z5304,Z2642,Z2642⟩,⟨Z3309,Z6088,Z3309,Z3309⟩⟩,⟨⟨(R (R Z1037 u82 82) u88 88),Z4410,Z7485,(R (R Z1037 u82 82) u88 88)⟩,⟨(R u37 Z1969 37),Z4982,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2794,(R Z5427 u56 56),Z2794,Z2794⟩,⟨Z3521,Z6509,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3546,Z6529,(R u65 Z19 65)⟩,⟨(R u21 Z1051 21),Z4436,(R (R Z7635 u88 88) u104 104),(R u21 Z1051 21)⟩,⟨(R u37 (R u7 Z1974 7) 37),Z4989,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨Z2802,Z5445,Z2802,Z2802⟩⟩,⟨⟨(R Z295 u78 78),Z3784,Z6830,(R Z295 u78 78)⟩,⟨Z1307,Z4644,(R Z7772 u104 104),Z1307⟩,⟨Z2329,(R Z5100 u78 78),Z2329,Z2329⟩,⟨(R u121 Z2973 121),(R Z5616 u36 36),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z622,(R Z4018 u8 8),Z6983,Z622⟩,⟨Z1512,(R Z4777 u8 8),Z1512,Z1512⟩,⟨(R u44 Z2446 44),(R (R Z5187 u56 56) u78 78),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3199,Z5793,Z3199,Z3199⟩⟩,⟨⟨Z790,Z4194,Z7365,Z790⟩,⟨(R Z1653 u88 88),(R (R Z4865 u8 8) u36 36),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2651,Z5313,Z2651,Z2651⟩,⟨Z3314,Z6098,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3589,(R Z6622 u104 104),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u21 Z1104 21),Z4490,(R (R Z7663 u88 88) u104 104),(R u21 Z1104 21)⟩,⟨(R u121 Z2102 121),Z5022,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2839,Z5479,Z2839,Z2839⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3825,(R Z6859 u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u91 Z1387 91),Z4684,Z7796,(R u91 Z1387 91)⟩,⟨Z2369,(R Z5120 u78 78),Z2369,Z2369⟩,⟨(R u121 (R u91 Z3038 91) 121),Z5687,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z673,(R Z4050 u78 78),(R Z7011 u104 104),Z673⟩,⟨Z1544,(R Z4797 u8 8),Z1544,Z1544⟩,⟨(R Z2484 u108 108),Z5221,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3237,(R Z5853 u56 56),Z3237,Z3237⟩⟩,⟨⟨Z823,(R Z4238 u56 56),Z7392,Z823⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R Z4890 u8 8) u56 56),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2684,Z5345,Z2684,Z2684⟩,⟨Z3372,Z6305,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z141,Z3641,(R Z6719 u88 88),Z141⟩,⟨(R (R Z1145 u85 85) u88 88),Z4542,(R Z7685 u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R Z2217 u108 108),(R Z5060 u78 78),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R (R Z2910 u88 88) u104 104),Z5521,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u74 Z509 74),Z3874,Z6882,(R u74 Z509 74)⟩,⟨(R u27 Z1403 27),Z4730,Z7833,(R u27 Z1403 27)⟩,⟨Z2403,(R (R Z5150 u36 36) u78 78),Z2403,Z2403⟩,⟨(R u57 Z3118 57),Z5735,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u7 Z729 7),Z4096,Z7033,(R u7 Z729 7)⟩,⟨(R u27 Z1572 27),(R (R Z4816 u8 8) u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u34 (R u18 Z2557 18) 34),Z5251,(R u34 (R u18 Z2557 18) 34),(R u34 (R u18 Z2557 18) 34)⟩,⟨Z3270,(R Z5984 u88 88),Z3270,Z3270⟩⟩,⟨⟨Z936,Z4320,Z7440,Z936⟩,⟨(R u37 Z1880 37),(R Z4915 u78 78),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 Z2703 37),Z5366,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3437,(R (R Z6462 u88 88) u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z189,Z3692,Z6775,Z189⟩,⟨Z1203,(R Z4586 u36 36),Z7718,Z1203⟩,⟨(R u37 Z2278 37),(R (R Z5078 u36 36) u78 78),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2941 121),Z5575,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z560,(R Z3984 u8 8),(R Z6938 u104 104),Z560⟩,⟨Z1483,(R (R (R Z4758 u8 8) u36 36) u78 78),Z1483,Z1483⟩,⟨Z2430,(R Z5169 u78 78),Z2430,Z2430⟩,⟨Z3174,(R Z5772 u36 36),Z3174,Z3174⟩⟩,⟨⟨Z763,(R (R Z4152 u36 36) u78 78),(R (R Z7335 u88 88) u104 104),Z763⟩,⟨Z1621,(R Z4846 u8 8),Z1621,Z1621⟩,⟨Z2618,Z5282,Z2618,Z2618⟩,⟨Z3298,Z6067,Z3298,Z3298⟩⟩,⟨⟨(R u18 Z992 18),Z4368,Z7474,(R u18 Z992 18)⟩,⟨(R u101 Z1903 101),Z4935,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z5401,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3470,(R Z6487 u88 88),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3563,(R Z6572 u104 104),(R u65 Z23 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4458,(R Z7640 u88 88),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z4996,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2806,Z5453,Z2806,Z2806⟩⟩,⟨⟨(R u7 Z320 7),Z3793,Z6835,(R u7 Z320 7)⟩,⟨(R Z1355 u82 82),Z4652,Z7782,(R Z1355 u82 82)⟩,⟨Z2341,(R Z5104 u78 78),Z2341,Z2341⟩,⟨(R u121 Z2977 121),Z5644,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z637,(R Z4026 u8 8),Z6988,Z637⟩,⟨Z1517,(R Z4782 u8 8),Z1517,Z1517⟩,⟨Z2450,(R Z5191 u78 78),Z2450,Z2450⟩,⟨Z3203,(R Z5812 u56 56),Z3203,Z3203⟩⟩,⟨⟨(R Z801 u8 8),Z4204,(R Z7372 u104 104),(R Z801 u8 8)⟩,⟨(R Z1657 u88 88),(R Z4870 u8 8),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R Z2670 u36 36) u56 56),(R Z5323 u56 56),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3319,(R Z6246 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3596,(R Z6627 u104 104),(R u1 Z90 1)⟩,⟨(R u18 Z1108 18),Z4506,(R Z7673 u88 88),(R u18 Z1108 18)⟩,⟨(R u44 (R u34 Z2119 34) 44),Z5034,(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,⟨Z2853,Z5487,Z2853,Z2853⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3840,Z6869,(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1391 91),(R Z4696 u56 56),(R Z7806 u104 104),(R u91 Z1391 91)⟩,⟨(R Z2379 u78 78),(R Z5127 u78 78),(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨(R u44 Z3069 44),Z5695,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z680,Z4062,(R Z7015 u104 104),Z680⟩,⟨(R Z1551 u78 78),(R Z4802 u8 8),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u57 Z2490 57),Z5228,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3247,(R Z5863 u56 56),Z3247,Z3247⟩⟩,⟨⟨(R Z827 u78 78),Z4246,(R Z7425 u88 88),(R Z827 u78 78)⟩,⟨Z1812,(R Z4901 u8 8),Z1812,Z1812⟩,⟨Z2688,Z5350,Z2688,Z2688⟩,⟨Z3378,(R Z6318 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z172,Z3647,Z6725,Z172⟩,⟨(R u21 Z1152 21),Z4550,Z7699,(R u21 Z1152 21)⟩,⟨Z2222,(R Z5064 u78 78),Z2222,Z2222⟩,⟨(R u57 Z2929 57),Z5527,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u27 Z518 27),Z3880,Z6921,(R u27 Z518 27)⟩,⟨(R u91 Z1423 91),(R Z4740 u8 8),Z7837,(R u91 Z1423 91)⟩,⟨Z2414,(R (R Z5154 u36 36) u78 78),Z2414,Z2414⟩,⟨(R u121 Z3137 121),(R Z5749 u56 56),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u7 Z735 7),(R Z4108 u56 56),(R Z7295 u88 88),(R u7 Z735 7)⟩,⟨(R u91 Z1586 91),(R Z4827 u8 8),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2568,(R Z5258 u36 36),Z2568,Z2568⟩,⟨Z3277,(R Z6000 u104 104),Z3277,Z3277⟩⟩,⟨⟨(R u91 Z964 91),Z4328,(R Z7453 u104 104),(R u91 Z964 91)⟩,⟨(R u101 Z1890 101),(R Z4919 u78 78),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 Z2714 37),(R Z5376 u36 36),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3446,(R Z6470 u88 88),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z193,Z3742,(R Z6785 u104 104),Z193⟩,⟨(R Z1223 u56 56),Z4596,Z7722,(R Z1223 u56 56)⟩,⟨(R u37 Z2291 37),(R Z5083 u78 78),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2945 121),(R Z5581 u56 56),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u44 Z584 44),(R Z3992 u8 8),Z6943,(R u44 Z584 44)⟩,⟨(R Z1498 u85 85),(R (R (R Z4764 u8 8) u56 56) u78 78),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2434,(R Z5173 u78 78),Z2434,Z2434⟩,⟨Z3181,(R Z5776 u36 36),Z3181,Z3181⟩⟩,⟨⟨Z773,(R Z4160 u78 78),(R Z7340 u88 88),Z773⟩,⟨Z1627,(R Z4851 u8 8),Z1627,Z1627⟩,⟨Z2624,Z5293,Z2624,Z2624⟩,⟨Z3302,(R Z6072 u104 104),Z3302,Z3302⟩⟩,⟨⟨(R u18 Z1003 18),Z4380,Z7478,(R u18 Z1003 18)⟩,⟨(R u101 Z1941 101),Z4947,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2781,Z5409,Z2781,Z2781⟩,⟨Z3489,(R Z6491 u88 88),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3569,(R Z6605 u104 104),(R u65 Z28 65)⟩,⟨(R u21 (R u18 Z1096 18) 21),Z4470,(R Z7654 u88 88),(R u21 (R u18 Z1096 18) 21)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z5005,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R Z2827 u56 56),(R Z5466 u36 36),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),Z3811,(R Z6848 u104 104),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨(R u91 Z1378 91),Z4664,Z7786,(R u91 Z1378 91)⟩,⟨(R Z2350 u38 38),(R Z5108 u78 78),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2981 121),(R Z5665 u36 36),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z4034 u8 8) u56 56),(R Z7001 u104 104),(R Z643 u5 5)⟩,⟨Z1528,(R Z4786 u8 8),Z1528,Z1528⟩,⟨(R u44 Z2454 44),(R Z5198 u36 36),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3207,(R Z5828 u56 56),Z3207,Z3207⟩⟩,⟨⟨Z809,(R Z4214 u36 36),(R Z7376 u104 104),Z809⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z4876 u8 8),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2676,Z5333,Z2676,Z2676⟩,⟨Z3327,(R Z6261 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3616,Z6665,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u18 Z1112 18),Z4524,(R Z7677 u88 88),(R u18 Z1112 18)⟩,⟨(R u74 Z2150 74),Z5040,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨Z2857,(R Z5495 u56 56),Z2857,Z2857⟩⟩,⟨⟨(R u74 Z488 74),Z3859,Z6873,(R u74 Z488 74)⟩,⟨(R u27 Z1395 27),(R Z4712 u56 56),(R Z7810 u104 104),(R u27 Z1395 27)⟩,⟨Z2386,(R (R Z5134 u56 56) u78 78),Z2386,Z2386⟩,⟨(R Z3099 u108 108),(R Z5703 u56 56),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z687,Z4074,Z7025,Z687⟩,⟨(R u27 Z1558 27),(R Z4806 u8 8),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2529 121),(R Z5237 u36 36),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3259,(R Z5870 u56 56),Z3259,Z3259⟩⟩,⟨⟨(R u18 Z894 18),(R Z4276 u36 36),(R Z7430 u88 88),(R u18 Z894 18)⟩,⟨Z1817,(R Z4905 u78 78),Z1817,Z1817⟩,⟨Z2693,Z5354,Z2693,Z2693⟩,⟨Z3385,Z6341,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z178,Z3663,Z6729,Z178⟩,⟨(R u21 (R u7 Z1162 7) 21),(R Z4562 u36 36),Z7703,(R u21 (R u7 Z1162 7) 21)⟩,⟨(R u44 Z2229 44),(R (R Z5069 u56 56) u78 78),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2933 121),(R Z5544 u36 36),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u27 Z531 27),Z3886,Z6927,(R u27 Z531 27)⟩,⟨(R u91 Z1427 91),(R Z4749 u8 8),Z7842,(R u91 Z1427 91)⟩,⟨Z2418,(R (R Z5161 u56 56) u78 78),Z2418,Z2418⟩,⟨(R u121 Z3144 121),(R (R Z5757 u36 36) u56 56),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u7 Z742 7),Z4120,Z7301,(R u7 Z742 7)⟩,⟨(R u91 Z1596 91),(R Z4835 u8 8),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2590 u82 82) u98 98),(R Z5269 u36 36),(R (R Z2590 u82 82) u98 98),(R (R Z2590 u82 82) u98 98)⟩,⟨(R Z3288 u56 56),Z6028,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R u91 Z973 91),Z4344,Z7459,(R u91 Z973 91)⟩,⟨(R u101 Z1894 101),Z4925,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2729 101),(R Z5380 u36 36),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3454,(R Z6477 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u8 8),Z3747,(R Z6820 u88 88),(R (R (R Z268 u2 2) u5 5) u8 8)⟩,⟨Z1254,Z4614,Z7726,Z1254⟩,⟨(R u101 Z2310 101),(R Z5088 u78 78),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2949 57),Z5591,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z596,(R Z4002 u8 8),(R Z6973 u88 88),Z596⟩,⟨Z1503,(R Z4768 u8 8),Z1503,Z1503⟩,⟨Z2438,(R Z5177 u78 78),Z2438,Z2438⟩,⟨Z3187,(R Z5780 u36 36),Z3187,Z3187⟩⟩,⟨⟨Z777,(R Z4170 u78 78),(R Z7345 u104 104),Z777⟩,⟨Z1631,(R Z4856 u8 8),Z1631,Z1631⟩,⟨Z2632,Z5297,Z2632,Z2632⟩,⟨Z3306,Z6085,Z3306,Z3306⟩⟩,⟨⟨Z1025,Z4398,Z7482,Z1025⟩,⟨(R u37 Z1960 37),Z4967,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2791,(R Z5421 u36 36),Z2791,Z2791⟩,⟨Z3510,(R Z6502 u104 104),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3575,(R Z6616 u104 104),(R u65 Z32 65)⟩,⟨(R u21 (R u18 Z1100 18) 21),Z4480,(R Z7658 u88 88),(R u21 (R u18 Z1100 18) 21)⟩,⟨(R u57 Z2083 57),(R (R Z5017 u36 36) u56 56),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2833,(R Z5472 u36 36),Z2833,Z2833⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z3817,Z6854,(R (R Z401 u71 71) u104 104)⟩,⟨(R u91 Z1382 91),Z4672,Z7790,(R u91 Z1382 91)⟩,⟨(R Z2355 u38 38),(R Z5113 u78 78),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z5676 u56 56),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z666 u78 78),(R Z4042 u8 8),Z7006,(R Z666 u78 78)⟩,⟨Z1535,(R Z4790 u8 8),Z1535,Z1535⟩,⟨Z2471,(R Z5212 u36 36),Z2471,Z2471⟩,⟨Z3219,(R Z5847 u56 56),Z3219,Z3219⟩⟩,⟨⟨Z813,Z4224,Z7386,Z813⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R Z4885 u8 8) u56 56),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38)⟩,⟨Z2680,Z5338,Z2680,Z2680⟩,⟨Z3351,Z6270,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3633,Z6698,(R u65 Z118 65)⟩,⟨Z1141,Z4532,(R Z7681 u88 88),Z1141⟩,⟨(R u44 Z2175 44),Z5048,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2890,Z5510,Z2890,Z2890⟩⟩,⟨⟨(R u74 Z501 74),Z3864,Z6877,(R u74 Z501 74)⟩,⟨(R u27 Z1399 27),Z4722,(R Z7814 u104 104),(R u27 Z1399 27)⟩,⟨Z2392,(R Z5141 u78 78),Z2392,Z2392⟩,⟨(R Z3103 u108 108),(R Z5716 u36 36),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R Z697 u10 10),Z4088,Z7029,(R Z697 u10 10)⟩,⟨(R u27 Z1565 27),(R Z4811 u8 8),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u18 Z2548 18),Z5244,(R u18 Z2548 18),(R u18 Z2548 18)⟩,⟨Z3264,Z5955,Z3264,Z3264⟩⟩,⟨⟨(R u18 (R (R Z904 u2 2) u17 17) 18),(R Z4300 u56 56),Z7435,(R u18 (R (R Z904 u2 2) u17 17) 18)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z4910 u78 78),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2697,Z5360,Z2697,Z2697⟩,⟨Z3403,(R Z6457 u88 88),Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z185,Z3670,Z6768,Z185⟩,⟨(R (R (R Z1197 u71 71) u85 85) u88 88),(R Z4572 u36 36),(R Z7708 u104 104),(R (R (R Z1197 u71 71) u85 85) u88 88)⟩,⟨(R u44 Z2236 44),(R Z5073 u78 78),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2937 121),Z5567,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z3976 u8 8),Z6931,(R u91 Z554 91)⟩,⟨Z1447,(R (R Z4753 u8 8) u78 78),Z7848,Z1447⟩,⟨Z2425,(R Z5165 u78 78),Z2425,Z2425⟩,⟨Z3158,(R Z5765 u36 36),Z3158,Z3158⟩⟩,⟨⟨Z753,(R Z4142 u78 78),Z7305,Z753⟩,⟨Z1614,(R (R Z4839 u8 8) u36 36),Z1614,Z1614⟩,⟨Z2594,(R Z5274 u36 36),Z2594,Z2594⟩,⟨Z3294,(R Z6054 u88 88),Z3294,Z3294⟩⟩,⟨⟨(R u91 Z982 91),(R Z4354 u56 56),(R Z7464 u104 104),(R u91 Z982 91)⟩,⟨(R u101 Z1898 101),Z4930,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2740 101),Z5388,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3462,(R Z6482 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),Z3754,(R Z6825 u88 88),(R (R (R Z272 u2 2) u5 5) u38 38)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4626,Z7731,(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2317 101),(R Z5095 u78 78),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2953 57),(R Z5598 u36 36),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z608,(R (R Z4010 u8 8) u36 36),(R Z6978 u88 88),Z608⟩,⟨Z1508,(R Z4773 u8 8),Z1508,Z1508⟩,⟨(R u44 Z2442 44),(R Z5182 u78 78),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3195,(R (R Z5785 u36 36) u56 56),Z3195,Z3195⟩⟩,⟨⟨Z783,(R Z4182 u78 78),Z7351,Z783⟩,⟨Z1642,(R (R Z4861 u8 8) u36 36),Z1642,Z1642⟩,⟨Z2644,Z5305,Z2644,Z2644⟩,⟨Z3310,Z6090,Z3310,Z3310⟩⟩,⟨⟨(R (R Z1038 u82 82) u88 88),Z4412,Z7486,(R (R Z1038 u82 82) u88 88)⟩,⟨(R u37 Z1970 37),Z4983,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2795,Z5428,Z2795,Z2795⟩,⟨Z3522,Z6513,Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3547,(R Z6569 u104 104),(R u65 Z20 65)⟩,⟨(R u21 Z1057 21),Z4444,(R Z7637 u88 88),(R u21 Z1057 21)⟩,⟨(R u101 Z1995 101),(R Z4992 u36 36),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2803,Z5446,Z2803,Z2803⟩⟩,⟨⟨(R Z297 u78 78),Z3786,(R Z6831 u104 104),(R Z297 u78 78)⟩,⟨(R Z1330 u10 10),Z4646,(R Z7773 u104 104),(R Z1330 u10 10)⟩,⟨Z2333,(R Z5101 u78 78),Z2333,Z2333⟩,⟨(R u121 Z2974 121),Z5633,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z624,(R Z4020 u8 8),(R Z6984 u104 104),Z624⟩,⟨Z1513,(R Z4778 u8 8),Z1513,Z1513⟩,⟨(R u44 Z2447 44),(R (R Z5188 u56 56) u78 78),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3200,Z5799,Z3200,Z3200⟩⟩,⟨⟨Z793,Z4198,Z7366,Z793⟩,⟨(R Z1654 u88 88),(R (R Z4866 u8 8) u36 36),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2656,Z5315,Z2656,Z2656⟩,⟨Z3315,Z6100,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3591,(R Z6623 u104 104),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u21 Z1105 21),(R Z4500 u56 56),(R (R Z7664 u88 88) u104 104),(R u21 Z1105 21)⟩,⟨(R u121 Z2106 121),Z5026,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2840,Z5480,Z2840,Z2840⟩⟩,⟨⟨Z406,Z3830,(R Z6860 u104 104),Z406⟩,⟨(R u91 Z1388 91),Z4686,(R Z7803 u104 104),(R u91 Z1388 91)⟩,⟨Z2376,(R Z5121 u78 78),Z2376,Z2376⟩,⟨(R u121 (R u91 Z3040 91) 121),Z5688,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z674,(R Z4052 u78 78),(R Z7012 u104 104),Z674⟩,⟨(R Z1547 u78 78),(R Z4799 u8 8),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R Z2485 u104 104),Z5223,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3240,Z5854,Z3240,Z3240⟩⟩,⟨⟨(R Z824 u78 78),(R Z4240 u56 56),Z7395,(R Z824 u78 78)⟩,⟨(R Z1791 u33 33),(R (R Z4898 u8 8) u56 56),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2685,Z5347,Z2685,Z2685⟩,⟨Z3373,Z6306,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z3642,Z6720,(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R (R Z1147 u82 82) u88 88),Z4544,(R Z7686 u88 88),(R (R Z1147 u82 82) u88 88)⟩,⟨(R Z2219 u108 108),(R Z5061 u78 78),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R (R Z2911 u88 88) u104 104),Z5523,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R (R u74 Z510 74) u78 78),Z3875,Z6883,(R (R u74 Z510 74) u78 78)⟩,⟨(R u27 Z1404 27),Z4732,Z7834,(R u27 Z1404 27)⟩,⟨Z2404,(R (R Z5151 u36 36) u78 78),Z2404,Z2404⟩,⟨(R u57 Z3123 57),Z5737,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z731,Z4098,Z7034,Z731⟩,⟨(R u91 Z1580 91),(R Z4819 u8 8),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u34 Z2558 34),Z5252,(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3271,Z5986,Z3271,Z3271⟩⟩,⟨⟨(R u27 Z941 27),Z4322,Z7441,(R u27 Z941 27)⟩,⟨(R u37 Z1885 37),(R Z4916 u78 78),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2706 37),(R Z5369 u56 56),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3441,(R (R Z6463 u88 88) u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z190,Z3694,Z6776,Z190⟩,⟨Z1206,(R Z4588 u36 36),Z7719,Z1206⟩,⟨(R u37 Z2281 37),(R Z5079 u78 78),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2942 121),(R Z5577 u56 56),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z565,(R Z3986 u8 8),Z6940,Z565⟩,⟨(R Z1494 u85 85),(R (R Z4759 u8 8) u78 78),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2431,(R Z5170 u78 78),Z2431,Z2431⟩,⟨Z3178,(R Z5773 u36 36),Z3178,Z3178⟩⟩,⟨⟨Z766,(R Z4154 u78 78),(R Z7337 u88 88),Z766⟩,⟨Z1622,(R Z4847 u8 8),Z1622,Z1622⟩,⟨Z2619,Z5285,Z2619,Z2619⟩,⟨Z3299,(R Z6069 u104 104),Z3299,Z3299⟩⟩,⟨⟨(R u18 Z1000 18),Z4370,Z7475,(R u18 Z1000 18)⟩,⟨(R u101 Z1904 101),Z4939,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z5404 u56 56),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3472,(R Z6488 u88 88),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3564,Z6590,(R u65 Z24 65)⟩,⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),Z4460,(R Z7641 u88 88),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z4997,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2817,Z5457,Z2817,Z2817⟩⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z3794,Z6836,(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨(R u27 Z1365 27),Z4656,Z7783,(R u27 Z1365 27)⟩,⟨Z2342,(R (R Z5105 u36 36) u78 78),Z2342,Z2342⟩,⟨(R u121 Z2978 121),Z5650,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4028 u8 8),Z6989,(R Z639 u5 5)⟩,⟨Z1519,(R Z4783 u8 8),Z1519,Z1519⟩,⟨Z2451,Z5193,Z2451,Z2451⟩,⟨Z3204,(R Z5813 u56 56),Z3204,Z3204⟩⟩,⟨⟨(R Z802 u8 8),Z4206,(R Z7373 u104 104),(R Z802 u8 8)⟩,⟨(R Z1658 u88 88),(R (R Z4872 u8 8) u56 56),(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨(R (R Z2673 u36 36) u56 56),Z5326,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3321,(R Z6248 u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,(R Z6628 u104 104),(R u1 Z91 1)⟩,⟨Z1109,Z4512,(R Z7674 u88 88),Z1109⟩,⟨(R u34 Z2122 34),Z5036,(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨Z2854,(R Z5490 u56 56),Z2854,Z2854⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3841,Z6870,(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1392 91),Z4700,(R Z7807 u104 104),(R u91 Z1392 91)⟩,⟨(R Z2380 u78 78),(R Z5129 u78 78),(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨Z3074,(R Z5698 u56 56),Z3074,Z3074⟩⟩,⟨⟨Z681,Z4064,Z7022,Z681⟩,⟨(R Z1552 u78 78),(R (R Z4803 u8 8) u36 36),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u57 Z2499 57),Z5230,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3251,(R Z5864 u56 56),Z3251,Z3251⟩⟩,⟨⟨(R Z829 u78 78),Z4250,(R (R Z7426 u88 88) u104 104),(R Z829 u78 78)⟩,⟨Z1813,(R Z4902 u8 8),Z1813,Z1813⟩,⟨Z2690,Z5351,Z2690,Z2690⟩,⟨Z3380,(R Z6319 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z174,Z3649,Z6726,Z174⟩,⟨(R u7 Z1154 7),Z4552,Z7700,(R u7 Z1154 7)⟩,⟨(R u44 Z2224 44),(R Z5065 u78 78),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2930 121),Z5529,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u27 Z522 27),Z3881,Z6923,(R u27 Z522 27)⟩,⟨(R u91 Z1424 91),(R (R Z4741 u8 8) u36 36),Z7838,(R u91 Z1424 91)⟩,⟨Z2415,(R (R Z5155 u36 36) u78 78),Z2415,Z2415⟩,⟨(R u121 Z3138 121),Z5750,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z737,Z4110,Z7296,Z737⟩,⟨(R u91 Z1590 91),(R Z4829 u8 8),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2578,Z5259,Z2578,Z2578⟩,⟨Z3280,Z6018,Z3280,Z3280⟩⟩,⟨⟨(R u91 Z967 91),(R Z4332 u36 36),Z7455,(R u91 Z967 91)⟩,⟨(R u101 Z1891 101),Z4921,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z5377 u36 36),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3449,(R Z6471 u88 88),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3743,Z6790,(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4598,Z7723,(R (R Z1224 u8 8) u56 56)⟩,⟨(R u37 Z2296 37),(R (R Z5084 u56 56) u78 78),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z2946,(R Z5583 u56 56),Z2946,Z2946⟩⟩,⟨⟨(R Z586 u10 10),(R Z3994 u8 8),Z6944,(R Z586 u10 10)⟩,⟨(R Z1499 u85 85),(R (R Z4765 u8 8) u78 78),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2435,(R (R Z5174 u56 56) u78 78),Z2435,Z2435⟩,⟨Z3183,(R Z5777 u36 36),Z3183,Z3183⟩⟩,⟨⟨(R Z774 u71 71),(R Z4162 u78 78),(R Z7341 u88 88),(R Z774 u71 71)⟩,⟨Z1628,(R Z4852 u8 8),Z1628,Z1628⟩,⟨Z2626,(R Z5294 u56 56),Z2626,Z2626⟩,⟨Z3303,Z6078,Z3303,Z3303⟩⟩,⟨⟨(R u18 Z1005 18),(R Z4384 u36 36),Z7479,(R u18 Z1005 18)⟩,⟨(R (R Z1957 u98 98) u104 104),(R Z4948 u56 56),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2783,(R Z5412 u56 56),Z2783,Z2783⟩,⟨Z3491,(R Z6492 u88 88),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3570,(R Z6606 u104 104),(R u65 Z29 65)⟩,⟨(R u21 Z1097 21),Z4472,(R Z7655 u88 88),(R u21 Z1097 21)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z5010,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R Z2829 u56 56),(R Z5467 u36 36),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u7 (R Z326 u5 5) 7),Z3813,Z6850,(R u7 (R Z326 u5 5) 7)⟩,⟨(R u91 Z1379 91),Z4666,Z7787,(R u91 Z1379 91)⟩,⟨(R Z2351 u38 38),(R Z5109 u78 78),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2982 121),(R Z5669 u36 36),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z644 u5 5),(R (R Z4036 u8 8) u56 56),Z7003,(R Z644 u5 5)⟩,⟨Z1530,(R Z4787 u8 8),Z1530,Z1530⟩,⟨Z2455,Z5199,Z2455,Z2455⟩,⟨Z3208,Z5840,Z3208,Z3208⟩⟩,⟨⟨Z810,(R Z4216 u36 36),Z7383,Z810⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R Z4879 u8 8) u56 56),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨Z2677,Z5334,Z2677,Z2677⟩,⟨Z3337,(R Z6262 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3619,Z6676,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u18 Z1113 18),Z4526,(R Z7678 u88 88),(R u18 Z1113 18)⟩,⟨(R u74 Z2162 74),Z5042,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨Z2858,(R Z5505 u56 56),Z2858,Z2858⟩⟩,⟨⟨(R u74 Z489 74),Z3860,Z6874,(R u74 Z489 74)⟩,⟨(R u27 Z1396 27),(R Z4714 u56 56),(R Z7811 u104 104),(R u27 Z1396 27)⟩,⟨Z2388,(R Z5135 u78 78),Z2388,Z2388⟩,⟨Z3100,(R Z5704 u56 56),Z3100,Z3100⟩⟩,⟨⟨Z691,Z4076,Z7026,Z691⟩,⟨(R u27 Z1559 27),(R Z4807 u8 8),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2537,Z5240,Z2537,Z2537⟩,⟨Z3260,(R Z5871 u56 56),Z3260,Z3260⟩⟩,⟨⟨(R u18 Z896 18),Z4288,(R Z7431 u88 88),(R u18 Z896 18)⟩,⟨Z1854,(R Z4907 u78 78),Z1854,Z1854⟩,⟨Z2694,Z5356,Z2694,Z2694⟩,⟨Z3386,(R Z6449 u88 88),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z180,Z3665,Z6730,Z180⟩,⟨(R u21 (R u7 Z1164 7) 21),(R Z4564 u36 36),Z7704,(R u21 (R u7 Z1164 7) 21)⟩,⟨(R u44 Z2230 44),(R Z5070 u78 78),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2934 121),(R (R Z5547 u36 36) u56 56),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z541 91),Z3890,Z6928,(R u91 Z541 91)⟩,⟨(R u91 Z1428 91),(R Z4750 u8 8),Z7843,(R u91 Z1428 91)⟩,⟨Z2420,(R Z5162 u78 78),Z2420,Z2420⟩,⟨(R u121 Z3149 121),(R Z5759 u36 36),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u7 Z744 7),(R Z4122 u78 78),Z7302,(R u7 Z744 7)⟩,⟨(R u91 Z1597 91),(R Z4836 u8 8),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2591 u82 82) u98 98),(R Z5270 u36 36),(R (R Z2591 u82 82) u98 98),(R (R Z2591 u82 82) u98 98)⟩,⟨(R Z3289 u56 56),Z6038,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨(R u91 Z977 91),Z4346,Z7460,(R u91 Z977 91)⟩,⟨(R u101 Z1895 101),(R Z4927 u36 36),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2732 101),(R Z5381 u36 36),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3456,(R Z6479 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z3749,(R (R Z6821 u88 88) u104 104),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4616,Z7727,(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2311 101),(R Z5090 u78 78),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2950 57),Z5593,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u74 Z602 74),(R Z4004 u8 8),(R (R Z6974 u88 88) u104 104),(R u74 Z602 74)⟩,⟨Z1504,(R Z4769 u8 8),Z1504,Z1504⟩,⟨Z2439,(R Z5178 u78 78),Z2439,Z2439⟩,⟨Z3192,(R Z5782 u36 36),Z3192,Z3192⟩⟩,⟨⟨Z778,(R (R Z4176 u56 56) u78 78),Z7347,Z778⟩,⟨Z1632,(R Z4857 u8 8),Z1632,Z1632⟩,⟨Z2639,Z5300,Z2639,Z2639⟩,⟨Z3307,Z6086,Z3307,Z3307⟩⟩,⟨⟨Z1035,(R Z4406 u56 56),Z7483,Z1035⟩,⟨(R u37 Z1961 37),Z4979,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2792,Z5424,Z2792,Z2792⟩,⟨Z3517,(R Z6503 u104 104),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3577,(R Z6618 u104 104),(R u65 Z33 65)⟩,⟨(R u21 (R u18 Z1101 18) 21),Z4484,(R Z7659 u88 88),(R u21 (R u18 Z1101 18) 21)⟩,⟨(R Z2086 u33 33),(R Z5018 u36 36),(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨Z2834,Z5473,Z2834,Z2834⟩⟩,⟨⟨(R (R (R Z402 u71 71) u88 88) u104 104),Z3820,Z6855,(R (R (R Z402 u71 71) u88 88) u104 104)⟩,⟨(R u91 Z1383 91),(R Z4678 u56 56),Z7791,(R u91 Z1383 91)⟩,⟨Z2356,(R Z5115 u78 78),Z2356,Z2356⟩,⟨(R u57 (R u27 Z3014 27) 57),Z5677,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z668 u78 78),(R Z4044 u8 8),Z7007,(R Z668 u78 78)⟩,⟨Z1537,(R Z4792 u8 8),Z1537,Z1537⟩,⟨Z2477,Z5213,Z2477,Z2477⟩,⟨Z3232,(R Z5848 u56 56),Z3232,Z3232⟩⟩,⟨⟨Z820,Z4226,Z7388,Z820⟩,⟨Z1765,(R Z4886 u8 8),Z1765,Z1765⟩,⟨Z2681,Z5339,Z2681,Z2681⟩,⟨Z3352,Z6276,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3635,Z6700,(R u65 Z129 65)⟩,⟨(R (R (R Z1142 u82 82) u85 85) u88 88),Z4536,(R Z7682 u88 88),(R (R (R Z1142 u82 82) u85 85) u88 88)⟩,⟨Z2207,Z5049,Z2207,Z2207⟩,⟨Z2896,Z5514,Z2896,Z2896⟩⟩,⟨⟨(R (R u74 Z506 74) u78 78),Z3866,Z6878,(R (R u74 Z506 74) u78 78)⟩,⟨(R u27 Z1400 27),Z4724,(R Z7815 u104 104),(R u27 Z1400 27)⟩,⟨Z2395,(R (R Z5144 u56 56) u78 78),Z2395,Z2395⟩,⟨Z3105,Z5725,Z3105,Z3105⟩⟩,⟨⟨Z724,Z4090,Z7030,Z724⟩,⟨(R u27 Z1566 27),(R Z4812 u8 8),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u34 (R u18 Z2551 18) 34),Z5245,(R u34 (R u18 Z2551 18) 34),(R u34 (R u18 Z2551 18) 34)⟩,⟨Z3265,Z5970,Z3265,Z3265⟩⟩,⟨⟨(R u18 (R Z905 u17 17) 18),Z4304,(R Z7436 u104 104),(R u18 (R Z905 u17 17) 18)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z4912 u78 78),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2698,Z5361,Z2698,Z2698⟩,⟨Z3408,(R Z6458 u88 88),Z3408,Z3408⟩⟩⟩,⟨⟨⟨Z186,Z3689,Z6770,Z186⟩,⟨(R (R (R Z1198 u71 71) u85 85) u88 88),(R (R Z4576 u36 36) u56 56),(R Z7709 u104 104),(R (R (R Z1198 u71 71) u85 85) u88 88)⟩,⟨(R u44 Z2239 44),(R Z5075 u78 78),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2938 121),(R Z5568 u56 56),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z3978 u8 8) u78 78),(R Z6934 u88 88),(R u91 Z555 91)⟩,⟨(R u21 Z1455 21),(R (R Z4754 u8 8) u78 78),Z7850,(R u21 Z1455 21)⟩,⟨Z2427,(R Z5166 u78 78),Z2427,Z2427⟩,⟨Z3166,(R Z5767 u36 36),Z3166,Z3166⟩⟩,⟨⟨Z754,(R Z4146 u78 78),Z7306,Z754⟩,⟨Z1615,(R Z4840 u8 8),Z1615,Z1615⟩,⟨Z2600,(R Z5275 u36 36),Z2600,Z2600⟩,⟨Z3295,(R Z6056 u88 88),Z3295,Z3295⟩⟩,⟨⟨Z985,(R Z4356 u56 56),(R Z7465 u104 104),Z985⟩,⟨(R u101 Z1899 101),Z4931,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2748 u85 85),Z5390,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3463,(R Z6483 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z285,Z3756,(R Z6826 u88 88),Z285⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4628,Z7732,(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2320 101),(R Z5096 u78 78),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2954 57),Z5601,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4012 u8 8) u36 36),(R Z6979 u88 88),(R Z616 u108 108)⟩,⟨Z1509,(R (R Z4774 u8 8) u36 36),Z1509,Z1509⟩,⟨Z2443,(R (R Z5183 u56 56) u78 78),Z2443,Z2443⟩,⟨Z3196,(R Z5787 u36 36),Z3196,Z3196⟩⟩,⟨⟨Z784,(R Z4184 u78 78),Z7352,Z784⟩,⟨Z1644,(R (R Z4862 u8 8) u36 36),Z1644,Z1644⟩,⟨Z2646,(R Z5307 u56 56),Z2646,Z2646⟩,⟨Z3311,Z6093,Z3311,Z3311⟩⟩,⟨⟨(R (R Z1041 u82 82) u88 88),Z4416,Z7487,(R (R Z1041 u82 82) u88 88)⟩,⟨(R u37 (R u7 Z1971 7) 37),Z4984,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨Z2797,Z5429,Z2797,Z2797⟩,⟨Z3524,Z6515,Z3524,Z3524⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38857 ok38857)
