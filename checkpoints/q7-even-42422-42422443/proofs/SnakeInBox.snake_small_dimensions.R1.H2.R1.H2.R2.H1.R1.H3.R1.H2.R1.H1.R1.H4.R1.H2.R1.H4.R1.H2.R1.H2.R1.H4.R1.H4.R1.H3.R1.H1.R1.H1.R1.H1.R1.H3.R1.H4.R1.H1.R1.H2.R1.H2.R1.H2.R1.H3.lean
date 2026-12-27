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
private def s26399 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3187075) (lf 155655) (lf 155655)) (node (lf 1062952877965025420) (lf 954862086713409588) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14698569875) (lf 108857020432435) (lf 14698569875) (lf 14698569875)) (node (lf 16712114405) (lf 8560280138883256778800) (lf 16712114405) (lf 16712114405))) (node (node (lf 96766755176584) (lf 878300893987373086) (lf 96766755176584) (lf 96766755176584)) (node (lf 1515687) (lf 9150359772062875484200) (lf 1515687) (lf 1515687)) (node (lf 69825364418591) (lf 8117360100739585015816) (lf 69825364418591) (lf 69825364418591)) (node (lf 139104664527037) (lf 9445732885811436437596) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1810573) (lf 1144021519816441908) (lf 1810573) (lf 1810573)) (node (lf 139101174472877) (lf 900825490670485556) (lf 139101174472877) (lf 139101174472877)) (node (lf 1099008067021611234) (lf 8707709956493916209164) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3252619)) (node (node (lf 11745435815) (lf 1144037459983581280) (lf 11745435815) (lf 11745435815)) (node (lf 1468229558850871302) (lf 990868890009886732) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 139104127590573) (lf 8707854079378573721626) (lf 139104127590573) (lf 139104127590573)) (lf 3350935))) (node (node (node (lf 1155205) (lf 107213659177000) (lf 1155205) (lf 1155205)) (node (lf 130854635831471) (lf 123158725263456) (lf 130854635831471) (lf 130854635831471)) (node (lf 1108003719927611542) (lf 127555362160720) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023639) (lf 8781541995173441486908) (lf 2023639) (lf 2023639))) (node (node (lf 2080579607) (lf 1144021518340046878) (lf 2080579607) (lf 2080579607)) (node (lf 4362543145) (lf 9297996775047603634216) (lf 4362543145) (lf 4362543145)) (node (lf 6510338141) (lf 1071931485487497224) (lf 6510338141) (lf 6510338141)) (lf 141304358985951)) (node (node (lf 122606352326811) (lf 1008911878976176192) (lf 122606352326811) (lf 122606352326811)) (node (lf 8523341871) (lf 131956697792612) (lf 8523341871) (lf 8523341871)) (node (lf 131407143297191) (lf 8191345237617185357836) (lf 131407143297191) (lf 131407143297191)) (lf 3211535)) (node (node (lf 97318121824393) (lf 1144050654123114616) (lf 97318121824393) (lf 97318121824393)) (node (lf 876623) (lf 806241100657721370) (lf 876623) (lf 876623)) (node (lf 140203907735783) (lf 8117414157129253093408) (lf 140203907735783) (lf 140203907735783)) (lf 3293511))) (node (node (node (lf 110510650499207) (lf 125353990381668) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318524493969) (lf 6862945483724127797272) (lf 97318524493969) (lf 97318524493969)) (node (lf 8255152219) (lf 1153052355081388083) (lf 8255152219) (lf 8255152219)) (node (lf 8523833403) (lf 999907975236288582) (lf 8523833403) (lf 8523833403))) (node (node (lf 10805780617) (lf 837764098019508268) (lf 10805780617) (lf 10805780617)) (node (lf 8254873627) (lf 7084333445201925619756) (lf 8254873627) (lf 8254873627)) (node (lf 8657838161) (lf 7305604284502109274124) (lf 8657838161) (lf 8657838161)) (lf 70926889590881)) (node (node (lf 1297089471455674392) (lf 125357748478052) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 70922862567473) (lf 630578722608611336) (lf 70922862567473) (lf 70922862567473)) (node (lf 136905372803301) (lf 6936696432321592819738) (lf 136905372803301) (lf 136905372803301)) (lf 3211553)) (node (node (lf 163834346455084) (lf 1008893187614048286) (lf 163834346455084) (lf 163834346455084)) (node (lf 1925259) (lf 87966299349024) (lf 1925259) (lf 1925259)) (node (lf 141303419347177) (lf 1071944679627030560) (lf 141303419347177) (lf 141303419347177)) (lf 3244381))) (node (node (node (lf 17985536013) (lf 878307490654584856) (lf 17985536013) (lf 17985536013)) (node (lf 8855301943827497320592) (lf 8486285987109820284958) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1567305453124927572) (lf 693629114774667272) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 114852675792889672658419804) (lf 1062970465587003472) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10805797005) (lf 109964250431534) (lf 10805797005) (lf 10805797005)) (node (lf 68723839311917) (lf 9297969756748374245422) (lf 68723839311917) (lf 68723839311917)) (node (lf 15504007331) (lf 8781370831999322030092) (lf 15504007331) (lf 15504007331)) (lf 141304224686305)) (node (node (lf 123705863905425) (lf 1144030866671910996) (lf 123705863905425) (lf 123705863905425)) (node (lf 141300197630113) (lf 1071931485487259656) (lf 141300197630113) (lf 141300197630113)) (node (lf 909419) (lf 7305757414586021543962) (lf 909419) (lf 909419)) (lf 3244337)) (node (node (lf 3288702989) (lf 810742500590780460) (lf 3288702989) (lf 3288702989)) (node (lf 909391) (lf 990888683031461936) (lf 909391) (lf 909391)) (node (lf 2056403) (lf 8117414165925346115632) (lf 2056403) (lf 2056403)) (lf 3309933)))) (node (node (node (node (lf 1597573) (lf 3441021) (lf 1597573) (lf 1597573)) (node (lf 401455) (lf 1116991673299042356) (lf 401455) (lf 401455)) (node (lf 6241820755) (lf 990900775847247923) (lf 6241820755) (lf 6241820755)) (node (lf 16980549845) (lf 8560289146082511536176) (lf 16980549845) (lf 16980549845))) (node (node (lf 1204243) (lf 109961767116830) (lf 1204243) (lf 1204243)) (node (lf 1466535) (lf 9150368779262130241576) (lf 1466535) (lf 1466535)) (node (lf 140202833862871) (lf 846751502105542664) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445872513900345131196) (lf 8781713149551467921500) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1302559) (lf 109964250529850) (lf 1302559) (lf 1302559)) (node (lf 16980091061) (lf 131954818580532) (lf 16980091061) (lf 16980091061)) (node (lf 134156258181349) (lf 8117459182130410602508) (lf 134156258181349) (lf 134156258181349)) (lf 3383707)) (node (node (lf 15503581351) (lf 1117018061242564708) (lf 15503581351) (lf 15503581351)) (node (lf 7896134315035445444742) (lf 1044912086343639052) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9298240007368015970476) (lf 8781713113267584204826) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3522881))) (node (node (node (lf 188423) (lf 98965711314996) (lf 188423) (lf 188423)) (node (lf 26941189365801) (lf 131956428898400) (lf 26941189365801) (lf 26941189365801)) (node (lf 8120885333) (lf 140749501890640) (lf 8120885333) (lf 8120885333)) (node (lf 141303956283625) (lf 1062952873400860732) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10268893331) (lf 109964250382376) (lf 10268893331) (lf 10268893331)) (node (lf 8120639529) (lf 9150449844055423057960) (lf 8120639529) (lf 8120639529)) (node (lf 6510338129) (lf 8707854069482969071624) (lf 6510338129) (lf 6510338129)) (lf 140203773386943)) (node (node (lf 855771900802187414) (lf 131954281373760) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12953575583) (lf 1135039062526099552) (lf 12953575583) (lf 12953575583)) (node (lf 9076870067985174806694) (lf 9445723834631716569100) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326223)) (node (node (lf 128104984289417) (lf 864774701003046936) (lf 128104984289417) (lf 128104984289417)) (node (lf 1679555) (lf 98416626106394) (lf 1679555) (lf 1679555)) (node (lf 9372026984762366017742) (lf 9445579730438756728864) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3244363))) (node (node (node (lf 110512261243017) (lf 16107724944) (lf 110512261243017) (lf 110512261243017)) (node (lf 132503030849681) (lf 7822230218754297856024) (lf 132503030849681) (lf 132503030849681)) (node (lf 14967087323) (lf 6936606350433440595976) (lf 14967087323) (lf 14967087323)) (node (lf 16980598971) (lf 1153030364848586822) (lf 16980598971) (lf 16980598971))) (node (node (lf 1269787) (lf 109964250415148) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 9150368781461153497132) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345490653) (lf 8559982881516640485388) (lf 141302345490653) (lf 141302345490653)) (lf 141304359002361)) (node (node (lf 10805829785) (lf 16107765955) (lf 10805829785) (lf 10805829785)) (node (lf 96718788228421268288241712) (lf 806232303356608520) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 136904835899561) (lf 8191075029336124031002) (lf 136904835899561) (lf 136904835899561)) (lf 3195173)) (node (node (lf 1417261) (lf 1144001176435408926) (lf 1417261) (lf 1417261)) (node (lf 15906480269) (lf 990890335050367008) (lf 15906480269) (lf 15906480269)) (node (lf 1153054011731837160) (lf 8707854082677108604960) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3162463))) (node (node (node (lf 7527046280383705464964) (lf 1008889888743620632) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 434227) (lf 8265006123018195828766) (lf 434227) (lf 434227)) (node (lf 139103322218709) (lf 6493974564656153624584) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224768221) (lf 1062971565098647632) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 1548443) (lf 1135014320159031342) (lf 1548443) (lf 1548443)) (node (lf 11658900734477227950124) (lf 1080969475362652206) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 7315693667) (lf 792710505600253964) (lf 7315693667) (lf 7315693667)) (lf 141303956250817)) (node (node (lf 124256760676515) (lf 131955758227542) (lf 124256760676515) (lf 124256760676515)) (node (lf 9445602264933595480224) (lf 1112473779751305228) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15906726115) (lf 891797393983979546) (lf 15906726115) (lf 15906726115)) (lf 3391797)) (node (node (lf 59926672416781) (lf 1008900884195442732) (lf 59926672416781) (lf 59926672416781)) (node (lf 184724396580942) (lf 1062947930162167856) (lf 184724396580942) (lf 184724396580942)) (node (lf 1728691) (lf 891809488611885104) (lf 1728691) (lf 1728691)) (lf 3285391)))) (node (node (node (node (lf 1204363) (lf 3408255) (lf 1204363) (lf 1204363)) (node (lf 385063) (lf 1008908580776837178) (lf 385063) (lf 385063)) (node (lf 16443482325) (lf 1112516664597741638) (lf 16443482325) (lf 16443482325)) (node (lf 16443416757) (lf 8707908134668730171440) (lf 16443416757) (lf 16443416757))) (node (node (lf 1728659) (lf 963877533244899358) (lf 1728659) (lf 1728659)) (node (lf 2023615) (lf 7084360464600666636328) (lf 2023615) (lf 2023615)) (node (lf 140202699579551) (lf 8781496930589865377800) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445872510601273245884) (lf 9445804944504986124382) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 4228128799) (lf 131954483085370) (lf 4228128799) (lf 4228128799)) (node (lf 4362592315) (lf 1008916280579457088) (lf 4362592315) (lf 4362592315)) (node (lf 108203214782563847118798886) (lf 8781541968785162420236) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3326217)) (node (node (lf 2751782921) (lf 1144039659006836836) (lf 2751782921) (lf 2751782921)) (node (lf 128106595147913) (lf 1071933684510515212) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826438324327) (lf 8117360113933724549152) (lf 69826438324327) (lf 69826438324327)) (lf 3227973))) (node (node (node (lf 11208302727) (lf 105562781081664) (lf 11208302727) (lf 11208302727)) (node (lf 11215908654132681343016) (lf 131956697333860) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8120885273) (lf 1044956066809086003) (lf 8120885273) (lf 8120885273)) (node (lf 9445854497302812360888) (lf 8560280145480326545468) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7895918115861830975622) (lf 1026913083346157608) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622837) (lf 1080987067146305576) (lf 16711622837) (lf 16711622837)) (node (lf 53332689952801) (lf 8707863076682223829000) (lf 53332689952801) (lf 53332689952801)) (lf 9445881518900173848766)) (node (node (lf 999903581619609750) (lf 1135012668542779456) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 17114325179) (lf 1135039062794535012) (lf 17114325179) (lf 17114325179)) (node (lf 66527500754985) (lf 9445732841830971326476) (lf 66527500754985) (lf 66527500754985)) (lf 3162395)) (node (node (lf 1044931881915957384) (lf 1143997877900525592) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1695939) (lf 1044919782925033498) (lf 1695939) (lf 1695939)) (node (lf 9372026984762097385646) (lf 8560181050895361425440) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3178833))) (node (node (node (lf 7379454317793297612932) (lf 138551552508028) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 132504104607917) (lf 131954818351128) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967070931) (lf 8190984947447971807240) (lf 14967070931) (lf 14967070931)) (node (lf 16846119099) (lf 8781641079862801956934) (lf 16846119099) (lf 16846119099))) (node (node (lf 1270064574955216914) (lf 1026915282369413164) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 35738222026805) (lf 8264979109117012951084) (lf 35738222026805) (lf 35738222026805)) (node (lf 140752589668572) (lf 6493974566855176880140) (lf 140752589668572) (lf 140752589668572)) (lf 141304358969569)) (node (node (lf 123705863954577) (lf 139651400097918) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115691323553) (lf 846775145363636232) (lf 106115691323553) (lf 106115691323553)) (node (lf 136904835670185) (lf 9445453626350655242266) (lf 136904835670185) (lf 136904835670185)) (lf 3424553)) (node (node (lf 7315267629) (lf 837761899331797032) (lf 7315267629) (lf 7315267629)) (node (lf 6376005711) (lf 846775148047990832) (lf 6376005711) (lf 6376005711)) (node (lf 1153054011597586608) (lf 8707863089876363362336) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 3359079))) (node (node (node (lf 148439304617990) (lf 131954482806808) (lf 148439304617990) (lf 148439304617990)) (node (lf 1532083) (lf 6420241649148895789096) (lf 1532083) (lf 1532083)) (node (lf 16980353237) (lf 8117288043145546956808) (lf 16980353237) (lf 16980353237)) (node (lf 139105067049149) (lf 1071984262045827152) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14832607387) (lf 109964250480692) (lf 14832607387) (lf 14832607387)) (node (lf 12685107381) (lf 131954818531374) (lf 12685107381) (lf 12685107381)) (node (lf 7315726437) (lf 8707655913298387664908) (lf 7315726437) (lf 7315726437)) (lf 9482770506747171700928)) (node (node (lf 6778429485) (lf 1026943869671735392) (lf 6778429485) (lf 6778429485)) (node (lf 1728707) (lf 891789696731340812) (lf 1728707) (lf 1728707)) (node (lf 1941613) (lf 990876586591518746) (lf 1941613) (lf 1941613)) (lf 3408183)) (node (node (lf 59927477723149) (lf 810743600102408238) (lf 59927477723149) (lf 59927477723149)) (node (lf 184724396580942) (lf 1153018270221000752) (lf 184724396580942) (lf 184724396580942)) (node (lf 8121131109) (lf 9445624775231123537968) (lf 8121131109) (lf 8121131109)) (lf 3391859)))) (node (node (node (node (lf 1597603) (lf 107212585435160) (lf 1597603) (lf 1597603)) (node (lf 131404458762415) (lf 1026926277821235264) (lf 131404458762415) (lf 131404458762415)) (node (lf 122609976631495) (lf 1153057307581481030) (lf 122609976631495) (lf 122609976631495)) (node (lf 974935) (lf 891816085681651772) (lf 974935) (lf 974935))) (node (node (lf 1745049) (lf 1116979578335592478) (lf 1745049) (lf 1745049)) (node (lf 1515577) (lf 7084387486198430908456) (lf 1515577) (lf 1515577)) (node (lf 9371954918371161129118) (lf 990866690986868744) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 115457138711704186634747966)) (node (node (lf 6375596059) (lf 1144021520219095098) (lf 6375596059) (lf 6375596059)) (node (lf 4228341807) (lf 1117024661869101120) (lf 4228341807) (lf 4228341807)) (node (lf 128108608643271) (lf 1044912086343876620) (lf 128108608643271) (lf 128108608643271)) (lf 3260685)) (node (node (lf 3825541129) (lf 136355549569144) (lf 3825541129) (lf 3825541129)) (node (lf 127556839325832) (lf 1153057303689166860) (lf 127556839325832) (lf 127556839325832)) (node (lf 13503584176538449985582) (lf 8781442900588476366880) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3162439))) (node (node (node (lf 1122313) (lf 116557897359444) (lf 1122313) (lf 1122313)) (node (lf 1369129474381414440) (lf 136355549151352) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 8120967193) (lf 1071984262045827123) (lf 8120967193) (lf 8120967193)) (node (lf 2056315) (lf 8560289152679581302844) (lf 2056315) (lf 2056315))) (node (node (lf 3825475609) (lf 1135014319756378152) (lf 3825475609) (lf 3825475609)) (node (lf 16711622825) (lf 1117024660258488360) (lf 16711622825) (lf 16711622825)) (node (lf 6510321697) (lf 9445795890026731372552) (lf 6510321697) (lf 6510321697)) (lf 70927023841345)) (node (node (lf 53328528793625) (lf 116561655914580) (lf 53328528793625) (lf 53328528793625)) (node (lf 1581121) (lf 1144052859924365436) (lf 1581121) (lf 1581121)) (node (lf 132506789404873) (lf 8781713105571002810380) (lf 132506789404873) (lf 132506789404873)) (lf 3293467)) (node (node (lf 3959808045) (lf 837756401773658142) (lf 3959808045) (lf 3959808045)) (node (lf 1794243) (lf 846775146974248992) (lf 1794243) (lf 1794243)) (node (lf 132507192107185) (lf 990879885126402080) (lf 132507192107185) (lf 132507192107185)) (lf 3293521))) (node (node (node (lf 1269899) (lf 878294296514854936) (lf 1269899) (lf 1269899)) (node (lf 132503030800529) (lf 6862963501421172195358) (lf 132503030800529) (lf 132503030800529)) (node (lf 16846119067) (lf 9445363544462503018504) (lf 16846119067) (lf 16846119067)) (node (lf 70926889492573) (lf 9445795924111591833670) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14698143899) (lf 1135014320024813612) (lf 14698143899) (lf 14698143899)) (node (lf 68723570860085) (lf 8486529189186280128556) (lf 68723570860085) (lf 68723570860085)) (node (lf 140752589652128) (lf 8117288045344570212364) (lf 140752589652128) (lf 140752589652128)) (lf 141304358772929)) (node (node (lf 12953329809) (lf 1026937276360065108) (lf 12953329809) (lf 12953329809)) (node (lf 141300197728433) (lf 990890333439754248) (lf 141300197728433) (lf 141300197728433)) (node (lf 1925227) (lf 8191147086930162090010) (lf 1925227) (lf 1925227)) (lf 3309867)) (node (node (lf 4094009357) (lf 1026913083681701928) (lf 4094009357) (lf 4094009357)) (node (lf 7449731143) (lf 96762392371248) (lf 7449731143) (lf 7449731143)) (node (lf 2007251) (lf 9445777888822361391136) (lf 2007251) (lf 2007251)) (lf 3309929))) (node (node (node (lf 97317584773261) (lf 774706006654812190) (lf 97317584773261) (lf 97317584773261)) (node (lf 1098981675520925874) (lf 900814494748737576) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 69825498701911) (lf 8781370829800298774536) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224653533) (lf 1153052355081388112) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12684894349) (lf 1026927929504596020) (lf 12684894349) (lf 12684894349)) (node (lf 16980091067) (lf 9298185929530488422446) (lf 16980091067) (lf 16980091067)) (node (lf 958565) (lf 846753701128798220) (lf 958565) (lf 958565)) (lf 9482761497348356702400)) (node (node (lf 1368103) (lf 1117015862219309152) (lf 1368103) (lf 1368103)) (node (lf 2654308) (lf 76971183071244) (lf 2654308) (lf 2654308)) (node (lf 13429788191944845590572) (lf 1071941381092147226) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3391803)) (node (node (lf 130304812884109) (lf 1026916382216585262) (lf 130304812884109) (lf 130304812884109)) (node (lf 6107619411) (lf 990895284127760444) (lf 6107619411) (lf 6107619411)) (node (lf 8389566549) (lf 1062946276331094064) (lf 8389566549) (lf 8389566549)) (lf 3375481))))) (node (node (node (node (node (lf 17314234374) (lf 3219847) (lf 17314234374) (lf 17314234374)) (node (lf 129754989961356) (lf 1008905282241953844) (lf 129754989961356) (lf 129754989961356)) (node (lf 8043744303020015894674) (lf 108863664291910) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712114389) (lf 8707854091473201627184) (lf 16712114389) (lf 16712114389))) (node (node (lf 96767761850508) (lf 837756401438113822) (lf 96767761850508) (lf 96767761850508)) (node (lf 1515671) (lf 6862972514117985091624) (lf 1515671) (lf 1515671)) (node (lf 105785658228184424664186958) (lf 8191147077034557440008) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 139104664395965) (lf 8707908158857985982556) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1810621) (lf 864793392365174842) (lf 1810621) (lf 1810621)) (node (lf 16980123837) (lf 8265006135112823734324) (lf 16980123837) (lf 16980123837)) (node (lf 129757943210210) (lf 8781496932788888633356) (lf 129757943210210) (lf 129757943210210)) (lf 3318163)) (node (node (lf 15503532199) (lf 1144037463741677664) (lf 15503532199) (lf 15503532199)) (node (lf 12027736550504854511622) (lf 990890333708189708) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9298240007368016167116) (lf 8781641055673546145818) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3375425))) (node (node (node (lf 1105927) (lf 94567664803884) (lf 1105927) (lf 1105927)) (node (lf 1071961176731410598) (lf 16107765904) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1108007568553853078) (lf 129754385449040) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2039929) (lf 990895278289190972) (lf 2039929) (lf 2039929))) (node (node (lf 5838675991) (lf 878296496611885096) (lf 5838675991) (lf 5838675991)) (node (lf 4362543129) (lf 900825489865179176) (lf 4362543129) (lf 4362543129)) (node (lf 53332690051153) (lf 1152996279988125704) (lf 53332690051153) (lf 53332690051153)) (lf 141304358887647)) (node (node (lf 122606352326807) (lf 1008913531800387648) (lf 122606352326807) (lf 122606352326807)) (node (lf 8523341855) (lf 136355549610104) (lf 8523341855) (lf 8523341855)) (node (lf 9076870068535266394310) (lf 8560280119092047478796) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3244303)) (node (node (lf 128104984289447) (lf 1144050657881211000) (lf 128104984289447) (lf 128104984289447)) (node (lf 876635) (lf 846761396367941658) (lf 876635) (lf 876635)) (node (lf 132507192058031) (lf 8191201133424225517600) (lf 132507192058031) (lf 132507192058031)) (lf 3342663))) (node (node (node (lf 110510650499205) (lf 125357412974692) (lf 110510650499205) (lf 110510650499205)) (node (lf 132503030849705) (lf 1080958478769815576) (lf 132503030849705) (lf 132503030849705)) (node (lf 6241869851) (lf 5682227753418909384712) (lf 6241869851) (lf 6241869851)) (node (lf 17114833147) (lf 1044943972181082182) (lf 17114833147) (lf 17114833147))) (node (node (lf 12416393353) (lf 878304193461829676) (lf 12416393353) (lf 12416393353)) (node (lf 94905178124558541550665754) (lf 900815594528817196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510223393) (lf 693631313797922828) (lf 6510223393) (lf 6510223393)) (lf 70926889590849)) (node (node (lf 1297089473536073758) (lf 125357748936804) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 70922862567457) (lf 693629112828510216) (lf 70922862567457) (lf 70922862567457)) (node (lf 132506789388489) (lf 7305631313796454940698) (lf 132506789388489) (lf 132506789388489)) (lf 3277089)) (node (node (lf 1342130966965370924) (lf 131951999713310) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 8634058124478226382986) (lf 98417028759584) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 132507057856689) (lf 1153009474127659040) (lf 132507057856689) (lf 132507057856689)) (lf 3277149))) (node (node (node (lf 17985536013) (lf 109964250251288) (lf 17985536013) (lf 17985536013)) (node (lf 8855301943827497287824) (lf 900818892124225566) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1567320846489067610) (lf 8117261021547782684680) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 114852675792889672658419772) (lf 1071977664975962192) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12684894363) (lf 1026916381881040942) (lf 12684894363) (lf 12684894363)) (node (lf 68723570810925) (lf 8412553062806469427246) (lf 68723570810925) (lf 68723570810925)) (node (lf 15772442787) (lf 9445453618654073847820) (lf 15772442787) (lf 15772442787)) (lf 141304224686273)) (node (node (lf 123708011454609) (lf 1008923977362178134) (lf 123708011454609) (lf 123708011454609)) (node (lf 7121298999747529801888) (lf 1153019920025387016) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 876643) (lf 846761397710192666) (lf 876643) (lf 876643)) (lf 3309873)) (node (node (lf 7315267629) (lf 837764098355052588) (lf 7315267629) (lf 7315267629)) (node (lf 14966972615) (lf 999897535378866224) (lf 14966972615) (lf 14966972615)) (node (lf 2056371) (lf 8191201142220318539824) (lf 2056371) (lf 2056371)) (lf 3342701)))) (node (node (node (node (lf 1138823) (lf 3539325) (lf 1138823) (lf 1138823)) (node (lf 7449485359) (lf 1135006071808557108) (lf 7449485359) (lf 7449485359)) (node (lf 761941) (lf 990900781685899334) (lf 761941) (lf 761941)) (node (lf 16980549813) (lf 8707863098672456384560) (lf 16980549813) (lf 16980549813))) (node (node (lf 10109185075051814371347) (lf 109964250300446) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1466519) (lf 9297942731852075089960) (lf 1466519) (lf 1466519)) (node (lf 123710025162911) (lf 8117414143935113560072) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445872513900345000124) (lf 9445804943405474496604) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2214846491) (lf 954865384912748602) (lf 2214846491) (lf 2214846491)) (node (lf 16980091053) (lf 1080987067951611956) (lf 16980091053) (lf 16980091053)) (node (lf 1892455) (lf 8191246158425383026700) (lf 1892455) (lf 1892455)) (lf 3178761)) (node (node (lf 8486285992611741450374) (lf 1117018065000661092) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486430125394151096454) (lf 1044933529236733964) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9298226494919463764140) (lf 6936768493214165762080) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3547567))) (node (node (node (lf 319495) (lf 107214464483380) (lf 319495) (lf 319495)) (node (lf 35737416622125) (lf 1117015862554853472) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839167513) (lf 140746079264848) (lf 5839167513) (lf 5839167513)) (node (lf 136905641238713) (lf 1071960072789819452) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10671562903) (lf 954870334661230632) (lf 10671562903) (lf 10671562903)) (node (lf 8120639513) (lf 9298023796645367906344) (lf 8120639513) (lf 8120639513)) (node (lf 8657838175) (lf 8781641045777941495816) (lf 8657838175) (lf 8657838175)) (lf 9445881521099734106334)) (node (node (lf 999887088878043286) (lf 131954483134528) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 17114341567) (lf 1144046261780856928) (lf 17114341567) (lf 17114341567)) (node (lf 1908841) (lf 8560289126291302236172) (lf 1908841) (lf 1908841)) (lf 3391763)) (node (node (lf 128105521160329) (lf 131951597060120) (lf 128105521160329) (lf 128105521160329)) (node (lf 1794253) (lf 84670381948954) (lf 1794253) (lf 1794253)) (node (lf 9372026984762366017710) (lf 891800692518862880) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3260747))) (node (node (node (lf 6198790635083801870468) (lf 136349106659448) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 106114751766697) (lf 9150395792063801491480) (lf 106114751766697) (lf 106114751766697)) (node (lf 14832853203) (lf 7305541231908302716936) (lf 14832853203) (lf 14832853203)) (node (lf 17114816747) (lf 8191345269503022563398) (lf 17114816747) (lf 17114816747))) (node (node (lf 32437673615379) (lf 954870334929666092) (lf 32437673615379) (lf 32437673615379)) (node (lf 1126003273486450842) (lf 9297942734051098345516) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123710025212065) (lf 8707556834106585333772) (lf 123710025212065) (lf 123710025212065)) (lf 141304359002337)) (node (node (lf 10805829777) (lf 136352865214584) (lf 10805829777) (lf 10805829777)) (node (lf 96718788228421268288241696) (lf 720650715156185096) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136905372803273) (lf 8560009910810986151962) (lf 136905372803273) (lf 136905372803273)) (lf 3227941)) (node (node (lf 401453) (lf 774711504548495400) (lf 401453) (lf 401453)) (node (lf 129757137707148) (lf 990879886938439712) (lf 129757137707148) (lf 129757137707148)) (node (lf 1085498367919587504) (lf 8781641058972081029152) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 3277151))) (node (node (node (lf 3154370567) (lf 1008913529116033048) (lf 3154370567) (lf 3154370567)) (node (lf 483379) (lf 963880282023968798) (lf 483379) (lf 483379)) (node (lf 15101305045) (lf 6936696422425988169736) (lf 15101305045) (lf 15101305045)) (node (lf 141304224768189) (lf 1071978764487606352) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 1810587) (lf 837768496066019380) (lf 1810587) (lf 1810587)) (node (lf 106115557187765) (lf 9298023799943902789678) (lf 106115557187765) (lf 106115557187765)) (node (lf 7315693667) (lf 8117360102938608271372) (lf 7315693667) (lf 7315693667)) (lf 141303956119745)) (node (node (lf 3557138473) (lf 1117010368419266646) (lf 3557138473) (lf 3557138473)) (node (lf 9445602264933327044768) (lf 806232303625043980) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16846266603) (lf 8117459189826991996954) (lf 16846266603) (lf 16846266603)) (lf 3424565)) (node (node (lf 4094009357) (lf 1026915282704957484) (lf 4094009357) (lf 4094009357)) (node (lf 184724396580942) (lf 1071953475719815216) (lf 184724396580942) (lf 184724396580942)) (node (lf 9224480056518695862450) (lf 8117459201921619902512) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3309935)))) (node (node (node (node (lf 1335435) (lf 3441023) (lf 1335435) (lf 1335435)) (node (lf 516143) (lf 1026922979286351930) (lf 516143) (lf 516143)) (node (lf 134155184283858) (lf 1062958375723958342) (lf 134155184283858) (lf 134155184283858)) (node (lf 991351) (lf 8781695110963702595632) (lf 991351) (lf 991351))) (node (node (lf 1253523) (lf 1008893187278503966) (lf 1253523) (lf 1253523)) (node (lf 1368215) (lf 8264952085320225423400) (lf 1368215) (lf 1368215)) (node (lf 9371954918371161194702) (lf 891787498379329544) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 2089087) (lf 9445795942803289505896) (lf 2089087) (lf 2089087))) (node (node (lf 6375612447) (lf 1116999922454822970) (lf 6375612447) (lf 6375612447)) (node (lf 4362592303) (lf 1080987068756918336) (lf 4362592303) (lf 4362592303)) (node (lf 108203214755541699262988326) (lf 9445624755439914237964) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3178765)) (node (node (lf 3825606697) (lf 1117019164512288870) (lf 3825606697) (lf 3825606697)) (node (lf 15570903238) (lf 1071955127001006092) (lf 15570903238) (lf 15570903238)) (node (lf 69826438291503) (lf 8191147090228696973344) (lf 69826438291503) (lf 69826438291503)) (lf 3260741))) (node (node (node (lf 13355786375) (lf 107215269789760) (lf 13355786375) (lf 13355786375)) (node (lf 11215908654132681343016) (lf 1117018061578109028) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8120967253) (lf 1071977664975962163) (lf 8120967253) (lf 8120967253)) (node (lf 1153058410315284664) (lf 8707854098070271393852) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1253401) (lf 1026927928699289640) (lf 1253401) (lf 1253401)) (node (lf 12953526441) (lf 9298167911833444024360) (lf 12953526441) (lf 12953526441)) (node (lf 70925010329633) (lf 8781650052977196253192) (lf 70925010329633) (lf 70925010329633)) (lf 2105473)) (node (node (lf 999903581552459926) (lf 1135014321366990912) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819226783) (lf 1117024664419237990) (lf 12819226783) (lf 12819226783)) (node (lf 66527500738601) (lf 8707908114877520871436) (lf 66527500738601) (lf 66527500738601)) (lf 3195163)) (node (node (lf 1044936279962468488) (lf 774706006990356510) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1794255) (lf 1062947928685772826) (lf 1794255) (lf 1794255)) (node (lf 9372022478413690945710) (lf 8707755003485306273824) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3211601))) (node (node (node (lf 7379454317793767399558) (lf 139647641542782) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 132503030833297) (lf 6862945487022662680606) (lf 132503030833297) (lf 132503030833297)) (node (lf 16846151899) (lf 8559919828922833928200) (lf 16846151899) (lf 16846151899)) (node (lf 9372081034554964132026) (lf 9445723866517553774662) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1270064576834289691) (lf 1026927928967725100) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 35738222026797) (lf 8265006130714777223212) (lf 35738222026797) (lf 35738222026797)) (node (lf 123709958095008) (lf 6936696424625011425292) (lf 123709958095008) (lf 123709958095008)) (lf 141304358969537)) (node (node (lf 10805780625) (lf 963886881576763476) (lf 10805780625) (lf 10805780625)) (node (lf 141300197744801) (lf 891787497708085256) (lf 141300197744801) (lf 141300197744801)) (node (lf 9150666052579048063144) (lf 6936768489915630878746) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3162411)) (node (node (lf 499757) (lf 864783497096069160) (lf 499757) (lf 499757)) (node (lf 7449747535) (lf 891809487940640816) (lf 7449747535) (lf 7449747535)) (node (lf 111830139851395718072385586) (lf 8781650066171335786528) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3408231))) (node (node (node (lf 148439304618014) (lf 1116999920173121560) (lf 148439304618014) (lf 148439304618014)) (node (lf 1466531) (lf 6641602578033813061672) (lf 1466531) (lf 1466531)) (node (lf 9298167940976811344076) (lf 8191075019440519381000) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304224719085) (lf 1153049056546455632) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1319053) (lf 954870335466537012) (lf 1319053) (lf 1319053)) (node (lf 139100906021045) (lf 1080987067548958766) (lf 139100906021045) (lf 139100906021045)) (node (lf 860261) (lf 8781442889593360089100) (lf 860261) (lf 860261)) (lf 9482770506747171569856)) (node (node (lf 160532187676712) (lf 1026943873429831776) (lf 160532187676712) (lf 160532187676712)) (node (lf 1859779) (lf 891811141905858572) (lf 1859779) (lf 1859779)) (node (lf 68726792429613) (lf 999883785980477466) (lf 68726792429613) (lf 68726792429613)) (lf 3424567)) (node (node (lf 103915728511117) (lf 864786795630952494) (lf 103915728511117) (lf 103915728511117)) (node (lf 22549364817) (lf 1153057306105086000) (lf 22549364817) (lf 22549364817)) (node (lf 8121131093) (lf 990888681219424304) (lf 8121131093) (lf 8121131093)) (lf 3506547)))) (node (node (node (node (lf 7158066364012550996100) (lf 86871083409438) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 104465417232550) (lf 131954281414720) (lf 104465417232550) (lf 104465417232550)) (node (lf 122609976533143) (lf 120952453726259) (lf 122609976533143) (lf 122609976533143)) (node (lf 2040055) (lf 8117459208518689669180) (lf 2040055) (lf 2040055))) (node (node (lf 14295670937) (lf 1116999920575774750) (lf 14295670937) (lf 14295670937)) (node (lf 4362543157) (lf 900822191330246696) (lf 4362543157) (lf 4362543157)) (node (lf 9371954918370892693662) (lf 999873890375827464) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 115457138711704186634616894)) (node (node (lf 6375596055) (lf 109964250579008) (lf 6375596055) (lf 6375596055)) (node (lf 4228341791) (lf 1135039060378615872) (lf 4228341791) (lf 4228341791)) (node (lf 131407277777095) (lf 1062926485121794060) (lf 131407277777095) (lf 131407277777095)) (lf 3293453)) (node (node (lf 7046766601) (lf 138554572824700) (lf 7046766601) (lf 7046766601)) (node (lf 127556839325832) (lf 720660606197432346) (lf 127556839325832) (lf 127556839325832)) (node (lf 13503584176538181550126) (lf 9445525687243228184608) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3211591))) (node (node (node (lf 145137145552902) (lf 117657408987222) (lf 145137145552902) (lf 145137145552902)) (node (lf 106114751783085) (lf 138554572406908) (lf 106114751783085) (lf 106114751783085)) (node (lf 1794139) (lf 1153049059969204328) (lf 1794139) (lf 1794139)) (node (lf 8523849851) (lf 8707863105269526151228) (lf 8523849851) (lf 8523849851))) (node (node (lf 10330428900450345598984) (lf 878297596391964716) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16711622809) (lf 9298275998224501112872) (lf 16711622809) (lf 16711622809)) (node (lf 70925010313297) (lf 9445804897225986129928) (lf 70925010313297) (lf 70925010313297)) (lf 70927023808609)) (node (node (lf 53330676293663) (lf 117661167542358) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738356162593) (lf 135802974158899) (lf 35738356162593) (lf 35738356162593)) (node (lf 132506789404841) (lf 9445795892225754628108) (lf 132506789404841) (lf 132506789404841)) (lf 3326235)) (node (node (lf 7181033517) (lf 864777999537930270) (lf 7181033517) (lf 7181033517)) (node (lf 1925315) (lf 891800691847618592) (lf 1925315) (lf 1925315)) (node (lf 141303419363561) (lf 999887084515360800) (lf 141303419363561) (lf 141303419363561)) (lf 3342673))) (node (node (node (lf 1155085) (lf 878296495538143256) (lf 1155085) (lf 1155085)) (node (lf 132504104607889) (lf 900814494077648926) (lf 132504104607889) (lf 132504104607889)) (node (lf 9224371956933029675162) (lf 5903651732698609958920) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889492541) (lf 9445804931310846591046) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 120407194820755) (lf 1144021519279570988) (lf 120407194820755) (lf 120407194820755)) (node (lf 68723570860077) (lf 1080989266438029356) (lf 68723570860077) (lf 68723570860077)) (node (lf 6913040483) (lf 8191075021639542636556) (lf 6913040483) (lf 6913040483)) (lf 141304224751857)) (node (node (lf 15100813457) (lf 131955624009812) (lf 15100813457) (lf 15100813457)) (node (lf 141300197728417) (lf 1044933528968298504) (lf 141300197728417) (lf 141300197728417)) (node (lf 7449976939) (lf 8560081968405024210970) (lf 7449976939) (lf 7449976939)) (lf 3326251)) (node (node (lf 7315365933) (lf 131952670801960) (lf 7315365933) (lf 7315365933)) (node (lf 647239) (lf 98418102501424) (lf 647239) (lf 647239)) (node (lf 2007219) (lf 8781713116566119088160) (lf 2007219) (lf 2007219)) (lf 3178861))) (node (node (node (lf 97317584773257) (lf 878296495940796446) (lf 97317584773257) (lf 97317584773257)) (node (lf 93696104730989123072213014) (lf 8264916056523206393896) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 53332690001951) (lf 9445453616455050592264) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224653501) (lf 8560289170271767347292) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14832377997) (lf 131954483036212) (lf 14832377997) (lf 14832377997)) (node (lf 12953559221) (lf 1135039059170656302) (lf 12953559221) (lf 12953559221)) (node (lf 130307766132963) (lf 8117414146134136815628) (lf 130307766132963) (lf 130307766132963)) (lf 3162371)) (node (node (lf 3154452519) (lf 1117015865977405536) (lf 3154452519) (lf 3154452519)) (node (lf 21744091220) (lf 98415686582284) (lf 21744091220) (lf 21744091220)) (node (lf 139104396091621) (lf 1153006175592775706) (lf 139104396091621) (lf 139104396091621)) (lf 3440955)) (node (node (lf 103365905588364) (lf 131953073455150) (lf 103365905588364) (lf 103365905588364)) (node (lf 6107586579) (lf 1044938479656304700) (lf 6107586579) (lf 6107586579)) (node (lf 8389566517) (lf 1071953475720052784) (lf 8389566517) (lf 8389566517)) (lf 3408249))))) (node (node (node (node (node (lf 1106053) (lf 3391869) (lf 1106053) (lf 1106053)) (node (lf 1062952877965025420) (lf 1026919680751468596) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1744981) (lf 108859637760070) (lf 1744981) (lf 1744981)) (node (lf 16712114357) (lf 8781641067768174051376) (lf 16712114357) (lf 16712114357))) (node (node (lf 96767761850504) (lf 878304192522305566) (lf 96767761850504) (lf 96767761850504)) (node (lf 2023609) (lf 8412499016312405999656) (lf 2023609) (lf 2023609)) (node (lf 105784551419033653416149022) (lf 8707655911099364409352) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139104127525053) (lf 8781695135152958406748) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14832607373) (lf 878307492936286266) (lf 14832607373) (lf 14832607373)) (node (lf 12685058221) (lf 1080969475765305396) (lf 12685058221) (lf 12685058221)) (node (lf 134155989721314) (lf 9445579719443640451084) (lf 134155989721314) (lf 134155989721314)) (lf 3326211)) (node (node (lf 15503515811) (lf 131956697292900) (lf 15503515811) (lf 15503515811)) (node (lf 127008023060679) (lf 990868891822161932) (lf 127008023060679) (lf 127008023060679)) (node (lf 9298240007368016167084) (lf 8560289133987883630618) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3408193))) (node (node (node (lf 73735) (lf 107213927612460) (lf 73735) (lf 73735)) (node (lf 130854635823270) (lf 131955623592020) (lf 130854635823270) (lf 130854635823270)) (node (lf 9076798001593970114710) (lf 130849266335795) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8658034793) (lf 999902477678149692) (lf 8658034793) (lf 8658034793))) (node (node (lf 5838659603) (lf 878300894658461736) (lf 5838659603) (lf 5838659603)) (node (lf 8120705081) (lf 7822284270745919422504) (lf 8120705081) (lf 8120705081)) (node (lf 70925010329693) (lf 8191345235418162102280) (lf 70925010329693) (lf 70925010329693)) (lf 141304358756543)) (node (node (lf 122608365609119) (lf 1026926277485690944) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953575611) (lf 9150621006130030886998) (lf 12953575611) (lf 12953575611)) (node (lf 9076870068535266394278) (lf 8707854071681992327180) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260687)) (node (node (lf 101716705222793) (lf 1144052856904466556) (lf 101716705222793) (lf 101716705222793)) (node (lf 181426532859982) (lf 891797393312735258) (lf 181426532859982) (lf 181426532859982)) (node (lf 140203907735759) (lf 8707709967489032486944) (lf 140203907735759) (lf 140203907735759)) (lf 3162443))) (node (node (node (lf 110511187435657) (lf 126453502009446) (lf 110511187435657) (lf 110511187435657)) (node (lf 106114751783057) (lf 7084360455804573614104) (lf 106114751783057) (lf 106114751783057)) (node (lf 6376087579) (lf 5903588682303826657288) (lf 6376087579) (lf 6376087579)) (node (lf 16980599019) (lf 1062958370958999622) (lf 16980599019) (lf 16980599019))) (node (node (lf 101715631349897) (lf 864785695783780396) (lf 101715631349897) (lf 101715631349897)) (node (lf 855787295844221082) (lf 8412499018511429255212) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8657838113) (lf 8117261023746805940236) (lf 8657838113) (lf 8657838113)) (lf 70926889394241)) (node (node (lf 10625756967207516225560) (lf 126457260564582) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 70922862469153) (lf 806229004821676040) (lf 70922862469153) (lf 70922862469153)) (node (lf 132506789388457) (lf 720660608143589402) (lf 132506789388457) (lf 132506789388457)) (lf 3326241)) (node (node (lf 163834346553388) (lf 1116979578671136798) (lf 163834346553388) (lf 163834346553388)) (node (lf 15906611405) (lf 87968916832288) (lf 15906611405) (lf 15906611405)) (node (lf 141303419347121) (lf 8191345248612301635616) (lf 141303419347121) (lf 141303419347121)) (lf 3293533))) (node (node (node (lf 95117487743109) (lf 954870333587488792) (lf 95117487743109) (lf 95117487743109)) (node (lf 8855301943827363070096) (lf 7084387480700872769566) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1567320846287716436) (lf 8559982879317617229832) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 114852675792889672658288700) (lf 1153042459476590672) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14832378011) (lf 131954482987054) (lf 14832378011) (lf 14832378011)) (node (lf 11658630518499585720364) (lf 9150422825756193669166) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 8634112179769926238370) (lf 6936768482219049484300) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304224555201)) (node (node (lf 8265006124671624741008) (lf 1026938372113596502) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9445602264933595545776) (lf 1153057303420731400) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1007723) (lf 8191201130125690634266) (lf 1007723) (lf 1007723)) (lf 3326257)) (node (node (lf 33538393350157) (lf 864785696119324716) (lf 33538393350157) (lf 33538393350157)) (node (lf 16040714439) (lf 1044931877552939056) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 8707709976285125509168) (lf 1859795) (lf 1859795)) (lf 3162479)))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (node (lf 3288719399) (lf 1144013271063314484) (lf 3288719399) (lf 3288719399)) (node (lf 7852499029) (lf 999907975236206643) (lf 7852499029) (lf 7852499029)) (node (lf 16443547861) (lf 8781650074967428808752) (lf 16443547861) (lf 16443547861))) (node (node (lf 1237139) (lf 954849991749959710) (lf 1237139) (lf 1237139)) (node (lf 1564839) (lf 9371729708147047514152) (lf 1564839) (lf 1564839)) (node (lf 140202833862815) (lf 8191201120230085984264) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445872513899808129212) (lf 8707908159957497610334) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 52229017165851) (lf 1008908580441292858) (lf 52229017165851) (lf 52229017165851)) (node (lf 9298023808194401697964) (lf 1117024661063794740) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 61029942616135) (lf 8560181039900245147660) (lf 61029942616135) (lf 61029942616135)) (lf 3211529)) (node (node (lf 1384489) (lf 1135032459752079460) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 1044912087350706188) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9298240007367613317292) (lf 7305703374689027883040) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3178821))) (node (node (node (lf 581639) (lf 102264246198330) (lf 581639) (lf 581639)) (node (lf 35737416622121) (lf 1135030261064368224) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120967255) (lf 140754065293392) (lf 8120967255) (lf 8120967255)) (node (lf 141303956185273) (lf 1153024867290447932) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14429659287) (lf 963877533915988008) (lf 14429659287) (lf 14429659287)) (node (lf 12953526453) (lf 1026930677478359080) (lf 12953526453) (lf 12953526453)) (node (lf 6510338081) (lf 9445723832432693313544) (lf 6510338081) (lf 6510338081)) (lf 9445881521099734106302)) (node (node (lf 8191210140627843104918) (lf 1116998270033264704) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325103) (lf 1080990369707769956) (lf 12819325103) (lf 12819325103)) (node (lf 66527500755045) (lf 8707863078881247084556) (lf 66527500755045) (lf 66527500755045)) (lf 3490067)) (node (node (lf 828759099802173576) (lf 1116976280136253464) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1925325) (lf 990876586591281178) (lf 1925325) (lf 1925325)) (node (lf 8855513644349823500462) (lf 8117459193125526880288) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3293515))) (node (node (node (lf 7379382255801213173892) (lf 136352529252472) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 132503030833321) (lf 7084387477402337886232) (lf 132503030833321) (lf 132503030833321)) (node (lf 16846135515) (lf 630578719991365640) (lf 16846135515) (lf 16846135515)) (node (lf 17114816731) (lf 8560280150977884684358) (lf 17114816731) (lf 17114816731))) (node (node (lf 50031738707987) (lf 963877534184423468) (lf 50031738707987) (lf 50031738707987)) (node (lf 1126004372998078618) (lf 9371729710346070769708) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 141302345490593) (lf 8781343810401557757964) (lf 141302345490593) (lf 141302345490593)) (lf 141304359002305)) (node (node (lf 12953329823) (lf 138551888011388) (lf 12953329823) (lf 12953329823)) (node (lf 96718788228421268019740704) (lf 792708304630841352) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 136905372803241) (lf 8707583863400931000346) (lf 136905372803241) (lf 136905372803241)) (lf 3309861)) (node (node (lf 4094042157) (lf 783718703803252776) (lf 4094042157) (lf 4094042157)) (node (lf 1695823) (lf 1071944679626792992) (lf 1695823) (lf 1695823)) (node (lf 1153054011731837104) (lf 9445723845626832846880) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3318163))) (node (node (node (lf 148437157003270) (lf 1026904287253135384) (lf 148437157003270) (lf 148437157003270)) (node (lf 417811) (lf 1008916278297755678) (lf 417811) (lf 417811)) (node (lf 139103322218701) (lf 7305631303900850290696) (lf 139103322218701) (lf 139103322218701)) (node (lf 139105067180253) (lf 1153043558988234832) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12684845197) (lf 878304193998700596) (lf 12684845197) (lf 12684845197)) (node (lf 12953559227) (lf 9371810776238875213870) (lf 12953559227) (lf 12953559227)) (node (lf 827491) (lf 8191147079233580695564) (lf 827491) (lf 827491)) (lf 141303419248833)) (node (node (lf 6778363945) (lf 1135024766928781398) (lf 6778363945) (lf 6778363945)) (node (lf 9445602263833815416992) (lf 806241099718197260) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16040943843) (lf 8560181047596826542106) (lf 16040943843) (lf 16040943843)) (lf 3522869)) (node (node (lf 7315365933) (lf 131952939237420) (lf 7315365933) (lf 7315365933)) (node (lf 22549241934) (lf 1153018270220443696) (lf 22549241934) (lf 22549241934)) (node (lf 2007157) (lf 8191246178216592326704) (lf 2007157) (lf 2007157)) (lf 3342703)))) (node (node (node (node (lf 1597579) (lf 3539327) (lf 1597579) (lf 1597579)) (node (lf 909359) (lf 109964048859200) (lf 909359) (lf 909359)) (node (lf 1761367) (lf 1153030364848504883) (lf 1761367) (lf 1761367)) (node (lf 1040503) (lf 9445795912016963928112) (lf 1040503) (lf 1040503))) (node (node (lf 1253509) (lf 1026907585788018718) (lf 1253509) (lf 1253509)) (node (lf 2023575) (lf 9150395800859894513704) (lf 2023575) (lf 2023575)) (node (lf 8265145767599913156766) (lf 8117459179931387346952) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70927023726687)) (node (node (lf 2080595991) (lf 1135009370007896122) (lf 2080595991) (lf 2080595991)) (node (lf 4362592287) (lf 9371954901322555981888) (lf 4362592287) (lf 4362592287)) (node (lf 108203214782563847118569510) (lf 990868890010124300) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3195149)) (node (node (lf 3288670217) (lf 1135033563021803622) (lf 3288670217) (lf 3288670217)) (node (lf 13490503816) (lf 1071933685114978316) (lf 13490503816) (lf 13490503816)) (node (lf 13503584176538450182222) (lf 8560081971703559094304) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3293509))) (node (node (node (lf 13355901063) (lf 13422952587) (lf 13355901063) (lf 13355901063)) (node (lf 1369121227842879528) (lf 1135032460087623780) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 6510256153) (lf 1153042459476590643) (lf 6510256153) (lf 6510256153)) (node (lf 1121531563521933496) (lf 8781641074365243818044) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2214797335) (lf 131954482937896) (lf 2214797335) (lf 2214797335)) (node (lf 12953526425) (lf 1080989266169593896) (lf 12953526425) (lf 12953526425)) (node (lf 6510321745) (lf 9445732839631948070920) (lf 6510321745) (lf 6510321745)) (lf 70927023841401)) (node (node (lf 1318945) (lf 1144019867797536832) (lf 1318945) (lf 1318945)) (node (lf 17114325167) (lf 1135043461646352504) (lf 17114325167) (lf 17114325167)) (node (lf 1621361843598295080) (lf 8781695091172493295628) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3244315)) (node (node (lf 8560118009301034123400) (lf 783713206245113886) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1925327) (lf 1071941381091909658) (lf 1925327) (lf 1925327)) (node (lf 132507192107241) (lf 8781541979780278698016) (lf 132507192107241) (lf 132507192107241)) (lf 3244369))) (node (node (node (lf 7379454317793767399556) (lf 139651064135806) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 106114751733905) (lf 9297915704756752678942) (lf 106114751733905) (lf 106114751733905)) (node (lf 14967070875) (lf 8707493781512778776584) (lf 14967070875) (lf 14967070875)) (node (lf 2072701) (lf 8707863110767084290118) (lf 2072701) (lf 2072701))) (node (node (lf 1270064576834265106) (lf 131954482970668) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 68723839311931) (lf 131954818514988) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564941984) (lf 7305631306099873546252) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304358904033)) (node (node (lf 12953329817) (lf 1008922877850550356) (lf 12953329817) (lf 12953329817)) (node (lf 141300197728441) (lf 98415418146824) (lf 141300197728441) (lf 141300197728441)) (node (lf 8855486620552901755048) (lf 7305703371390492999706) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3195179)) (node (node (lf 368653) (lf 109962438246440) (lf 368653) (lf 368653)) (node (lf 663631) (lf 891811144321777712) (lf 663631) (lf 663631)) (node (lf 2056437) (lf 9445732852826087604256) (lf 2056437) (lf 2056437)) (lf 3457383))) (node (node (node (lf 88520417976457) (lf 1134990678310223896) (lf 88520417976457) (lf 88520417976457)) (node (lf 1466515) (lf 6862963506918730334248) (lf 1466515) (lf 1466515)) (node (lf 1826911) (lf 8560009900915381501960) (lf 1826911) (lf 1826911)) (node (lf 141304224719069) (lf 1071986461069115472) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1548449) (lf 1008913530995081268) (lf 1548449) (lf 1548449)) (node (lf 12685107373) (lf 9150593962542034059310) (lf 12685107373) (lf 12685107373)) (node (lf 7852630117) (lf 9445525676248111906828) (lf 7852630117) (lf 7852630117)) (lf 9482770506746634698944)) (node (node (lf 160535408902184) (lf 131956428857440) (lf 160535408902184) (lf 160535408902184)) (node (lf 21744091220) (lf 891789700019830796) (lf 21744091220) (lf 21744091220)) (node (lf 1639370194860933164) (lf 1044919782925271066) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3473719)) (node (node (lf 130304812916909) (lf 109962840899630) (lf 130304812916909) (lf 130304812916909)) (node (lf 5839167571) (lf 891816092325429308) (lf 5839167571) (lf 5839167571)) (node (lf 8121131061) (lf 999895880608383024) (lf 8121131061) (lf 8121131061)) (lf 3539315)))) (node (node (node (node (lf 9463472261) (lf 107212988088350) (lf 9463472261) (lf 9463472261)) (node (lf 1071961176731410598) (lf 1135012668878323776) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1108007568553951430) (lf 120958292295760) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2089207) (lf 8191246184813662093372) (lf 2089207) (lf 2089207))) (node (node (lf 1745077) (lf 1134993976845107230) (lf 1745077) (lf 1745077)) (node (lf 3825639449) (lf 8264979106917989695528) (lf 3825639449) (lf 3825639449)) (node (lf 9371950412022486253726) (lf 1044909887320621064) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 115457138711701987074490430)) (node (node (lf 6375858207) (lf 954870336271843392) (lf 6375858207) (lf 6375858207)) (node (lf 8523341883) (lf 1144046259633373248) (lf 8523341883) (lf 8523341883)) (node (lf 128108608413863) (lf 1071933684510752780) (lf 128108608413863) (lf 128108608413863)) (lf 3326221)) (node (node (lf 57727649128457) (lf 139654084452478) (lf 57727649128457) (lf 57727649128457)) (node (lf 15570903176) (lf 720660610760835098) (lf 15570903176) (lf 15570903176)) (node (lf 140203907735787) (lf 7305757417884556427296) (lf 140203907735787) (lf 140203907735787)) (lf 3227975))) (node (node (node (lf 145138219294726) (lf 123154967126112) (lf 145138219294726) (lf 145138219294726)) (node (lf 97318524526737) (lf 139654084034686) (lf 97318524526737) (lf 97318524526737)) (node (lf 6376104027) (lf 1153057309863182440) (lf 6376104027) (lf 6376104027)) (node (lf 8389615675) (lf 8781650081564498575420) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268893321) (lf 810742500255236140) (lf 10268893321) (lf 10268893321)) (node (lf 1531963) (lf 9372080988917983051816) (lf 1531963) (lf 1531963)) (node (lf 53332555735073) (lf 5903651734897633214476) (lf 53332555735073) (lf 53332555735073)) (lf 70927023808577)) (node (node (lf 53330676293657) (lf 123158725222496) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738222010417) (lf 12013461584) (lf 35738222010417) (lf 35738222010417)) (node (lf 136904835915977) (lf 9445804899425009385484) (lf 136904835915977) (lf 136904835915977)) (lf 3440927)) (node (node (lf 7181131821) (lf 109961767157790) (lf 7181131821) (lf 7181131821)) (node (lf 1925339) (lf 891811143248035872) (lf 1925339) (lf 1925339)) (node (lf 132507192074417) (lf 1044923081460154400) (lf 132507192074417) (lf 132507192074417)) (lf 3178845))) (node (node (node (lf 2195469) (lf 878300893584719896) (lf 2195469) (lf 2195469)) (node (lf 8855301943827497320616) (lf 8264916051025648255006) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1810525) (lf 6493947543058389352456) (lf 1810525) (lf 1810525)) (node (lf 70926889361469) (lf 999920069864292432) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 8043618172539877081226) (lf 837765197531136046) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738221977645) (lf 9150611975841031946284) (lf 35738221977645) (lf 35738221977645)) (node (lf 7181492323) (lf 8560009903114404757516) (lf 7181492323) (lf 7181492323)) (lf 141304224751841)) (node (node (lf 15101075617) (lf 1117009268907638868) (lf 15101075617) (lf 15101075617)) (node (lf 106115288670369) (lf 1112516660436992008) (lf 106115288670369) (lf 106115288670369)) (node (lf 893035) (lf 8707655920994969059354) (lf 893035) (lf 893035)) (lf 3178801)) (node (node (lf 7315234829) (lf 1134999474738790440) (lf 7315234829) (lf 7315234829)) (node (lf 7449862223) (lf 990888681219186736) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 9445795903220870905888) (lf 2023603) (lf 2023603)) (lf 3195245))) (node (node (node (lf 792721505079361672) (lf 783713205909569566) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1515699) (lf 8412490009113151242280) (lf 1515699) (lf 1515699)) (node (lf 69825498701855) (lf 7305703361494888349704) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224522429) (lf 8707863122861712195676) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14832607393) (lf 1116999922052169780) (lf 14832607393) (lf 14832607393)) (node (lf 139101174472885) (lf 1144046258425413678) (lf 139101174472885) (lf 139101174472885)) (node (lf 134706081112293) (lf 8191201122429109239820) (lf 134706081112293) (lf 134706081112293)) (lf 3195139)) (node (node (lf 6912548903) (lf 1135030260728823904) (lf 6912548903) (lf 6912548903)) (node (lf 1630279) (lf 76973800554508) (lf 1630279) (lf 1630279)) (node (lf 132507057823917) (lf 8191345245313766752282) (lf 132507057823917) (lf 132507057823917)) (lf 3522875)) (node (node (lf 129754989985965) (lf 1135002773273673774) (lf 129754989985965) (lf 129754989985965)) (node (lf 14430150867) (lf 1062952878165819452) (lf 14430150867) (lf 14430150867)) (node (lf 7852433461) (lf 1153018270220681264) (lf 7852433461) (lf 7852433461)) (lf 3424633))))) (node (node (node (node (node (lf 1138821) (lf 3416479) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 131953476108340) (lf 1433647) (lf 1433647)) (node (lf 696403) (lf 135802974240838) (lf 696403) (lf 696403)) (node (lf 16980549861) (lf 9445723854422925869104) (lf 16980549861) (lf 16980549861))) (node (node (lf 792721505079361672) (lf 864777999202385950) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1564851) (lf 8486285992607378423848) (lf 1564851) (lf 1564851)) (node (lf 105785658228184424664121374) (lf 8781442887394336833544) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445872513900345131228) (lf 9445777921807710224476) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 990895282853200012) (lf 109963646165050) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 139100905971885) (lf 954873084245606452) (lf 139100905971885) (lf 139100905971885)) (node (lf 134156258156770) (lf 891789697402585100) (lf 134156258156770) (lf 134156258156770)) (lf 3547567)) (node (node (lf 11745419399) (lf 131956697751652) (lf 11745419399) (lf 11745419399)) (node (lf 127007083520135) (lf 999897532962947084) (lf 127007083520135) (lf 127007083520135)) (node (lf 8855504637150434525356) (lf 8781650062872800903194) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3440961))) (node (node (node (lf 4764803079) (lf 95667176431662) (lf 4764803079) (lf 4764803079)) (node (lf 1450033) (lf 131955757809750) (lf 1450033) (lf 1450033)) (node (lf 6510272597) (lf 130853897093200) (lf 6510272597) (lf 6510272597)) (node (lf 113643749955258445950943288) (lf 1044938474622943292) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5838725143) (lf 878307491728326696) (lf 5838725143) (lf 5838725143)) (node (lf 3825541145) (lf 8265006128515753967656) (lf 3825541145) (lf 3825541145)) (node (lf 53332690051105) (lf 8560280116893024223240) (lf 53332690051105) (lf 53332690051105)) (lf 140204578824415)) (node (node (lf 122608365592731) (lf 1035935129564659776) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953575599) (lf 1117024664016584800) (lf 12953575599) (lf 12953575599)) (node (lf 9076843046387410583718) (lf 8781641047976964751372) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3293455)) (node (node (lf 128105521225897) (lf 810731505474502680) (lf 128105521225897) (lf 128105521225897)) (node (lf 1695949) (lf 84667764465690) (lf 1695949) (lf 1695949)) (node (lf 140203907735727) (lf 8781496943784004911136) (lf 140203907735727) (lf 140203907735727)) (lf 3195211))) (node (node (node (lf 110512261177481) (lf 16107307147) (lf 110512261177481) (lf 110512261177481)) (node (lf 132504104607919) (lf 900818891721572376) (lf 132504104607919) (lf 132504104607919)) (node (lf 8255135771) (lf 6493884492663606050824) (lf 8255135771) (lf 8255135771)) (node (lf 16980599003) (lf 1071965570347958342) (lf 16980599003) (lf 16980599003))) (node (node (lf 828750302635278472) (lf 878307491996762156) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1126004373065261234) (lf 1080959579623637036) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 70925010214945) (lf 8191048000041778364428) (lf 70925010214945) (lf 70925010214945)) (lf 70926620958785)) (node (node (lf 1297089473536073752) (lf 16107765899) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 96716463925156082222497824) (lf 720650710592782344) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 136904835899593) (lf 8117288053041151606810) (lf 136904835899593) (lf 136904835899593)) (lf 3178789)) (node (node (lf 163834346553390) (lf 1134993977180651550) (lf 163834346553390) (lf 163834346553390)) (node (lf 14832738445) (lf 990879885126164512) (lf 14832738445) (lf 14832738445)) (node (lf 141303419314353) (lf 8560280130087163756576) (lf 141303419314353) (lf 141303419314353)) (lf 3342685))) (node (node (node (lf 11611021453) (lf 963877532842246168) (lf 11611021453) (lf 11611021453)) (node (lf 1466419) (lf 900822190659158046) (lf 1466419) (lf 1466419)) (node (lf 1567320846489067604) (lf 8781343808202534502408) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 141304224768237) (lf 1044957166320730192) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1269901) (lf 1116999921649516590) (lf 1269901) (lf 1269901)) (node (lf 11658900736126696767532) (lf 9297996778346138517550) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1876069) (lf 7305703363693911605260) (lf 1876069) (lf 1876069)) (lf 141303956250849)) (node (node (lf 15235080355) (lf 1026938375871692886) (lf 15235080355) (lf 15235080355)) (node (lf 9445602264933595545760) (lf 806229005090111500) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040960235) (lf 9445579727140221845530) (lf 16040960235) (lf 16040960235)) (lf 3375413)) (node (node (lf 59927477755949) (lf 109962706681900) (lf 59927477755949) (lf 59927477755949)) (node (lf 16040845519) (lf 1044933531652653104) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 9445579739234849751088) (lf 1859763) (lf 1859763)) (lf 3211631)))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (node (lf 7449485359) (lf 864793392700719162) (lf 7449485359) (lf 7449485359)) (node (lf 14832804051) (lf 1044943972181000243) (lf 14832804051) (lf 14832804051)) (node (lf 16443547829) (lf 9445732861622180626480) (lf 16443547829) (lf 16443547829))) (node (node (lf 1269907) (lf 963857191004717086) (lf 1269907) (lf 1269907)) (node (lf 1564823) (lf 6862999535715749363752) (lf 1564823) (lf 1564823)) (node (lf 140202699612375) (lf 8560136001704948105224) (lf 140202699612375) (lf 140202699612375)) (node (lf 9335178535360133824700) (lf 8781713150650979549278) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 2214846487) (lf 1026922978950807610) (lf 2214846487) (lf 2214846487)) (node (lf 1564735) (lf 8265006138411358617658) (lf 1564735) (lf 1564735)) (node (lf 61029808365639) (lf 8707754992490189996044) (lf 61029808365639) (lf 61029808365639)) (lf 3227913)) (node (node (lf 3288670247) (lf 1135032463510175844) (lf 3288670247) (lf 3288670247)) (node (lf 8486466157489704943750) (lf 1062947927746248716) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 792721500716531744) (lf 1957999) (lf 1957999)) (lf 3195205))) (node (node (node (lf 10134560903) (lf 107214867136570) (lf 10134560903) (lf 10134560903)) (node (lf 35737416605737) (lf 1144037460319125600) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510272537) (lf 999920075568562268) (lf 6510272537) (lf 6510272537)) (node (lf 1153058410315284712) (lf 8191345264005464424508) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14429708439) (lf 1008913530189774888) (lf 14429708439) (lf 14429708439)) (node (lf 12416622761) (lf 131954818482216) (lf 12416622761) (lf 12416622761)) (node (lf 70925010329681) (lf 8560289124092278980616) (lf 70925010329681) (lf 70925010329681)) (lf 9445881521099733975230)) (node (node (lf 999903581619609754) (lf 1116999922857476160) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 12819325087) (lf 1117024664285020260) (lf 12819325087) (lf 12819325087)) (node (lf 57731273498665) (lf 8781650055176219508748) (lf 57731273498665) (lf 57731273498665)) (lf 3408153)) (node (node (lf 1044936280432255142) (lf 1134990678645768216) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1679499) (lf 990890334647713818) (lf 1679499) (lf 1679499)) (node (lf 9372026984762365821102) (lf 8191246169420499304480) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3342667))) (node (node (node (lf 7379454313395251101828) (lf 138548129915004) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 106114751766673) (lf 9298023787849274884120) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832853147) (lf 8117197971152999383048) (lf 14832853147) (lf 14832853147)) (node (lf 17114816699) (lf 8707854103567829532742) (lf 17114816699) (lf 17114816699))) (node (node (lf 1270046982769172498) (lf 1008913530458210348) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 1548349) (lf 8264952087519248678956) (lf 1548349) (lf 1548349)) (node (lf 141302345474209) (lf 9445426597056309575692) (lf 141302345474209) (lf 141302345474209)) (lf 141304358969585)) (node (node (lf 15100813471) (lf 138551888470140) (lf 15100813471) (lf 15100813471)) (node (lf 106115691421857) (lf 806241099449761800) (lf 106115691421857) (lf 106115691421857)) (node (lf 132506789159081) (lf 8781370839695903424538) (lf 132506789159081) (lf 132506789159081)) (lf 3326245)) (node (node (lf 3288702989) (lf 810740301567524904) (lf 3288702989) (lf 3288702989)) (node (lf 5436465223) (lf 1071944680231256096) (lf 5436465223) (lf 5436465223)) (node (lf 1153054011731804336) (lf 8560289137286418513952) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 3514795))) (node (node (node (lf 148439304486918) (lf 1026927927625547800) (lf 148439304486918) (lf 148439304486918)) (node (lf 1482931) (lf 9371954882630858309662) (lf 1482931) (lf 1482931)) (node (lf 16980386013) (lf 720650712538939400) (lf 16980386013) (lf 16980386013)) (node (lf 139105067180221) (lf 1062977062656868432) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14832328845) (lf 878307492533633076) (lf 14832328845) (lf 14832328845)) (node (lf 139101174472891) (lf 1008916279371497518) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315726437) (lf 8560081960708442816524) (lf 7315726437) (lf 7315726437)) (lf 9482770506747171700960)) (node (node (lf 6778429481) (lf 1144031966183538774) (lf 6778429481) (lf 6778429481)) (node (lf 1630403) (lf 846775145632071692) (lf 1630403) (lf 1630403)) (node (lf 16846282987) (lf 8781541976481743814682) (lf 16846282987) (lf 16846282987)) (lf 3359031)) (node (node (lf 7315234829) (lf 1135001673762045996) (lf 7315234829) (lf 7315234829)) (node (lf 184724396580942) (lf 1153019922709741616) (lf 184724396580942) (lf 184724396580942)) (node (lf 8389599349) (lf 8560181059691454447664) (lf 8389599349) (lf 8389599349)) (lf 3482023)))) (node (node (node (node (lf 1597587) (lf 83572548526104) (lf 1597587) (lf 1597587)) (node (lf 131403519221927) (lf 1008911879311720512) (lf 131403519221927) (lf 131403519221927)) (node (lf 6376054855) (lf 1153030368271532102) (lf 6376054855) (lf 6376054855)) (node (lf 974951) (lf 9445804919216218685488) (lf 974951) (lf 974951))) (node (node (lf 1482905) (lf 131954482855966) (lf 1482905) (lf 1482905)) (node (lf 9076653869361316282518) (lf 9297969753449839362088) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9371954918371161194654) (lf 9445624753240890982408) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 115457138711704186634747998)) (node (node (lf 4228112411) (lf 1135014320964337722) (lf 4228112411) (lf 4228112411)) (node (lf 8523358271) (lf 1080989267780206656) (lf 8523358271) (lf 8523358271)) (node (lf 131407277777123) (lf 999876089399083020) (lf 131407277777123) (lf 131407277777123)) (lf 3244301)) (node (node (lf 7046832169) (lf 136355549110392) (lf 7046832169) (lf 7046832169)) (node (lf 127556839325832) (lf 1153019920293822476) (lf 127556839325832) (lf 127556839325832)) (node (lf 13503516619794991923246) (lf 8707655924293503942688) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3342661))) (node (node (node (lf 13356032135) (lf 13423370384) (lf 13356032135) (lf 13356032135)) (node (lf 1369129474381430828) (lf 131956831551590) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 8120868889) (lf 1062971569863491678) (lf 8120868889) (lf 8120868889)) (node (lf 1153058410315186360) (lf 9445723861019995635772) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2214797321) (lf 1116999921246863400) (lf 2214797321) (lf 2214797321)) (node (lf 16711688377) (lf 1080990365681238056) (lf 16711688377) (lf 16711688377)) (node (lf 8657838173) (lf 9445777875628221857800) (lf 8657838173) (lf 8657838173)) (lf 70927023841377)) (node (node (lf 35736342749209) (lf 1144021520621748288) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114325151) (lf 1144050660901109880) (lf 17114325151) (lf 17114325151)) (node (lf 136904835916005) (lf 9445777877827245113356) (lf 136904835916005) (lf 136904835916005)) (lf 3277083)) (node (node (lf 1044936280432255112) (lf 810734804009386014) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1695883) (lf 806241101060374560) (lf 1695883) (lf 1695883)) (node (lf 141303419363565) (lf 9445624766435030515744) (lf 141303419363565) (lf 141303419363565)) (lf 3260753))) (node (node (node (lf 1155211) (lf 711652313336627224) (lf 1155211) (lf 1155211)) (node (lf 132504104607913) (lf 6420241643651337650206) (lf 132504104607913) (lf 132504104607913)) (node (lf 14698569883) (lf 8781280757807751200776) (lf 14698569883) (lf 14698569883)) (node (lf 68727732019261) (lf 8781650087062056714310) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12550660251) (lf 1116999921515298860) (lf 12550660251) (lf 12550660251)) (node (lf 33539064504365) (lf 1080987067414741036) (lf 33539064504365) (lf 33539064504365)) (node (lf 140752589668512) (lf 720652911562194956) (lf 140752589668512) (lf 140752589668512)) (lf 141304358904001)) (node (node (lf 15100813465) (lf 1026937272601968724) (lf 15100813465) (lf 15100813465)) (node (lf 106115557105825) (lf 990866690986631176) (lf 106115557105825) (lf 106115557105825)) (node (lf 9150666052578913616040) (lf 792718202181648410) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3244331)) (node (node (lf 892973) (lf 1008898685172187176) (lf 892973) (lf 892973)) (node (lf 6375989319) (lf 891809491229130800) (lf 6375989319) (lf 6375989319)) (node (lf 2007267) (lf 8707908125872637149216) (lf 2007267) (lf 2007267)) (lf 3539303))) (node (node (node (lf 97316510998665) (lf 1135014318682636312) (lf 97316510998665) (lf 97316510998665)) (node (lf 11363716799950966136882) (lf 7084324435803647606824) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 53332690034719) (lf 8707583853505326350344) (lf 53332690034719) (lf 53332690034719)) (node (lf 141304224719037) (lf 1153051255569743952) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1810593) (lf 1026919680415924276) (lf 1810593) (lf 1810593)) (node (lf 139100906021037) (lf 8486529190285791756334) (lf 139100906021037) (lf 139100906021037)) (node (lf 893029) (lf 7305757406889440149516) (lf 893029) (lf 893029)) (lf 9482770504547611443392)) (node (node (lf 160535408967724) (lf 131956429316192) (lf 160535408967724) (lf 160535408967724)) (node (lf 2654292) (lf 1112497969007476748) (lf 2654292) (lf 2654292)) (node (lf 1639378441399517228) (lf 1062934181703188506) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3522871)) (node (node (lf 130304007577741) (lf 1008901983707070510) (lf 130304007577741) (lf 130304007577741)) (node (lf 5704933395) (lf 990895278289027123) (lf 5704933395) (lf 5704933395)) (node (lf 8389566565) (lf 1044931877553176624) (lf 8389566565) (lf 8389566565)) (lf 3252619)))) (node (node (node (node (lf 1122437) (lf 92368641548328) (lf 1122437) (lf 1122437)) (node (lf 130853696299174) (lf 1144019868133081152) (lf 130853696299174) (lf 130853696299174)) (node (lf 1108007568553951382) (lf 122057803939920) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023655) (lf 8560181066288524214332) (lf 2023655) (lf 2023655))) (node (node (lf 954862087250788484) (lf 1144001176099864606) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 8120639541) (lf 9150422822457658785832) (lf 8120639541) (lf 8120639541)) (node (lf 1843297) (lf 1062924286098538504) (lf 1843297) (lf 1843297)) (lf 115457101795695841518534718)) (node (node (lf 86441664369572614550798358) (lf 963877535526600768) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228243487) (lf 131956429357152) (lf 4228243487) (lf 4228243487)) (node (lf 131407143526599) (lf 1152998479011381260) (lf 131407143526599) (lf 131407143526599)) (lf 3162383)) (node (node (lf 89464347826477860678582280) (lf 1135043458626453624) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 745551) (lf 792718200235491354) (lf 745551) (lf 745551)) (node (lf 132507192090799) (lf 846764696245076000) (lf 132507192090799) (lf 132507192090799)) (lf 3260743))) (node (node (node (lf 84122371432583) (lf 123158389719136) (lf 84122371432583) (lf 84122371432583)) (node (lf 132503030849709) (lf 6641584554839210524696) (lf 132503030849709) (lf 132503030849709)) (node (lf 6241869907) (lf 1071986461069115443) (lf 6241869907) (lf 6241869907)) (node (lf 8523833435) (lf 990900775847329862) (lf 8523833435) (lf 8523833435))) (node (node (lf 88520954929289) (lf 878300894926897196) (lf 88520954929289) (lf 88520954929289)) (node (lf 4094124059) (lf 6641611587432091074604) (lf 4094124059) (lf 4094124059)) (node (lf 70925010313249) (lf 6493947545257412608012) (lf 70925010313249) (lf 70925010313249)) (lf 70927023611969)) (node (node (lf 1297071879269629976) (lf 123158725681248) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 35738221944865) (lf 806221308240166920) (lf 35738221944865) (lf 35738221944865)) (node (lf 136904835915945) (lf 6493974574551758274586) (lf 136904835915945) (lf 136904835915945)) (lf 3178785)) (node (node (lf 163831125229612) (lf 963857191340261406) (lf 163831125229612) (lf 163831125229612)) (node (lf 1794187) (lf 891800695136108576) (lf 1794187) (lf 1794187)) (node (lf 141303419363505) (lf 1062937480238071840) (lf 141303419363505) (lf 141303419363505)) (lf 3195229))) (node (node (node (lf 17985536013) (lf 864774700667502616) (lf 17985536013) (lf 17985536013)) (node (lf 8855234388183685070992) (lf 8412490003615593103390) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 68725987057749) (lf 6936669400828223897608) (lf 68725987057749) (lf 68725987057749)) (node (lf 68726792364093) (lf 1044956066809086032) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1319067) (lf 878307492130979886) (lf 1319067) (lf 1319067)) (node (lf 68723839311925) (lf 8412526041208705155118) (lf 68723839311925) (lf 68723839311925)) (node (lf 15504023779) (lf 8707583855704349605900) (lf 15504023779) (lf 15504023779)) (lf 141304224751809)) (node (node (lf 106113677861009) (lf 1135023667417153620) (lf 106113677861009) (lf 106113677861009)) (node (lf 141300197695649) (lf 1062947927477813256) (lf 141300197695649) (lf 141300197695649)) (node (lf 8255299691) (lf 9445525683944693301274) (lf 8255299691) (lf 8255299691)) (lf 3211569)) (node (node (lf 4094042157) (lf 783720902826508332) (lf 4094042157) (lf 4094042157)) (node (lf 778319) (lf 990890336124108848) (lf 778319) (lf 778319)) (node (lf 2056419) (lf 9445804910420125663264) (lf 2056419) (lf 2056419)) (lf 3244397))) (node (node (node (lf 87970662154376) (lf 878297595452440606) (lf 87970662154376) (lf 87970662154376)) (node (lf 1564857) (lf 1080958479843557416) (lf 1564857) (lf 1564857)) (node (lf 69825364451359) (lf 792708306576998408) (lf 69825364451359) (lf 69825364451359)) (node (lf 139104664527069) (lf 8781650099156684619868) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1548429) (lf 1135014320561684532) (lf 1548429) (lf 1548429)) (node (lf 12953559213) (lf 8264979113515059462196) (lf 12953559213) (lf 12953559213)) (node (lf 1099008067021611234) (lf 8560136003903971360780) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3227907)) (node (node (lf 6912598055) (lf 1135030264486920288) (lf 6912598055) (lf 6912598055)) (node (lf 1468220762757849094) (lf 135799081926668) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 139104396091565) (lf 8560280126788628873242) (lf 139104396091565) (lf 139104396091565)) (lf 3309885)) (node (node (lf 129754184654988) (lf 864790094165835828) (lf 129754184654988) (lf 129754184654988)) (node (lf 14698602707) (lf 1071960072789655603) (lf 14698602707) (lf 14698602707)) (node (lf 16980582645) (lf 8191345257408394657840) (lf 16980582645) (lf 16980582645)) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p26399 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20c26f3c05912170a0c13f81288d2f016434b45fd826a015c48581490d7217f4787808310a517f62fe82c092171acc2fe890b026a016402b808305823c3c095847510a6185431d8de7062e1a6c40b880d0546203c3c18107059e0d226f3c1351ab301640558129061e04ac23a88531e86185431d869b17e31e0c5f6c80f101917f6485813500b2015c084831517da1acc0418f25020e0b3c04b8099105220e414d85fd04ee3bec1a44bed921604d426c490b826a015c4858bed0992020c0a48f250d721b0c423885310961874775854b10692fb64858975921a0b0609a80570581243602c811302163562485c13500b2015c787812b0992020c0a486b910a5223e30d82b90c61215e222811901a11a76147836a853b05741b4415382b20da20a4c69d1e5a03dc703869d02920edc1df80591abe215c08c8e0f09321db414e8f2d02a6056407a8de71e1a0afc48a890d1206117c16f890b013a23aa42bc69d10ae0a72446cf3500bd1a7614e815b00ae020c14ecbf117da0f0402c83b7111a206c0a4888f104e084c10882151c2e053c787812b10a616bc23a848b0d3a20ec4068813101e1ffc3c187731e86205c051827b05560a9c14e884b103e25d44144f4380b202ac04b812910520cbc194882d1d2e20c27a0c37717e71c843c7c8030f1d223e446881b02920164199821b0526053c094488d80b2357c08c810b1b36045408b8bf117da22340ab815d102e20c4151834d0f0e1e0c3ff880f0ee6203413d81790422209c10f821b0b1e0cd434e8852911b01646af81191c1e042c6cd8109077e0edc24c876d105a0afc07a8de69113014404048578292224c444805701022fcc0228dfd10ae12d421c842f086a381c44c888f111a180c319840f0c5e0a0c1c884209e7f015c040488982922222796c14900b2357c02b8d9b02160b06041881a829301647968149058220c434bc32906d60a0c09442c19e5a05246cd8059025611d45f88d5f077e0edc054885309260c5c0578129065e0ccc416882705820afc10a81b90d2e379c411880d060a203c41487831d2d05260a48f2d00ae33d441e8817086a3cde79b805c925b15444964f3d8872205a79dc0af07fb0ff42104f3980be3cde1bb8f358e3a1e043cb4f3380ae020a798c33304360a4c0944f2f8f3a1fdc3914f2d80ae052c0414f2b83ba3ca61ed802d00c23a9c03747898f121e2c40540a9826a016400a8013000e002c1db8f270256124419b8129015220f409e88169e4f206c09d883c9e4b206c09b88169e47015c02380808ed71ffc3b54f218276215a4bec137027a224a43ac97d027a21d246ec3110626237278fc181043609fc0d74f1d8666086a78dc2590105060e29d818285e701641798b349e3320c442586bd10a5060e0c185268e5f1cbc13b4f078f0a0d1a77bc4fb0bd504be0978276932f186c15c8ef68a93186c2a486309303186c77b49758a9a3bfa49ac3350b5924a64ba89970d8e24a20dbc1b71e0e24d23b6c33113011c1e383876c84ef09a413b4f178c3a190c3554ef588de057402c80571de93c5612981fe9e27203c3fc4f1186d60a0410d4f0f80b21234095498180b209c432782cc926b24d436389808ffb1ffc3fe4f0d8022001c321868b0c12182c04f4f0b8c0e1a2a784c139110d3c1e35d86bd12413ba62d3821e8ff701641388ee8825f1da43fd412b82560a3c0974f058e2a3c0e40187408fdf0cdc3f74f018e0e1e22774c32505891fbe02c80af1dd11f563f787d49dfb186c3008efd050218c277fc61b0c0a0ac4318472f8ed21cba77ec4df0a4d3bee3c28769900e1da23b7c64f0d5d1c26384876f04f53be63c387518ffe1d423e8c80f0fa13bde2ff86309deb0c0c0834ef38f060d1a774c49102653ac6138861d0c9e17aa45ec8bd02da05ac47b48bd91a205bc45e427984de09e259bc0570d2307540eb8cf08443190c356421f843e0a34110468d8d2217543464b3584e2192416545d784e20b12284c313069a09ec75887828a07186c774436d8a06175c284436986da09fc1b44b1996322cd435c8b3689ff183427f47d98db20cac35747038e061f62778ced71db63bbe3ef87918fee1e424d0c2b70c6d0e2e1b7838a92f3186c496c2b90c6d06de4d089790d7e24b20d8c1b1050206da776c2b90c6902a605580a9092a0efc00d4eeb857618da774c2bb0c693b9e300862e9dcb0784771c05f1dc308d476fc71510061d7a76ec8010ea53b6e27783789db3017c380c7170e021e441bc4ed789de15d276ac7191da71fa43e14ed189ee0de2767c19b00793b3638187589d970de40bb8ec98f2a1d363e6874c9d8f11442f5475590061d52762c20f00e13a8675087549d8711541e14ec1832a3afe013803c9d7b158410581c09d7717fc3194eb9832e13cc0ba4eb7856a0daa75ac8070fe11e6640087989d6715742ba476784f61d9c758c80f0edd3abe3a988010e253ab60168070812b0cdc32180949d5701c4754c3a103813a9e3898ea590021c7a751c0bf052d1cc640087309d43200c3904e9f8fc21f3438d4e9d8e2e1d2e3fb874a9d37117c2fc8664812b187424686cb0d5d024e049809500352cce0c4852895732ccc2978ab89d33019c10241a7815a107a0d1c1a703460a5a592c6170c322c92572c31106262b9274bc29b05a20d2274ac4db0a21292e14d82a31495) (q (ReplayFast.packedGroup 6 0x1fa43c94f8b8c9a1aba7b4c65f0aed1d4e7b487529dbf3b7c11b4f89803e012a7c1c3291f0604c27adc33f1eb50b26138832f05913e1e05b803a9f0b228c463822d11753e0e14183629f0317ac2b6837307853dfe19f823681c30f6c07047658f021d927bec19d1d7d1fc63f885d29ef70afc6304f79857e35ea7bbc4ef1db13dd625c846081c303841ea8e189ee73cc43d94f718f66126a3eec7dd10061eca7b7c4bd1e193cde2058f369e770a3c1b14a4d8c423cea522ca4505b229327b4c8010f193d0e0c0821c858f09c416340e181c23d0c1ea81011ed13db63dd87458f021d121fec62107f93dae2eb86528adb15bc2b685ea9e8703847a183d51ed3391432f8e3e9ecf0cfc0a14f65880a3cda7a1c0f71e853d5e1ea83df1c813d0e7a183d51a0e36ac030833f0e361d8e3e687631ead3d8e27b8ed89eb708044f24f499cae391c1ee8e409caf0f4c1e88e5681c30f5470c83d51e9203827a2c40b08c93c9627b837a81c30e841ea8e450aee1f6c40087531eb63d141048f2501c235a233bc4cd0ced3d6e1ea8f5a9ec31aa424c4f5f8412277a7aec6a30b5d3d6e7228ebb1a0d3d6632482c69e8f0dcc2f54f45839a3d1c104833f07aa0e8411b875f10061f747a24f57841208da7aacaa105a22a5a7a9c2b506c53d4616881729e9f12942314f2587423c927a6cedd0fb53d2e060804c9e93079c7224f4787aa36aa7a2c5771c893d0e0f381e51a1d1c763c0871c8e871fa43a14f3d8ebe08da79ac75310021d72798c8030f7d108631084209e5b1ecc793c4c307e53c9615f81c29e43112424c4f1988921a8c26484989e27131c1f94f0f89820fca786c0611e131c743c087bb07e53bd644e87b89d770e844984e9f8c42187424e4d598512179c292462b8c5617aa39bc7e90e6d19de35184988cd719ac33b85ea92eb065c772494d832a08d2498c57706bf3a7c030435386a60d7c14b492d84ea09cc00d490d896a130c6e2489f896a34823acc05f0e361f343ac81c0913b1f343b144ab8956227425484b51d0122762558e65094239b2255c4ab098212dc72e47e18356030c02845a582fa3a5224dc4bd07e5125e3e687e08767126c1d984968b3b16942ce83c28edf1874198876e8d5f187435742c584e20b1244cc02507aa01bc449c03b0e3f1c7c400870a910f009402f871510061c3401d487587aa214e02f884b8e3a1e043dd83ec904f1c742ae87810f5f1ebc1d2481787d6203e1bb870f8f1e1eca34bc05f0c670fac17cc71d0f021eea162c32f058902a6054815905f117ce30d863285f302a40ae884f05f2052441e85f30d6e0adc42988470eda0cac774882d06ca1a5c41346cb8c3624b231bc7f70e1d17ce42586c11079117e30d82b70a9618da1dfc61b0c6d0be6054835b0ff6015c427882d029a0be416d83b783f6208a17cc81b06b605741df8059076e354c17c81191096378c369849885f3057441e81551e7902a61e083b701523ccc2f982f90dda117c10f8327043606242d4445f80fa0f041db85af08bd0be6799814906d23c4417c836b064a209c416869783720bfc41142f99e6617cc15b8f35109d02a602b808300fa016469f82f90232364c05485f38eda01f402c8d3f00ae334441682bf1b160bfc0ea882285f301f402c881b02561a5c17c80a90d46117e41382151b3101f622f85f3109e01f409a830306d21b2c03e81350d9a02a44ba46cb8be601f422f8ef5109d17ce09a8f3281530efc1db849910d2124a03ec45f026a17cc054807d0d952036789880c85831c840dbc8030fb902a605481350582379c2f981b700ae020c09a8059077e04ac1db8493015e04a4197830f08ea20f44188853105a04f430a8641101e205a0dbc6b3107206da2f9c13500ae020c22f884f0be60b0402c81350256122c6f380a910ea052436e884b1e5a205a43ac6b31e3220e630d8eba8be702a442982c1026a01640558129065e20b4320861508be213c1878291025611d42f9880f8d36203440787831e8517ce35989211e310be602c8f30858302a422f82c105f217cc6ac89308be7052422f8135077e0edc2f9890d093a20e47998852907304d435e8f330c423c944258921109d17ce09a889f113a1af444c861b124221d217cc2c1029202a41df83b70932243444988870d7e227a160c0a9077e0edc160849912e90b0609a80571e1a2534359845f026a016402b808312ea0b0442784c9062a041c17c86dd0132025c167882d109620e441482a50be63a5c77dcefb04ed253609a887580ae020c79246cb90ea24c2054c45f026a015c0548083109e1b2c6ac407d909e01f44a640a9826a015c04180a89ab304d44bec46f09b1248615d8eba80fb015c022807c90d3016419480af0251217e42f892112fa21a242fcd591e42217a6acc13d1e1120ee2a6888e815302a441845fd86561b5c1b5445f8bfa04d402b8083107a356422f883b102d117e04c845e92eb04d402c812b12e920ee02b81350106016409c82c1065204a4057842f1075117e2fe8057026a020c41e8655077e0ebc239883908be130c6f94d598bfa015c09a8083107a20c436280a91e4e04f46ac88168bfb04d402b85fd1e1e3c3279ac84b0d6a214a787cf0f026a0da408184d89e5b10c441d4f11864e3c42787c5fd026a015c78686ed026a015c0418846858709ac1614f0d8106) (ReplayFast.packedGroup 6 0x37472b849c9c4f110c0858fe101a138960618f9e9c333a840394c899c52416470c8c8919f2017438d87130e2e3b34752879120ae38940118e269c4b0f141b78e2500de38ac0058e279c4e0de2821c36f20a5389e2798e27034a410a838c14120df1d0c3924e299c5233e282bcfff20ae367a836c037052d41ae1ef811300dd41a602c83c50ace16d41f38ec320370dcc80d5067805a0f6c085806f1d4e017282fc55b0ae9322667c8c8920bd419602e871720c71e447f650618ace3b0e02c8ec29c570f341f083c30ace38aa644cfff1b3e017438b86370f220de42798e270722322282fce1920b300b41ed8cf91ffe41646cf4ebf83363afa644cc8920bb02dc7d9505b83ba3dda82cc05d0e263a940379057821603ac6b141a587ca069282ac2091d55414e2b38fa8a0a308240df504f8cf220e281ac605206941367758eaca097007c026504987be0464039504783c241162798ed8a05f08248178eaca08740f471550418702081c28585ac8e071e743e045358e0614d281fc41706fd40f60ea8fc38ac23f0a2b5c44b0bd615ac1e1503b89ce0de281cc5610ee9407e80f8f7c9fd30f647f45037831a00f27b0c56707ca16d47b04e258892113c7128d6320270f7c8095035856217ca819c3811e5e3ab2818c40b06ee1e5c38e90149f2707840ca805f1f2600f2817d01d0e4140b61bc8ff10f2d40ae0e4805ea053066c7f690279f5600f2812cf912047075402f502188ae17aa80fc70d203b3e4480a501b878a160c80cc67f1f1f19b42258f8f0bd5405e2b08770a02b073c02f5013823201ba808c1d500be1c4c807cea51e4540363aa8ebca017068402550098ce617aa803c3c5200b19e42c150038df640027ffc0f31ffd400638980629def13f477b4fff99f23cdc07b8e229d533aa477e4f2387c23c8a3eac3a7076a161a13dc7d504f53ff610482349ff7159c2dc85869ff3170c2824ff78ace16d42c34ff59f6e1ef2751c43d08c103160628ea29fe7106c05844a1887a12827f8c71d00b93fa62798fe89fdf1e643c64fed89e60de27f5c16d06f13fa61bc850d0f1a1e641c04fe78182012a3cfc4850f961e7a7f2c6a309251e962ae87a50f2213dc7e34fe39d4a01ba7f0c7370e4a01ba7efcea103813f760128fd4894312842304ec387ce3b0a7edc03300353f6632c85769fab078c1048fd51faf1c840384fd58eaa3f4e2ae820903813f467d583789f9f1dc43ed4fcb9f9607027e6c78d06ed3f2e3ad87ae9f931f243e94fc788160dea7e2c07b0352098a7e1c21503810ece2d983b30707142c20a83829f831e447dfc40b06ed3ef622180d29f77115433b4fb98d461bd205fc0bf03413ede22187709f6b14341c047a18702165c3f587a09f67009401d435d86a20d727c4c0c11f113ec620283769f5f105c4004fad87ca3d8628d85ac9eb300940374f4987ca0e22791c0251e3308540384efd804a01c2776cea51d2d3bae3908f9100bd3a5e10480729d2b126472bc64f06620b1a42bc20f1d59201e08c8857100b000403748038ab6083c2cc41a58a360e2a0d0c1a1034a0a5a400c02d06fd1ffe75287f784123ab23fac20900e11fce1e783ec8fc3007c3f0467787ce19da3f8c3e71ec1169630b85a48d23072c34847e58c2e3a52289c6170a25145630b85148a23185c28846278c26189a34dc6150d351a7e30a869e8d33185434c47cf86223a5a3e6c2711eb11e2e7a483cf1cad1e061f38f188efb1e2c3be472d8ffe1cb2382c7810e091d6e3c0875a8e9f1e043a7473b8f021cea394c7810e511dd640187748007200c001474990061d22045c7cf01151f2640387f08dfb201c37e47ad900e20123bcc8070ef11dfe3e6877e8dff1fdc37f479d8fee1e723b8c8010ee11bee40086fa8f5720043f247a990021f222e9c7f50ba51e9e3f985d2874b1eac1d247a58f520e923bac7a707491dce3d683a48ee31e941d2427b8eea09ea396c77304f51cae3b8827a81171cb404546fd8e56022a001c6fd00051c1638280028dff1bfc00146fb8df6000a756c3db1d59248630d892088bf1ba422f454984b23c8a0c1c61f0305088630e822085730ae42a445378a6e3bf23ecc61d0fb13b9e30d8eea9ab3186c77349a18c362682599c61b1dd9037602c80dc871f0dbc1c746ab8c3a1aaa525c2a514950b3613882cc859709c416546ad8c3a1ab2201c371080518d630d86348c63186c318462f8c3618ba358c61d0d61149e30f8526964b187c59945298c3e14a2291c61f0a45149630f8524871b0dbc1c6438986de0e22272c37309c905a6139816880d3015c03441a78c42069a20ec621083910963108424883f188420f44238c42108a2eec5dd1ab11fa63098b248f971fa43e54fab8f1e1c32714cfa51c513ea61f283c28897113422547eb8f9a1faa7d3c6950b310d761ae8f9e9f4b07bc7b14f9f805e3e7a38ac8030e2a3e6a7d1c3510432098a7d0c50b0aa93e7e01882969f3b0f9c22484cb09293e6e0ee8060909713dc2ae871186f23bbc2ba40558f021c42029c84b00b90016029800500a93e660138f869d6b09ec2e98eb50ee1112e22585ea9e933d241eb83d91cd51efe3df88030e82050a7cbcecd0e711dde13d878b0eed3e5615f8a108e67200c3994f039e061efa7c9c70d1f23200c38a4f8f86e20f0a7c6c923126e1aec49747c38f86))) (q (q (ReplayFast.packedGroup 6 0x34622180d100021fd2754c7131d4a1c6c7668ea885630ac43028278a36f0f6c820424d87820ebc02b82af03f6080c13c824d0c1e182c2c151b58cf20802196c32d0bad46ce3428588907f0dbc1b8915c907b20fc41e801a8d931b2441c51b18c06140a8d7c6a5024a12628d6c2ff06d146ae7988462a35312543d851a78f661fca8d2d01d07dd3bb677687b0a34708d415082369eff077c7bf51a18f621fca8cfc04d0a9e012a80ed01d0f65467602f8f910f664372341c6830bd508e60ef8238a2633a94898514b87be452a8cdc3d50fe9466610491978fea42a411a456d8bd615b41b990de838715840e15183804e460c3f95195832a46128c9c5970fda07028c5d18b00e14646019804ea31f1ec48c6cea520fd3dce7b98462a3171c9c3f58598a313165c3f6c75b0fd9461e019838aa30b0f5401283ed230742e401e51818886042c069517f842a27d28bec70b1e333a9478c4ee3841e3b8a068c2bf01a901b608581430e821cfc3998ea500e601b41cf800101a1446e251911aa2f70d6c1ab85ce863709ac18d8776a2f305f426d8512a2ef0f4c1f7449587b612528bac55d1de145ce2b383c521be3e2c1e1517190261a6a8b7d1171db541060168ea50f324104038516d8aba076c15f8773211f3b3487b4239867e08e23d1cfaf005a423c3d1479f804e105c3cf837ea2d7110c068480187de1f742ba44958f323a94016880100de105424a5029804a40a28b4c02707013fc60ca803c9d7707a475d47c788c63fc43e347c18f821e441ba51678cf6161285ac449099242d2836c03520d90fc626083f0a2cb01dc1ca5163839e3c323dbc7430f6d45862638f08a2bf18cc02e4fa986de3ea275ac4db1d6945760568420a2b71ed431b8fb29e133c2402e50cd804a0f54866803aa2b33b740df5157879e455626183eaa2a712c41f55089803e4224025515187b620028a7c3d500a545361ea83eaa29704647ac514983d6017a8a3c4690c121a1a8a2c48d066e1ac28a1c4890daa135a309c25b01060da408284d88557184c15580a10e590e6e024854f07353f8e0128fe30079450608c82bf14cd44fe25483eaa27b146c10d85aca26744f4894d133225144f689d81dd03b6339289dd12b19e13f467e8803aa2731c3c1f5513787aa01c2449c3d5004a224c0385135832e2ad2899c1e9225544c63d883ec900f1cc475283df100d44be2db90e0889713ec225512d805a438a895c1e103d63792894c1e303be3402893c4f71a654496012806ca24718ec877866522431eb4408434d862608b40bd834c8e0f1c1c2e94509845a05ec284511f87aa01ca556c4f115594476254911b87a20fc288cc3d507d9445e38783eca22b1c3c1ba50818bea4202889c61f0c3a16a2888c0250079443e2ad83d30ee11ede3db83eea21b07a42bb449582121252885c3d122121ecc8815109887a0f443ba5107805a0e02882c20f0b2d440e25a83eaa203074410482370ebe42163aa9084a1ff07a403047d9803a1f623e1c695090d11963e18464a1fb118c39d87c6a1f70ddc3e18460a01701ec80550f98e36017a87bc55d038943d6013837ea0f712d42058816869b0a841a64ef99ee60fba3ecc3c920f5191e35886ab04fe17542f9458d8aa22cca2c2c585075a16320d3c4890fb217840d3434d833e3be41a646458c8a191c1e1432186421a620e1c20b038506961c88033034943ce37b86f50bfe2cca1afc4f106bd43c60ae82fb06cd43be31d8698a1db17e415182df04ed43ae35c8317069543a62d086b0a1cf167435642c981ae0b22872cedb1de21e441d087b507d9438e1ea83ed218201c2870c5670b113d3e21e8f4ea1bf11241f383c2a1bb0f4c1f64cf999f242cc3f950db89760fa286cc5590caa162280dc56720360f0a86bc4c91fc9435686083eaa1a7130c1ea83eb0f6a18dc82e50d18112027a17cc05d05f242ea867c3cf09863e64866d0b907d53f961f38fe49fc73f8c38550cb8c36154a801c1d52005432637f8716a18f12f4862c10b21870f5485f83eaa1831ca43dd50bf8f623a947ac50bd821601ba85dc4bd07d51d3e3a787e29d7f3afc3f990b980aa1eea85bc0030dfa1caa85ac67908e542ce3ce87b4a1630be402e435f86be15d2857c7f305f2017a856c4430ee942ae11a807321533a943ae50a78a3a0a5a852cea51b3d428e2b385aea1431ca43d7509f97e60de284ec60f04f13b267648378a107102c8414fcf83c63f3a6b1c7711ac53f3e2ad8fcf20ad3b267648174a137063412f509589ce3fda81cc3d920714226006809e9d83424c76044df89be17aa7ffc55d03a24222711c44309c1367e01683db00dd358e3de84e0991332246cf80e71ac5367e84a8e2308863ffc6cf9099881613843e0879106ed425e3908f3109c142560808c88a1271c34848c4f70f1e0de2847c72920d542362ae8774a1171a8c2d450898ee21f6c2ba5087841e01ca842c55d03a20702841d08306ed3b161f08ec4a1071f0c7515081853e189a83fc2151d591d4e3a98378a0fb0ce4131507b80ee41e60fb8068a0ef3a8c83590758e521f1a839cfc31d423ab282cc42706fd3dd60858f5889c3102c7ba4185830a13840b4505789ee417a211c0af0845414e1ee87709f6b073c75e4f9f88560502751c4a71d4538ae2b081c099f30f647da4c8999f2322479b8e229c53) (ReplayFast.packedGroup 6 0xdc47a34665833a409c76d434b8cca32241a5905c8ccb0f5464446639d4a3dd2317c0fb1b5117b6301862e8b6346dc38545ab8e961d822c6c20b1dc915267c885098f6644621d7c207213505462d68151066e15bc1a6c48d0d5d0d2e31b87b522a90cb60cd918486330f5485f90ba845706540e5802504550bde10483d507da42143d942f38f1e3efa155c08f01b90aa61ef806e845708ac01e424da076161a115c70b1d4a1c343aa90548443044c70c41518b620ed42d5414b87ae40fa099c5f10a660aa431340bb863a46f2054c0af026502563a690f8800f210400380950f1222c204ac22b11a2052c1e083af00ae0254054858703aa472a054c22b117a025405489890552001c11388d1029621041e083af04b6092449288e30626473c1a487870f061ff45f680bb121e1db41798991131a162c2f790ef0c4e163c29585c88177001c420824911c608ac8e84095845602a44c482a9000e23440a5884107820ebc0a88ffb0b0e162c12d8249124a238c36386bd062605ec4b88991012a1db41108895121e09fc13582d30176136434291d51179054605489890552001c11588d1029621044c2825b0492249447186c30d8e1af4189817b131a25c44c880950eda190c44a890f228e09ac16989570176450c2148964817702a44c48007044e210409a8161068e21b41558786815326140a59035000e08ac42082590de5001e115814b10820f041d78057000e002c05485870b1602ec4c491d90bfe2484317854b111102ee12688f7075e0f0411580a90b0e23440a588411e660d2c49282dd017625c43638149128208bc2a488b0817704d414f85f500ae05440b08081112a21b401c80a10e5e02ea126c22b07820ebc054858b11a2052c4208057206a262412689251e660bdc4b88161010221b42188437128225944ab804708d222c4268822f0912052435e899085ef052c81a8915131109360a59035131208ac1e083af0152162c42082fd06960da2054c0a913120934492814b10820bdc471834b1e210bde12689250456234402b913305da08ac46881b9121d02a61268925045623440a5884123a602a418c88e304520bda18cc1591e21093611588d1029609344c48903045e0bde45891d91309093611588d1049a1af44c289910eda3ba4284890e849b08ac468814b108205241178784845708ac18c814b04560cb44c482f7124a0d344c686c3029217bc126884107820ebc2b885830b1a238c11685ec8b1b087c774858f13220c5c31d90ef2242198a1a6c22b00ae07fc2bf8984865b08ac8ed830b05ee24940a5903511ee0a6c126822b1082016402b898d065a476445881ff069a18bc77383bf0baa180c43691c3050209fc4ab8135059a086c87688dd11c61da41168f06869b22c402b8007001614ac2a585b5043e020c04088e3026a00e4028834d02c21b144b8432d84560f041d780570b0607fa17bc22b00ae0bfc0fd42998cca1dac404424d8456052c42082cf049a054c492424d859e08ac0a582f711ee40d41268989053222c217bc2d105ed0a6602b82cf040226142bf898d05aa1b0c4878149065a08b4471422b8b1a21020a5c84102960a64115458d84a6261218cc05703fd08ae18c890f0296016402b88d10b1a1fec59a832d124a263447182e10456202c67281dd1bc9202e420880b0632243c02c858d059617542eb827f04f116362c6831905e2243a2c6c319121e21040a5858d10171bcc3c4c25913091bce45e88b08b1b234402b89030b1a22c4117892506b6020a2c6c8d11206163417689248b1b08ac4c288e3043e16ec78f4319863224940a5884100ae163412781fe8b1b0c64492814b1082015c468858d0de60d640414785930a17b62f688b08de7234402b913323a20914471458d80ae0d841ad91328a07180c2c64319863223440a588410a0622c41178b370372238c12489848a070c6428145ed8a922502281c50311a2210479f82410a1306e447145039082011c4a043198296210414cc0571e2a261213bc5fb04ed052e4c286b31082015c2e285b70106087c09a88e30296262414c8503121e0c64492834b82c6057c4b8843910d90c6618c8571069626342bf91d086970a942f782d50c7a0d2c3c486628a07262442080590eda1fec2eb82cb166a1bcc14785e102c21334436841f0862259214cc5c50b6e087c47181350b8215c435982cf0cf645ec4c689250bde0a94189834b0f0a1eb4331863d0c76243c3b68990829717142db821f11c6210402b8083026a17042b886b307820ebc37486cf0db624944c8898d0b160c4c30a863b23b60b3c14c814b05ea243a14cc5ed0c0a198c47b880b05363c041a5414b84d6249409a88410c6a2ccc2818299116221b40a58509014222528edc05703f547662a68978a3af0ab48eac60b04f1474e36f82b710710bde16f890f05ee26328e8c1b911a1473e17082d3131a0bcc487476b8ed609da8e6c05900ae310c15f8c48865b016419651cb83ae34ea8e4c63d0585471e19a86b0a38b1ae4805c63b0d352456219843912ae026c436490380ae2cdc0ff88d08247048c092900a85ef016417b8b3491d7240c47582df122938661f08e191f85462e1f0918a9d3b017c74e8176a387015c1298082a383190434d49298d6640d449451bf89ce40b28dec64108fa1a6a8ddc02900561cb28dcc32906cd)) (q (ReplayFast.packedGroup 6 0x2fde0fa80d48ad70f142b54beb878a160c1de847297cb24d43b44bd9888a1dc25e6c43d0ac2414a5dac443087a35ca5d8c445021a034a5d6c4b1098e3a025d2c40b1e712e8e22c9020973f0ddc5c8c70f07e52d861e8907a96af3e447b84b5389620f443194b4d8816119a5a1c3d320f51d6e3ad87ba9677038c1664b378baa177c2824b338c3e432a4c8c2ad237126361e9805293130f747d349858d2a28f24b8c9350fe52596387911a924b3f043ab492189e623da026c07b0099245610a8e188f3f0f5c3cf47a387b61e8a487c3cf21750d7e0f7835e92070f4c86d48dd899a46ba436c3db1f5d1ce60e891748dfb07c4030426d855a43c201ac0351fe5022e136808a8b4b09b437e452f879221b21dac31723890c761ed910685fb0c748e042e98a5e45e2090c1211f750b9629785a485730bf48eb42698dba2482056c0ad07f905de30082b880d701ac1368177076a07240fa805f04d21c4c01286fa84d30ba45a6417782ee0b941748be509e609a21dac8dd00d60b944818685078a09ac2c585590ace05cc1748215038e3b343dc90dd17b10b9648a83b50ace05cc2ac826b042a0b921dac06b0d0a0f140fa826b0b1216e40b982150ac20b960e38ecd0e3601720bbc26d05ca0ed40e4805f0e361c4c76686fb005a05dc0d2817304d615840e243b585ca237403589030d0a0f147fb858b02e60ed42ac8739004600b40bb83910716142c1f0826b042a46240e3473987c2085439c42e580d607d42e182e50d0a161446ec4e704d309a446e42e584d20b9427388dd83aa3a72172cf3700d607d42e181a9012a2f1c2c286810cf6306c61a84c705ca302401983910aae1f842f942e587aa09b401682e507d522561ea824d926a0fb206ac3c52365025603d835704c901ae174809501aa23740bb83c5112a01ac5cf8059089e0764821892482ef0ba45e940d5812a225479b8bdd03ca017c7c887b32232306a04ac0d5112a09340e4809511ba43e444a806b0e9a3b340bb81730ac2243a0bbc3c50ace05dc5d88c0f00b225062278fa8812b3cdc618809502ed24d638783788e7309b437f872300e1093612683c5112a07ac4a0873891bb2254136802d1269093606a88951e6e30c4279873881ab22540358f3704da093446e80d50392017c4b2871b0e263b3437d802516ae2d0c1e28059089e40f4821817292cb09b45a98025126b1bec389914891bb09342e181a901aa072448a893511b9088610a822091bb30040d288dc926b2254035805f0e363e4439c8ecd0f66139c49a83911676259249ac05f112a1ce42738f910f661c6c766806b0aaa187c4b281a5126925961ea83c504ce09ac5d281c51f8615640b9858320d219e46068c15095e0fba4abc3910a5240d42a940d581aa24524a0c05f09ce1c6c7fd8ecd126b40f40b9492580be05cc38d85611d9a243a06ac3c50b8622540f5873900be139c38d8ecd01a91ce60f5873900bd24560358f37175a306c06f8bc70f37130c784424d84da00b437d871320562254136802d0dfe1d5c37d878d0f360f141268559121f09ac0ec81c4849b170c126479b8f363cdc60d48dd82e622c6458903c912b3cdc5fb806b01d62e8a06ac26b0b0e3fec2ac88dd02e501ae136826b112a017438d87131d9a1cc406780d500d60e8c0e349039e6e2f74174c2e91d5e40523cdc26d005a000c3cd86fb0f621e341ed837720b2453239cc71b0e9a1ce247bc37911c71c3c86e48dd842a071a468c1d51f9505de13484f303d605da45ec78d1f7d22561369002911324d42d4417382e630923a5c3d520f505ce3a5817303aa2e423a5c17310ea2e4239cc26902ed1c162a4901485d3073c44442e58e0a1eea0b9c17317d609ac13480f301fe039c0808bcd17fe2ed4619833f23021ce43bf81cd05c905ce612817305d200945b087d900ee007461f8069078e30cc13580f301fe039c5e68bff176a12f432f844321fa4602174c3d504da03cc08080e7179a30cc7138bb482e709b413581c9112a2fac0b98b61004a0ba45c881f7187e43dc37f875685d3072402f826d219105ce44a8beb0e962e440e490f9112a2fac4688c3f02e630cc1e288bd17fe072413582690e9a3b343bf8177038a139c2ac82e909e630e2174c26b04d2170c2c1865505d123460e4826911a21c6c3a684f702ed234644a8beb0e9640ac5c848bd912a2fac3a58b91039209ac0fa8c3f21ee22c676690f882e722545f5874b17220724135826900c61c6c7c8874d1d9a1dfc3d98173031a22c461f81f517fe0ba417281c5037e197419c83a1040e31042e2826300f6309485d8bcc91633b340e4826b21ed1d2e0e4826b04d21f6461f90f709ee1d5c3a58176912b22540e488891d9a1ee41f68c24912b0f54612488984d6414201dc027007503161e79168817f078c82b404d818a013405f804e818b00c401780c503420012436c1f900d121060898e96890b12b420b83d70909202e00f8f4a8a1314247164809857617ca317c1fb1fed14262848f910c5e408c6824789a2321c543d9462f9c5a0f5431781011c6d18be31787b30f123cc40738e231acd18be1f591550c5e12d471b47fb8f661d540e88fd28f070f4488b8ed086971e0c682834b0f1303cc6d44785881612823c1d14f1c591dae2028f388ed30f448a94761804a41aa397c43d08c51c360f48f768de7) (ReplayFast.packedGroup 6 0x43b48d781a9078a0754049801101ee170c0758c1b00be1c4c75280890ace160c32a809107b600b4857904119120f9c909907d20d635ca048c0910f4e322483e8d688123367483e8d428113017c3898ea50faa42bc83f8dc120ce35e2008c1d521da46bc04980f70b8603ac60d83c50352007c02f8f390e2610143cc8091049e08f400880c3008a15542ab850b209e0c742c185670fa9004679c805f0e261e642028b3301120044201802d063a142c2a9900305624342201c05f0e261cc420187a7191235a48538e40880736ac7968dae80230f142b385830cda19e433f8faf08920f9c2d6901b0b5e142c28b8011063a17ac04f846f080624a43f7885f1b6d022602f87130f323ce420287170faa00b418e850b0aa60ac404f80890dfd1f5602f871b1d9a40f472387a71b6902462e18c1b078a06a42c287d50b0e3fec1e083bb0ad202442aa8557164a474c12e40918cf219fc599801f008a3ebc2b58091013e4754140895681270f142e181a9003e0dbc1c880330aaa155c02887e10a3214740b4904f0b060f0404951e784fe08928d7d22921da07548a78f3923ce3ce402f87130e2e18dc3c8837909ce44440c687990b8648ac1ca91af242948ae02f87131d4a170c791917b0ace3eb41038ea8984b309465284af195948a687681d500b603dc03f91db020603ac9148c8900be1c6c38987171d9a3a943988637245631846379227857e042c9138805019d48ae1e285c3110e444491585830ace02dc7918dc0a45706344438c890b86195405b9212a453170c1ea86971e72127c2028beb0cf20f5434b91f90986130463d52278742071204ac1a90b8607d404a516d87a647da61acc351e9f19747a7516783ea459a876c1d522da43b47d28e6f21da3e943a587a71d0603dc6eb4fa189ce3e82876d229244e48a47d287a721da39140d288b11ce948a600f8f3903523e942058e6100be0f543d387130d2e37243cc842700f645448c88e4ea1db419c876522781ee3e9443a8dbea3f33ce444383d523f145b60ea8fa5244e45b464f87a718ed45b6443805f0e2e3e4479c87910f660de405b8435229a45b2913cfa5244e21d464f52279f4a221c02f87171f223ce43c887b301ee3efc21a914d1cc1489612f83510449488e32e8466a44314147fd51d18816397a1c4c39107110016060801f000a4744025521f97220de290ec79700aa3e1a1d7c78d0f2e3a9402a83aea4371e443da9118875f44441d78efca4333a9490bc7b107e11f0e1f0844502321f0a60ac5c31829389600f804f1c4a001290ac40b1c7d00ae015872aa42741f46a2520d87b60f9c8204217842e4832908c379241f1e443da8f26a41b086414b513384de44ca905cf59241304e48a6520787aa45ba782cf0500b948160ee91f6a4070afc87b52018dba40d28ffc35904b947f605b8886a3f73ce48fcc4350d2d47de2618696a3eb130c63c51f383ba3c428f8c45b078547be5e69000a3db2f3445e51eb8caa0c322bcc4f70af1421684290dca3d30f7c3b8438d80660e325aecb5d16b60a5a836d06d08360e3a8f3c40b193147960758d78a3c72e9473151e189ee462283ec0630e361dfc8bc82bf040e41f417351df879e0fa28eec4c11e19476e2738ed8a3af186c30e86f6a3a300cc1c951cf8ab63bc28e5c2df13c1471603d91c3872200cc40551c18d261bd28dec80f07d946ce391879d10d946be2aa850b063946461c89190a34b2e9464c51898aba15e28bdc40b1cc545e615f91592001389e0868e268ed71dac23945958c2a185c2ca4f6383d23d8a7cfc4271f3d45b627b8dbe8e5f129c3975155857e45628a9c4c122c5451e1e884a923493cb61e887cd89521a5a3d3c05f1f223cb2177c32505de1f32045c08b0f4d450e30385069dc33b8487f51399b5a131c729501da03a4372899c2ad052d448620584651f7d1fc626584490fe136a66d48df283870afc0e15117896a3f643ee83e894630db45184fff89ee3ffa883c20b0ac23f2a87ec4f303963b22878c4c1163d43be4b28ed08af30de47778578a1db03ac6bb50539d7a3cd482950db89ee078c0ca8ec8a197227482950c986561ac2388c4f703ae1c422b6c6690cea15b285fd07b1bd51486290838ea14f0afc5d8509b8fe642163d9878f06ee1ed431b87b10f320f3c87a842b007541a617987b2a0b30f3c83d4fc9839a3af21fcc3f91f91415e0f3865f0ab615da82ac33f20a7082c828c1cd046d0b963e487d305c904fe19f8f67086a04fa81fced31c4540ae7688e9d0f29409e2188968a0431ec488e4ff38826027a7e9d1391da13c4627b8f109f7713dc4c34faf84ea09bc04f4fa78fe63dd63878fec9ee341ec6924f4d81d6332a7a5c0eb197d3d1e76883cf222d02c605e808d01613cfe1038f339da21e547668f1f8aba075c0e04f158e1e3b42788c55b0e213c1e221916c9db73a5c3ca4eb38816371a757c3910fc2429c1c54e9d89ee3a5e24b8e8183a23aca71bc44308c138b627b88429c4f0d1425981429b53082c0e88da89c33125c2bc4da99c563d3405f42ab88aa0aaa6b3c4f703c615d2682c32906c525061e38940988312fc61fc343028530e61558106986b3b540314c3387560ef42c44c3187a60fc2612c4a3097632d260dc1f5182b1a142c24c0f87a60f3c6da4c0d894612ec6ea4c0989e63b225ffc61f071d)))) (q (q (q (ReplayFast.packedGroup 6 0x324094810101fe2fe408582bf03a629624d6c4bd0936433401087b301661e3c7d88fae93530f540808b5909361ecc3d887331d4a0d840738b44934f0afc52c414784e209d45d78147185d2206440874b02022f22448c4051f5d22068a78b6a8f9f40a4008479f878a410a18cd03f0e310b761e78f06808709cc13a836f1fb500fe0218be307a200fc16e849f176e01f418c836f0f3e24b40108b6d0d2e05c45f2479f976e010c5f182dd093e008c8358ea508db1ec48a6431997aa010c16e8319169e134c2f4828b084a2f545f18bb700fa0a1c0758ba1025a043420b8a6b137e2244020431980862f8c16e849f176e0c645ef80eb17420434222879e8633010c5f183d1007e2edc88d82f90f662db4798873301fe2f4439782d917621f3a021cbb708da2d3c0218bdf07aa0be418c8b6d02161f3e0738ba088db2edc03e846d17aa1cee1b7803321e511b61e7804317be2edc85d87bb04e209d4394873b06c2367c5d08109028f115406e404385ba09bc13a84c917de010c0a380b3003e2c8a0a3c2dd093e2edc0818bd1068604045b681470e823e448a4404384fa0b7426485db0be62fbc143836b08922edc03e85e305162d3c06380b70f9e2f440218819135226b436186bd135e26c423689aa8f9f09c41378343148a11bc527404381fe021a01fc03f010a269a01fc04317de0a1c13e836b05ba2edc03e826f0f9e2204021828704fa0dac5db826f01062c045008bef00fa09cc1378275003a006c01f8a47140201f41398275003a006c1ea802306862f4409b806f1d4a1ec424d810517bd2206143827d00860dac16e849f176e01f41378881008201141b788ef10ba2f5409b8a03879e0fac479d0a50f6122060218bef050e09f41b582dd176e01f413787cf93fe09bc41585e30bb60a1c13e85f309ae136450484490d861af45058a0d140e11b623690e68087010c04287ce808723cc3e7888100862f8c5db8287051609bc098811314c5280613788f0808701140218fae910323cc3e782dd080a22042358bde91032f8c5db807d050e09cc145826f04ea020c098811320ee00744408023003523ce3e782dd09922f7c5db807d0bb609f42f4828b04de104c2058b0711e601045a780c7016e2922020c041008624b23e7c2dd0bb617a413787cf17be104c2058a00934f2edc13e828b04de2d3c06380b7134d1f3e26480eb17c62edc143828b04de2e84096810d136d0b765db82dd159e1f3c261828704fa0d8c5b682ff14051f3e5db8acf16da0b745688bd115a62bfc5ef84bd0f9e28b41858a0383aa27a23e7c26f14060a6c1388a1117be178c2ed828704fa2c0c3e786b30cb21b0c35c8be9145228ac51786310b6a1ab2581c5fb1df52bfe568810317a12b4e2618a1695a32edc56782dd04e209bc1678ad1141e27fc50b82d705b2131c25e89e5143a2fbc8da8bde95a32edc16e84c304e209bc50882d114052b3e16e8bb704e203fc5e8810117be12f40738f9517410b7616e80ff01050b765db84c317a20a1c13e836304e209bc16e8b03161e0b5c89c8ad285bb09c41378acf15fe0b7489c8ad0959f09bc16882d3159e44e60338082a1e7007c49650ed83b247ba2b5c4fd0ad5434678a87688d4b1c4c02e462d8df21bd431686a5052d41f63388472a0f339942538e6c9dab452476a8466a09f076c788444b89fa112a820c1d303810af615e80dc814b0f2483c408b814a022a801c3c903ee00840344f978cbe119a759cbcd0f7a1cba743d0b1223920060eb855d09e220025a9cb5300b936be261915e91a315844684c758ac2464a469c8bf02de234a3eec7dd20bd306e0eb817497d7076c90140cf9f2e033a12fc1f304bd238e4718ed0975b1e347f64b6996d22d9c14b4b9183a633da599c1d316dd1d4e3a98e2a95bb0f4c1e88d2e95b32b6453e853115b92c8e235809e92af30c4494cbcd0f61217e2058ea28d0710dc59146718ce21a0a402c4bd17591f8625f8e5c81a7034c1d181c48fab0d0c26281428dff0c1404f4555a0ca00421d3c02d1fd10d86085880522d508f65c88fec8187097414091e6812746fc2c2408983b23222008c1d521da004404491db01863ce404991d11e721e9c75940938186024c60d80eb00be1c6c3898ecd1d4a1cc411e8dbd1912489c6ba423d9e7210141ea8697093e2fac33c83d500be3e443d987a707e23762061c0f701263ce48e880c1003e0f5485786970e96127c03d8e4d098212a445880331d0e39ec742804b06c21a8c87940938b7221d44588e70811300440ea808900be1c5c3c8809307aa47e434b84b5194d024e7df8e5e811300440ea80f7011232748fe8dbc811347e43d38c74802346bc87681d50022476c0448093018608f403187130b8606a40488799063a142c2a98ea507b63ab4103826323a641fc8f1856720820e9c2c140c38186024c04481a9003e170c02d805f1e721c4c2028799047a485418e850b0aaa154c0228107011e100e158809e847b42bc3a587a71b59030e04980890352170c0fa91670b0a017c79c87131d4a1e6406192151d5a0c74103850b04ba474c2a940c380be3e443d990af229a1d2c89c4093834a3ce443a88b122f502260d485c316660222048d2151e71022603d81a9003e030402580232322017c79c8713080a3a947d7835d1f8a081c756807107aa4852008c1d523b6) (ReplayFast.packedGroup 6 0x9403792091f652c6e71d8c89161f486c7684b07991a46546444b039112086a580c5a911123e2a179c2f30e412bfe1a2850895a7156c8864ad187c2421a443c1dd110d2b3e4e6809e809b007c0264ac38b4e0cd43564a7783de44aa535c43d07be3f3a121c2431e85298e58c8a6114c5299e199822294c31af45304a638d6a2c6a530c6c31671296e279912690f3082443c87f4949f3f0438b4a4d89520fac859886c94930f9c2d985ad0d461742523cea1038d291686a87f4945f130c0364a2b899a3ee226fc45108a60ef41f386a30b6e44bc2c385a90ce6137a50ec36f141b0e4c41b4a099f7e009490e4a0783f219ec89749ff878a42d24fcc10b1b3d27c60e5910689b70adc30086eb0be50b9630b84db05c9277e2f485db082515a62b484e4869311247f28a4d0f0108be117834893a70f1433c912e939f03cc04242a9804a0aa24e6c6030be5272e0f7835f0742214a4dfc3d51df926e600f841310f921ee295801086b321ec1ac89b909e600424dcd02d06b31fec01f80f706b121ee43d87fb229e2cfc8ca8b6c936f065c87e49b5833a461245dd18f21b9221686087f49103073c458487b803e21ea43fc567078a437a43ec0c11f5d21ee01f85db0bd203047d780f708251fee079803e874b065488841bd83aa42ba020cebd04163cd411a403f807e082402081bd007e0e940e881cf171d126e1ea87fb07dd0e9601f8227008206f40418289050e086c0ff89de808306f401f822704de0e9443d80410e3622740418209046a27ec4ef89f10afa05bc4fc40f1841227ea020c041202a00fa020c1bd007e21ec143827d044e01041b58881172e0d14078441f9eda050a078c22701062212020c041037a21ec01f82270412020c4fd4041837a0e94440803f0b6e2e4c1e9820b00822e0c85d87b30eaa38aa020c49b037a00fc2db8b93041621ec440822701e2130c2e08b8b0b6e17745c980410992020c4fb404196ce0a1c1458b87025a04342f4828b14c221f443f89b50a1a021c020841f071a2dca43dc289007e089c143821a90f342a4118449b837a00fc11381fb007e06f41d2822705120a1c041821b1ebd0e960e5803e873f0e7c87d41bd807e06f413983a5028e2ef21d2c03f044e0a24143821b037a072c139805704fa03fc1b182090936019c1d2449b93e60cfc5fa87291d590e9645d804115850d2e19f8832837b00fc0de834b03f20e948158b5e874b00fc43d827d0512089c0d68195044e0a24143821b09350d2e0de887b04fa0a2401f8227035a179c2ed826f0396272c4f0816f13d6141c010852e837b21ec13e8289007e089c0d681bd069606540e589ca869700fc43d81bd044e0a1c13e8363051206b40e4834b10f20654138826f139e274416883a490f30bdc5fe434b839200fc43d81bd044e0a1c13e8363051206b443c8bb9032a274c604834517f60d2c2e089da90f300fc43d81bd04fa0a2411381ad04e209bc43c8195139e0b444e84879807e21ec0de8227050e09f41b18289035a06544e941bd844e0a1c13e8363051206b42f385db04de2d245a881df067e27940de88791432160428349b3a01a1eca4d7c33f118d26b610490e29353019c4da48919d423c7a442c20913e521ee01f8227010921e6138826f13fe283c16c8a1c893708244e643a594ee019c4e941bd93a605bc4ff4147841244b201fc03f110206f40a3427380ae0e920a3c2730f4e051a139c1d5028f179c2ed827310f2015c43d8885028e01dc00e80430936008c016892d1826141c716449b87aa3a94037810920d622445d98f1509352246138827501ba10ec22a87710aba30da0a3c8851d4a21ec13983d511222d6401281471eb1224643c80e704e621e44d68b44910b1ec443d887904e6039c24dc49b175d21ee080887984e62d9c07583598e962e0a139c3d506b209cc5c187af940e1ec424d4273850e0a2c064812904e50e9600e804284e7015c08583d50bc6176c139827104de09d43d78077003a20744dc89b70036008c0378ea50f62126c07f868f074a2fe23d7c10b07aa00843d78b59097a110c503873f0f7a050423080b311211ebe08583d51eb21ca675287b11e4d0e9616c89c686b30404143828b019204a4085827102062dbc1d282bf00fe26e20dec881007e0a1c145827104de26a44d780c902521e6c1ea810b0e5206f41e283a503ea1a14186833906b22e5c26381430e7e3a944df43a596de0afc44241bd82160f540648271170612f422187af037a0e9415f8b6f03ea21e443d8a08874b29640fa8106837b110c0858b33037a460439b8725074a06ec03941bd8392110c138826f037a06e47db806d0f7a0ce48f584628f5f09c440d89b9020e1cec0fa8b731366367c0de90a08e531e6c08583d5050e0a2c14480c9025209c403f8b3f13723d6415f872916de07d44d981bd037226d411285670b7203545c184430f5d221613888831372299c44280409413010452d4a079d4a1cc41b04a019fda00424d7c9a9135e22024dfc5e70bb601cc7ac8d9f042a2cfc5b98b93034a48824d8c1d9116126be4d780eb07aa0a1c144828b04fa36bc5b449afa1a609c41ea914f167e2d9c5c1805909361cec3d88b731d4a00b4835806f170e042415549a9910200fc0fb87d9135e26a20a3d06b0212051a4d7c9ad135e04040738bae935f26b4143828b04e2)) (q (ReplayFast.packedGroup 6 0x6d41af85e70bb60194332819d167e1a1c28089d8833b0d7c425859d00ca199413e8289036a06742f385db0a022dca332d0e517b501960328b4f065a2f6a032c27d051206d434385db0bce14045568057072e13c41b78a7d00ca24b40118665135a2d525b9c4f113b127f6361850890972dcc4fe884b175d2dce1af82730b3a0d64601802d07b630845aec209032e465a1afc35f0b3a1fec1ac8b5c96db3a8489b4b5da08e30823fdc35916f50d7e4fe8baf0b3a2d742df835f175e2dec1ea87fa86bf2ebc2ae859d175e0d641af8c2096bb2f6c9038be6967f0a24143827d051613c45ae49fd8b7220061ac8bda8ff72e2c5cb84c110011abe1ac8b548d0f0654144828704fa0a2c0cb8b5c8b3b16f42da86870b761abc3fd868716aa16f45ed8209004a16740ca91968b3b16f45ed82090d0e2d542dd8c290b6a1abc5d789fd0f2a3efc3938c1d224a04241ed8c0306de0f7c60f83cd00ae0f1c07784490b3a2ea4790810b09962ec24fec3a1092e15dc7ec865b183a041464446af975e1abc5ed8f6316f51abe43a8b9716da2cfc012919b1d4a1ec478746878b7616d42de86af175e1a1c0a48bdb07aa00fc07d89fd17bd1a1e0d28baf05120a1c10d868716e527f62ae91168d0f178c2ed803f01f61a1c03a85e1182e0824605865913f91abe0d285b5175e16f43578bdb16e7178460146af90ea1aba448c4c102911abe5d78b6d16e6178610488910fed12462488337015e1abc2f08424819b033487b4cfd804a3f42298c531147130366c98c0d1b212236446837a99eb194c3794ce5851a06ba647cff90a0d091e193824706d532360eb8d4c986f0cac369836a968b0f545a243a79a120e9c6934c2f988e066c6774c2387520eec2c54c1588fa0c8c8054c13960e07346784c0d894e128c6c74bfd8792160a486c4a912192ef6251849a957307648bc4521806e0f942904a378c3a0cac89945318a6228da299c5331331299e16d8bbc8a6714cc45a47af8f5e2ae459742c7864a0b1a0f8ca6703ca07c47054a6799da079c69647038302299a0a5c7850e06052a5fccfa5160d0d866448361229e33925fad0b322a10d861b080f31b150d861b08de119120f54261810122be33921b0cc8907aa440c3d987b11f221ccc752805d06c233940738d5297a304645e84bef9dd641aa5f4c01119fd2d9e01683db16cd2f8e0898ad097ab08548c5447b87aa1e343c88ea50f321ed46cf915108f60faa5e4d1b72341192e32586aa873f102c1cf907a965b3d944ff48f387aa042c47983ec96332c647008195194d2c660cb819b19012ade4368fef1da12ad675081be89173fb474144238916108a2f2c5e50bbe116a3e0cb07057e3532271c40b0f82119a0b4c01902d217942ef84e323e12976089810b1b091ebe3d78ab50a5a2ada3d7c5330a622cb23a7cc1b0e9e3a02397c21515e505260a48dfc85f30f543d742e1833630220a4c1490e960404703414982920be4703414985c205246f842e199ea03dc6cd9067163105266fe83d50292385c6fe898d19e905261708e0f01ee366c2248dfd19ea05243cf92051c290be6527805d19e90b861708d9b01e62f52170cbc91c0e37f41e882e105f233d2170cbc91c0e37f42518475026a135417080e71abd0b86089813508ea0324403812b0e7e1ef44e081430e5e020c03380ff14ba0b842844bc997922f5667a8e871bf92f265e480fb1b352f4625490c2979337f40808b5319e92f0e40386a4963b40e43d94b1981d6357a3eec7dd22ed298e24a85f5877a46da157c2af23a904be2fa812f210129865318b1914c22c725dec1d7160d0a4e1408293018d2ee683590c10ed12ede0ca8197191d298e3498a62976707d460a494180b22502503c4bd1819200e1f0880290fb072c75e47f1803e21f2092c3c9140d02c609287f0805f00bc0584bb1807e2f0a5d7c35918452e861f2913c87670f9c1d94b93878a406a309c1630c252e3e57991c716552e1e25c840b1707110c87d4b07960e3222442c88522052dbe3d8913e948b00942548a44960f2dbc1ea8555160e44ac8fb8da496df34043a581011c652c1e5b780fb1a021554583887496df1d2c7194b6b88f60eba5b4c02d0d460f9c5b3c5af0b52081c2859032910b00941ea8884949b0f545264b5f80663aba583c1dd039e37923ffcef908c10ebe64483af0e9638ba1d7cc890ffe33f41d791190f661e3c1bc84e716ce38f41ea916f1c7621d40e483c51ff62c1a1d7c7ff19fa2d9c71e83af191238e40d28e1d0022378c5af90ae96cf1ffc67e81d519121ffc8ce8cfc96bf1ffc0e78cfc9667073c42947ff96be03cc6d18c890ffe0f4c85d87b30f621ccc752836116652d7e0808e2e8fff38f464487ff161e38ea3ffc7ff01e6368a3ffcc8907aa0ebc5ac8e39034a387479383af0fb21ffc6f14b599eea0fb23ffc7ff0f6115ae27d856a96a3147c2b44b07839e378a1d7c3af19fa42c488c8c88875f2c1c1d780791b46323464480e7020235948638e2e960f2c1c6f14b49842a438a5a2d15b07d90ebe1d78b491c7632241ea8fa519fa0f1c5a24b4999120f541e28b45a0f638ba599c0e71ac92c6e86e900f0f610ebe6468b071bc62c6c59981c919120f548988f231c7a16e47fd83af20752ce631b87911fd64442599cb3319fa21d46444b33960e378c8018b1a9647) (ReplayFast.packedGroup 6 0x97c69f83f7197a405438b86370082353c1538d43034a0e9462d42a784be34fc1fb8cbd202a3e443d982a71a9a01046a785670b6a0f3c34b83f1096a354476c847d1a8d0fde1538d4d0082353c12f8d3f07ee350c7b081a5040e316c01283a50e3e44da23ec4e7200d0fde1e782a71a9a0f240208d4f0ace16d412f8d3f173600b4293837706f2139c27c8ff703f235043fb82090e421c8c3a4875500061e740e081bf07ee0e042b282e51ea221e2020c25f1a7e21f4766872700821fdc6a1404184be34fc020819518b60e441f0825f1a7e21f43aa87e71d9a1ee42b0820b18ea166428591871a8a0f8c6a4891508fa0fca020c25f008234fa2dfc02522221c7c762459da1ba15fe3d9875510f902ee10787db0fc6125c05d87ab0eca1ee440182370d7e45da153c25f1a7e0bdc6a2425f84be32f42bf801084bf0a9c62d87d9191a0a9c62d857f1a9606a403b87d91a9a3c446a785bd1e6608cc103825f1a8115fe1538c5b0b3a35343ec857f197916766a283d507da272c3d98cbd036e03fc0808d411a8e11de2ae81db1ed10a9e2ce8d4d1a8a0094153913721221c82153cd450b3a35345cd8b9d09ee0f5401283791fa21e343cb87911d4a01543da806f2222453418f80a102f60a9c396873d023e157423b91e88b63139c126459d8b2a15fc65e81f7079235141708d4b0b860b846a580250b3a44dc39087550f1e3f0c1bc90951a9d167610382151a9e159c7b08ff71a86139c1bc85278f1a11ec29391b68b2b15fc65e81d301fe35022bfd14f1a8915f62b385b917ed14d629a87948af7009c2d8803c8a4f0f9c6a4450f896a458a280c1dd1b2d11c61f385b71eb90d7e15b8630858b0adc37589cc85530bec4c840d781ae0b1214fc64b1e2e162213ac37917e644da139c1a9232109c62358412818f11a4209403f86b200fc4008b55018e1f3c5bd40c7807e176c13e85e9051609bc13a80f3020200840638ff284cf2fcc792423f83b608ca11ac55d0e2108ce27b855d1da215e4765879505b2423a111c1d5116106d60ea8c08807f00fc1ac8baf10021f645bd81d50086179c2ed828904fa21ec61085050c6a13cc7648007031a1ebc39d8526807f15c440085e70bb60a1c1458233007e2ec47d28b7b04460f6c28384f703ae039c0948ba9036a042c64481f314bd08ce2ed85e901ee26e2111cb7b04e6300a10ecea7055106d65d48f07020230720d9c7751fad010e021835903aa074c5bd806581fe3222021c1b306b206d402185e30bb609c413783e104462dec13987d918062ebc032823f04a207cc644821518ea143461085c718521a2432d821c80cb010c0d9835904462dec3ec8baf036a01942f385db05120a1c64784f7044a0854562422386b206d4021903d1d9a1c6c3ab87911f362ebc2e18fed184106ce1ac81b503662d548088b7a843b2bac57082d115cd06ce1ac81b5008606cc2e18f11175d06ce03285dd0086179c2ed828904fa08743188c8f0366088c0fb8c2109e62b62111c21d00ca172210ec1b50086171461091cf175d06d60328359184d067632f91e0829b1ad435b8af480870d645ed8065184e010c0c6820f07c2465c11a8025005a1d7c5aa8c031f2209cc02f8b7a827f14344a240bb87a6156c3ed87ab0b2a1f8c3b28ea5041e200c7628073046e468c18b910f08fe46ec31f91708087200405d806505120a1c1ac819516aa04fc60e814d0446010a0a6c1971841010e0328c2707c2083c137804309ee05bc5d78abf0b8215fc6148ae10ac23f2c32e8443191203a45d44043832606740328c2707c2083c00f8b3d0bce0a24133827104de2b14003814d15be2b8c2bf80430b822be46018529185219742fd863d15ee15847e582770a1e10fc383419d80ca309c10785e3050e139c2a0814d0b8215f42bd86ad18522b2456686b5159505361f08baf0ab6417c3ed87e30ee21c742218ba901ce01745bd413f82022dec0758ba91e72017c20287190fe21d0c0818bb11912042c09f40bb90020d640da80bb029a178c2ed80f51912087407b868e829b02ec5d8833f1912019461380ff1dc62dea05dc065036a172c0ce80bb029a152c3748aa2829b14ac64486b304de0534359826f04660bfc5394233825e0bfc540414d95222aa4097c29f025d02ee0ce823301761ba436d8aaa817706740da80650b9608cc167852b0bc6176c05d8aab15521b843478aa708e210cc55240bb859e1acc143827d04e209bc36b86e30dda0d8c55e8aa1152e2aec55990810ff205345f680bb14a908ce167828704fa08cc37486ed06c609c4137835f15262a5421c8155147d0d7e16c8a9d153e055421c8a40846709c41378a9105b22a620dac065184e06742e081b518410876138826f1eaa09c413782d505be2a3a0dac0650b8217742ed8289050e09f4105821d14e22a1c2be8a850a5a18d4544419d80ca178c14386ad0b9a0d646138bdb185201941448287041621f410e8a71151a3b742bf875d15161ae4119406580ca0d6442585b90d5e08ac5ed4065975e1674032803f22ea3082032c59d04fa176c03285bf0c62212c1af85e70bc60a2403c80f90d1206cc280819d09e209c41378a05142627ac51a8a3304a20b644fe8a18833b09bc61d8bfb0cb62774505816f14690196425859d00ca2f9c5ad8c21004a0f54343919880cb09f4144884b0b3a))) (q (q (ReplayFast.packedGroup 6 0xee44d640d7839201e406b8dc2827f00b45f74069839201a401d80d706de04fc1ea91f71a2504fe01d80690392035c1dc83b1002e0f3c85783ed0f6200b45dc8ea50f3234c44fc8d9f22a2333c08484151c51035e01d807906de338c8578db680d3072401d8d1f00f2370c03187170f2201a4500814880d3142401d8079044e0cfc1b48083106500ee1b7803b1c92035c73b813f01fe142401d80d71cee0dbc03480770466076c1684233839208ca034c03b01ae39dc1d4800900d20724154823383e608cc28442a98076035c73b836f1c9204fe2f0814881af00ec03c8dc3001204fc052852f0552035c0a4413f86de00ec7248373069601dc29385c30b7239cc1cb8523027e39e2293c03b06960dbc0fb80ff185230b472483bb07520dcc00a83b10b0e162427386071f1e1a2c3218b6706f239e48c6878c8697019c0a4803b00f2370c07f850906d20cfc2a842a98752002403480a5235904e647782d91209035e1a58508807715ec0a480d70fb207dc154836f07aa00ec64b85bf0f1a1e5c3c88ea500aa1ed4591403b8af6052406b87d903ee0aa42df802d17720ee41d8878d0f2e1e442938ea500aa1ed465a8d9f23be04e401d45bf8af6052406b87d903ee0024052836f07760ea41bc84e70b0e170c12c839711920b5e0b688a885530dbc03c83bb075236dc63d802505520de42738ffb0b0e377c2e18cf91bb10aa603c836f1b6e0ee41d8847b0a4e375206bc0ff0a12074c1b7857b0292035c03b82a905a30e5446442a980ce035a09dc13b117e23fc16d88ec827704ec46182e3122d04ee16b82d911b1035e2bd814900f20ea4004806903e6142409d80d705a220bc41982a90fe220ac07782d90d1a214209dc81d00f215ec0a485bf0752002403481f30a12231c41981370276206451fc0971055231e1d4800900d20944424413b903a0064004800f002e04ec16f883d12fa2142168c0d7105e0b54168885110561a348ea80ef121516fe03c8ddd00f20dbc7a38db68af701e42bd836f028e36da2bdc0ff00f2089c1b48509067e20cc0338551839a231a03cc079029215441b7857b0a5616fc03a83970362065c45445bf80f2052451f836f1a3e051c689457b80f2052451f83b9002a0ec42df857b14aa2e5c5cc8d371a7a290417b83791a76139c2da8b930e9634a252aca3f14aa01e40a485510af60bdc03a8a71232a32e2538c55100ea29f45388a7294fb01e40a4836f196e0e5c0ca81b1115129ce2a880750b7e01e40a4822b197529c62a883bb07520ec42da91b70f1a0de427380671fed15ee2df8079029228fc2a883bb07620dbc7248d1f1ce639e403a8ca31d82065473b85b50af516fe03c81490b7e0f8403c8149147e154452a88571d4a1ec41f68ca300ea347a03cca3f0aa20dbc03c8d1f1a2600b45a48a3f0aa201e403d8c5906de347c68990291a6e34f42de83b107762f2251fc555147e06f407b8f371cc928fe1b78e490e0a0522506c1cf215d15460798551147e34dc5068fec94bf0f545ac45518aa215540a44a0d9482283251fc551029200240078a3f149d29061b78d1307720ec423d85271a6128fe0d48fe6941b0dbc51f852b141928fe0798d1f0aa200440a44551947e15440798d1e8aa303cc51f8a4114aa28740048371001e0dbc62c80c1233e1544698841d082e25a22a8ca3f148231640078a1d0182202c004804b0aa229541dc83b10a4e2064426843706ed1d1e8ac874694ab0dbc0798d1294830dbc01c8a40947f28fc527c36f14830e5441b4a3f943a030441b8009001e012c40c8551109a078421b8f38946b0dbc1c94a33926623fc1688916943324ec41f8862942725544ae8a0b86e20dbc21c842d10ca45744a94a05885621ca4fec429086e219a01ac0bd006927762aa8d1e8d3b0a0c34e438980660e224ecc4b122ee1ec44e5cea51373085488f45db8bb6349a227c059089e1e7a4d6c01705ea03724c8c4bb2445262604e8472925b215c86090dc916346a48a648798a1207940a4484b839e3b6237fc09f0dfe0ac2400c3df1fa91ffe0f4820f1dc11fc648591b88f430f643d042578566095c2fe415f82be3d4a324c6490d1d04b647486c311cd02ae0558337091a04b407584d48e13028418a87088fc710d479c42af860e0aba125c2b304960d8a3b3c1770b091d2617f874884ef1d9c13b476582be3ada3a4c25b0dae054a39dc0a106351c7e2a183928b5f242c68241898b5206242d744bf8ace16d42d44411897e488a207c40f08223e02388c341039a414a383c55d03ae3bc2357c55d12611ab652790fe8a6b14d41bd468989de4622343cb2716521b0c5894633895218cc87f46818b6a4382337c55b0ee119961048ee48cb716e48704131850609fc098464b889213241a484728c7f17a42c446358aba075c2ba45f58cce19cc37945e98cde1a04379425f8396097a2dfc1950b7d179e34280d50b0607248ed45e382fe164c3f24483868241421c6c6951312166c1d1850b090610541c645dd9e621dd486c84628bb708540eb90728b970f9c3c685f50a4d17260f4905f0fc61c7487f405180660e4402845c583c60d82247c3ff091e116a117c2a1045d165636986ac8a4f1e343c884950f6a127c8ef43f7804a2ce439191368083165402042a7896a1ffa12fc20b18e901060208d4b04be26dc69f40419a8a) (ReplayFast.packedGroup 6 0x542129c58f129222a449c8943127624242d085f907ea09ac172894484931b2c4a8834d0baa20ec4a44243802a1b14124414f8486053a09bc0ab002a1b1409b8249935e4764124814f829e05ec4b94249802a26bc121c54b127d053e4578eff02de23d209bc0ab026e47640558137029e05ec47b82d7116605ac81a88f882f715041ec4137815600541b983710076239444b85bf062625a430c8079130e05dc30088b510123ac4150817b045a21c4488813704d60b543848ef280f3252436588b5206a01e20a7c0ab11ee053c46480d7106d055e1b8846b11e5053e05588f702b620da096c37306de25140c188a881570054361833900d219c40558913025a235c38080d7109904b619c881d0662193c03486c31cae0b3417880ed01c623f4426816b1e3608ca055c01506721b0c055863f002a053c0968015067201a44268249043d04b63388157067204b4034414f8ce2055c40e833900d2169c096c12d109a035c0dc88d681af094c89c40ab84d60ce400a86c30ce2207413b80ab11360c5403482a30142053c39682430b42169c06b817f0259090e0bc801500d20dcc1b7852901ae05fc0be812d04660cd41214277802a01a41b9836f0c2e186406b896b0b4214a4244828d0d61053e00a86c30156226c09b82a305aa0c5440e833900d21e1c1a382271dd20ce4104812c8157005440e8671067201a419b8819091a43a42d380d7025a05fc19b848d002a1b0c3b7891305aa09ac40c85a715ca0dbc24890e90fd225ac0a78277015600543618a0512b909de04c809d10e6292c47e80a304ed0d3619b834c93bb10ac49d4927924e24aa4d7c99b0d8a25da4c9c9931f19207640e86c30d7a26920b0c161106526b63048371082526564bb86c71331264e4c989830d7a25ea4c9c6c70d7e268a493c99d0d7e25da482c94311ef0dbc2a58392914f10dc43048a5930e23ec0b788b50d9625222dfc37106de16fa451c8a3114e22940b888b28a0f183c28348f38c06104a451c8a7114523be215896891bf26644ce86b51335234e35d8998918f002400b8ace9187233c457816b11e91dbe246876e8ae723544c38573133514ce2998986917f22fc46189830d6a25fa461c6bb0d82269245fc99f13461adc4bd48b190e210dc4ad45a386e60dbc2d18b24914f234c0b5816d11f1212e42589a50d7e25fa425c6c50d72260a338c671133e1b1c4bf482f8012005c04f482b82de263a412c42912c5031e30480c6903b268c35c899e9033005433886c30d7245144d1480f88522472380c15b109919c636186c512f518fe43986c310c117a64c7816f117116fe244841c8b17187432186f28b130eec1d882570566091c2d9452f808a027a293c1b91225148e1b78047072d14364a5894f0d6a2542096c12d11bd08ce11988b887b30dcc30085048733250c296894a81af035c4ca424d82d623c2119c8a70d8622da06bc9930d86249a043c91b12961b0c4a7407982de23ea034c99b13321b0c495405592ee266c36089988077267435c899a802b035c2c5803b002a01e4286403b8466015406b8069007601e412685c30292021c0e78824849b01a41dd83a90b0e139c38082330a5e08cc43d80548467162c034803b07760ea45cb8b991a7608cc2c485e90a12074c46a4233802a035c01d8c590b1634ec03c805500d2170c2da8d3d010e347c1ec8825049a05b48c1405581ae00ec02a8c591a6e005475f8d1e80ab0e640a4904700aa010c03c83990292162c03483bb0752376461e82331d2501561cc858b00d201e41dd83a900aa376461d8c3d1d2618fc293405581ae0e640a4801500d20eec1d485230b0e162427383790f2e1c7402a805f1efa21e45b28b630bd1148e06b83990292162c00a901f1971143673b8cb9219e37721ccc50d07322522286c39900220dbc06b858b002a0dcc2df85b90a4625142868e791d7e32ea2dfce771d7e32e21ccc36f01ae0e622c5cfa509ee0de43cb80550076005406b8c5900f23e64671401580760dbc68980151f4a396200ac36f0076344c03c8db71832305c03483bb075200540a482338a4e17a42c584e7109500561b7803b1a2601e46db8c19182e0eec1d48373002a0ec433890191ca601745ab8e4881af00ec1b780d71a2616fc0a490150e3608cc74e8e5884670dbc01d80d71a2601e46db85bf029240547c887b303c2149c60c8c1700d20eec1d485e90b16139c44684051c9208cc1f9467186de01a41dd83a90b16196c2738e5b11ee39222dfc36f01ae00ec2aa8d128af71d545f54551857e034a293c879029201a403c85270a11035e01d855101ae27740a440d781ae01a40048017039e23244128f39008a101442d809f086e40d446b455181ae01a41e785510292073c464882523f6011442d45518aaa035a297d0150291149e1b489ae8697252c168c42d12750aa643184391295035e01d80d7199e01e467188f31a3d035e075803b00f2338c69484b907720ec43d18d311a3e1364458406981ae00ec0348d2900f2102c1b782a91a2501a608180688553338c68f880f22ad08ce1b78c19182e0ee41d4837306e2127c25e907d1ca5035e03481c907720ea41b9837106de08cc60b8c191c920f5406b8e530ce21a5c24f876a81af0dbc1198e4901ae07247b7423381ae072402f87131d4a01a48338d9f021208cc8578d7a8467)) (q (ReplayFast.packedGroup 6 0x254431d82590a8a09a4120815d11c1060e04388a9059a252c02180150032253c0c1891b0d7a25442c58609066d0b3637391d884d3006435985ef06e60dc440887ad04d224e4306841309fe11742b8866082bb0c5c31d80190d66003c1b8836f076a057434c4259862e18ec15280190d66188c007837106de250c1cc82cd0ff21f445f685e3076a1a64470815d88ea163c20e815d1276120444541838dc20dcc1b78183001e09640b1836909b2162434285cc810f021c4a58347066e09c61b8860d04e10d1e4a1834702de02744784347810e252c19bc93904d310a421b8a18810f127c1b8836f0dce021c00c894f04d220e443182830842277219ac26f0c1617aa198c0af135a091a190c91905a6236a188c31706222462189c99512550bc60468a13107e10cc41242d78c1217fc04642cd8be214b431342bb850a0a441b142b591a625da14bc5ff0b15031e1b880c6847718242c5404f83b20d82007c23b0012003c527804f10920dbc38f8297047600240078a4f0096210c0b78a3e853b0dc430884128137262c4b382570852026c4ac42978476208209cc13914650a3e46a82e311f508ce1b98506827308cc09c4277960e077c89d426d8c361874378417b82f625a212bc98b10de10c44b3423b84762122046ca13011a10dc21a897a811b21ac0468872848f095c433824710c9095e12b8247085e255212bc963086a254a129c6e90dae0946057824984a209244b1843912d509464358873085a219a057c3b906e20ec41b7841d084202bc24c424d86e20dbc0578424849310c4217897a848f10ac213886a847708ec50e42418b260c8211dc54f106d00ee01d8019126501e600c8079134908ce16f82d511d90156145805483870cac119408d8866282a01ac08d0069062e0e681c2826f1bb409b41618d6e30520aec2410e05006632a801882ab475c316415187b62da2034c3ab09bd0156141906c805f13241a4401980d200540aa802f00aa054412d801882a305740348151002a05540178055117e095c2fe82ad02c222dc46b816b11f9058636088c280330064004800f002e2134360883c82bb01a400a8155005e01540a88251235900be0b0806902a208ec15a824702ba0dbc1cd800f00320e4c29c818b072a011426b837122ba010c03c88550c3a0cac246802f052d08ee034816102ba0024007836f072a0e4c309919e82c305741b7839502c221c40ae8045109105860b08079133a16fc813417b886221c20b0c155133105764a4815500d2054400a815d04ae14320aec06902a20574454883704b61d242fe88c9055a09320aec1550a1a00520aac06902a201e415b815511ee25442fe825b106d055603482b702a201e41dd83b1129228d4365853d0a8e40d42f985d5133a0cac61b85950b5a08ec451406980d2005401d8151125e1b04491815509ad055e08c804082ab00ec00a892f0d82248c03c89370912247c0aa843110c1055601d8079126e005449786c11246122448f8099101d054601d815102aa055c491892b02ba0aec48d854b077d0576495886102ba10d448e415d8146246a0abc155007605440ab8079126e16fc48f8161123a10ac430415582ba054403c83b906e20ec41b78155051e0a1c1958329064a08cc1a789831232228424c8605084a24044b782d916d505560aa8151056e03d41b2415586ae054415b82b102aa231a0a8c03b02f600540a886c11246056c419417b802a0544360815d00320024007801702b220f20a8c03b125e05644264079807600543498079117e237c0a886b5125e05ec12481631099092600a86b50492094c176836884a7005435a824906d20bfc00a86b511fa235c13688e704a6091a136c0150d6a149c46b4253856605ac45b417b80f200ec00a81510d6a24bc34988df008622fc0ae817b12260bec136829d0466094430788d71846299a124c25b109905ee156832505d60d9a0a8c079133e05440bd895f012e090e21b887682f701e401d8933002a1a4c46f817b04b621420bdc693002a01e446f8043007624cc0a88611046622fc156817b06d508ce1dd83b905220c9467a417b82c621420a8c079002a1a4c46f815102f6153c286417b802a01e4349817a82a301e400a869302a205ee51a850c82a322e447f882b00f2005434988df0a86143209bc28d0502096c055c16306d501e681a801500f202ac03484db114902ae4cd86b712ed01e60bd890500d2117c03c4087927e055c49c407980d226842a688a9206a05bc4784069807624ac47b891a8077005403486930d72207401d88f7129d01a603c89a5002a02ac3388339133e04dc4c780870b7e25b4034836f086210a41c9887712be153c04d8233029f05bc47f4137802a0ce405580870156005419c806906de1c7a055c0790156253c2a38a34815701e44cd80790156152c4a740ab80f23bfc4a786cb0bd223fa051c54b0bd901e600a86c5015604dc03c884b135e2b0c2ea883b029d01e609b80ab02ae054403c88f70b4625442df8ac30baa18e43278809107622a449c894310c624ec4848945054205f42fc80a30c320fd413583111d6901e60a88079130d054600a8601101205ec01d895b10e216fc47741378156005409b824302ae09240a8803b11ee25420a8c3bb07620dbc2df876f228a0d3431c815104a614dc0bd85ac82a30ec451a88f70a7a) (ReplayFast.packedGroup 6 0x11603c800f00ea03d402240999b7e39a43d18e44812f003c00a80090076171c07b8101010501e612c80790a86010a03cc25900f2025c046c015001200ec02186f913320a5c2df817a80f3096400a80090076025c37840198012005409c40179252446a004c009011a00640218079052e094a004c3a90776005400480990c1a160c03c809d011a0064021809f0dde0cac00780ab0ae6005c12a824523fe2c1c72b813a802f02ac0078159002e0d5407f86911146235c4678047035a10e414980a2802f003c1b7815f002e0ff412440ab801e093c17f8e98813300540048079011a006404f86ef06561874007837106de104c0818159013204cc37986a1083a092204fc08d0032002400a800f07760ee41b8861b0c061b4c0e18413020603ac0ac81331ed61bca046c015011a267c4cd8009056e1ba44e6408d802a01e44bf837106de027c4b6915d0119027e03c8015085a25fa046c43910ed01e6004801506e20dbc1628043052e027c14e808d133e21dc218896d0b7e10742648078811b00241628043002a0dbc0078393072a011c04689990012010c1b8836f013e0a7400c84c9083a00540078393072a011c046829702f5027e00a804306de003c1c98395008e023447d801500120b14021836f001e0e4c1ca8047011a027c05780ab049e0a3a057c99900321acc1b783930a5604ba055c01500120b14021836f001e0e54023809f052e058c16782e3002e0ff4055800f2272235a055c0af086202ac42c40af915a02ae0b7827104ad027e1b7800f07260e54023899b011b003c0b1825b0dda04dc2a1869d003201e44c78a37029e22e2004c0ab00120054056809f011a0062056c297008502ae0048015001e1b4c00c80ab048a093c47488d9015a0bb40dc8916815b02b406340ab8da600644af82b70656003c0558765015d027e04f899e818f0cac15b86d306cd023636c808c815f21dc21a897e8013002400a80790dd6010c14b86ed1162266204fc24312bd0026021800f04d20024046401785063cea004c0150012005c04f861b07760ee413786050de6194c1758009002e100a056c159001d028e42e885b02e221ba04dc37106de0bc4509808d12f6109c8ae896a812f151c02140458402228a00ac00f0012005c1b78043015a025c04d8045002a264c493854b01460e5c77f852e808b025c0568043001e0a8c02280af0cf20cc2057c097015a026c057812d0086003c1518047018e0aa415888a3001e019c10140c78136025c05791d70086003c1b98371061619ec3358287051200fc5d782270566086c02381d11f0902be021836f072a010c04b800f008a1b6c063409b801e0c0c057809b0dc60a2a057c00f02b2010c02382550109026e00781590606026c11383690dbe025c0568043010a003c022825081370c0c0078159007e026c1b482bb0bea020c03380dc8137025c056809b002a474c09e409b801e00fc021836f22ca0ec40568097077202bc04d40dd85520ae4451409b8dbe003c1778159012e010c1dc801700fe011404d80dd049a092204dc00f008a1b7c1818159020e19a433a809b0de504ce13e803f044e0d8a093c02d1001031e0568250813718841244097812e0b3404d826f001e019c06382850481031e0078043059a480404d806708de0c1c0ad80970dc20abc0638655213a14cc0078083146a154c285849f0022049c8a68d150816256a093c36f0f661ec47988799169a08ea064c00f0a9e148a04dc2cd00860a5c04e80970dca1b7415a80970dba1b9437086b3059a182c04e846f001e056c1848043052e02b41b8836f05a21924347863907260e54269852b008e026c04180c908420a0c13c40c987720ec424e830923aa039c485409b88ea00e4188800f02b60ee41b7822700ee09740838c390192049c211809b10261dec34d891906420b0a04dc7fd0ea20b4c150819f02f208cc112858f030604cc04d42d3916e27f445542d184de0eec1d485f50b0e0a1484e42cd88de010c14b8009002e26b404f42b5923a229c4974097812e003a159c00f010203e404242a986e6450a145c25b02a508ee18e8d08815b010c1b780ad04760a2c13e83fd052e1b244ef846904910a8e1b78394852f003c134c36f04d102b6021800f06de02b4134c045072902b630e8643015a20ba12cca350085092e07a82b084830dcc1b885f50cd6080a117c8cd10b610ac46541c3850e070a0c1c9a3125e235c489831105a61a645f8822e82c30acc672824a82bb083c826413d856a2672096c3130dee0052057c0af092502ae00780ab007502b61b983710669025e0ad897c810f3c947778d6680872524021812d010e025c05686cf052e00ea056c087015a24fa04bc91b127e254404b80ad92960aa449f836f086624e405682d0812f1afc00a86db129e04f416f88f1012e218c04e8435127104f635f80150db6253c0ae88151e0220443d6863b1d3624e40b090eb027a0264431416185420a8c45488630a9a46c20aec3b502c211d423c888b049a24ea096c087001e04b40ae818306561b343b2894900860b5c2c54183825a021c49f895112921b8c00a86bb23a6252a0aec12d001e091412788e111920bbc0dc8908825b253c00c812d0dae2522096c94f0032021c49f80af06961ba44a440879292021c454812d059a252c0c186b30dda1b8436a891b129e))))) (q (q (q (ReplayFast.packedGroup 6 0x455c12b87b084b3145c2b44257805a2ee48db83e71a41090e04b825722ae1ec4752824284af025c8ab85670b6a1ec475280e7005a2ee48db89f907ce35f2056c3cf20f6025c0568d270b3a33aa056c0ad1c0a0956261918f23bd02b68ab87b30eaa130c43e80ad1405094e51084d90b82288a128c33f15fd09361f391131d8e031a124c1850035091e2bf83ee84870f240168bb913f239ec0048d7e848305bc58440ad8216039c6c14097815a025c8a78cd4827b00b409e423b80fe288a119c6a309b21252117c109040e0eca004c00920c10896004887e842300242b54203801245ca0f9c0090c89070e00490de8193002476140c780120f0a00dc009003502b605680c70e2a469a063c0ad012e15c41e780c70386238c67085bd0191070e17b8cd08307281c6e640ad837a02b404b8cdf0386060c0fa83c50d0a196c670802d079e33e466e85b11765060e04b81828387025c0e18567079e2d6466e85b503060f14342858309ce25c20e1cce1125a33420dcc7b3033f1d547da417183b23cb209ec2150ac21e8206bc1d31f8503362dc8567241902b60b8819f027a05c404b8cdf005a334c06680ad19c216e406b8567079e04ec1f38ce3036f46dc90b40cd805a0f140e9809d19c216e40668ffa835b15248a4419f9f4e00420c1d05919b105c604b81fb027a05c40e9818301d6010415f89e305962cd42eb83250baa27bc13f89e504f2472a0c1c097010505c66698a0d06c104f604b813d03a641648578cd8827b1d2c6d040d188ca0dd204dc209029d025e080813d01fe025c04d80d10e9600740528bcb178e36840c18dc88137025c04d8c6d02e231e40a38c6901fe06dc0d68c7682e324b463480ff036e400c63b4097820203fc0b88077013631c4635819f18ee0f5404b41b798d62d1c5a58182833f05c403b809b18da06b40cf8c78835b0f240fb85b91ff6139c1bc85cb08f631ca0cfc17100ee026c636907f042a158439087552081060e45d855d03b600b41e787f321c61ecc3d88211036e42343cc85750aee3b5c18e915109d213d43f2865707f105ee0e58b5c82e304040684151895e120c77a83ee829f0afc55a9048822f07342b0820f03163b3476e87550e4e1dcc3ae87e715a23b148248447046e468c2cc811723760d048b840d181fe039c0684139a1ba04de3d987551f910346020813701a204e46c68d971b220b741b0413981a201040a7844302a236746d9865f07aa04e20a7c14f01a301040688d8d1b220d842218159029204ec6068d93229a057e40387b081a301040af814701a236720afc1471b5904ee2b3813a82b3197425d8f73229905461e7802d03963f5410487f70f822ad20a7c2f71b9103461ea83ed0f661ec43998ea501a104f61ea907b1b5904ee2db815082730fb43d984b5235504de6078041026e051c6da8d9d1b5a158410581cd08863f2a09bcc0f1b1a36646c8856120fe110c85041339fc23ef2067c0cf21ed04be32882ca825b110c4f8411f881612d487d40dd8afe0fb206bca4d19b503260648ed0818b009c22487810992035c7f2403d8f6200f43cc86170189035e084841500de3cbc87a40cd89ce0de4064c5cb08f6336a053c1d3013900f601383cf0f661ec43da8ea50f3218dc7568d9f018a43d401e817f063e029c0cc872d0eee1cf43eb851109ba1dd48848443023d031e66f916f19b902ee83d8dca815f112486b409ba136026a056c1c90139026e04d832d1b61027e85c911a8137027c66a887b0135027e04f8db3177e2eec05040ab83e647fa050c02507aa46145a283ed21c606440cc87b30f6206dc3aa8ea500de028418f872b03ae157487b85770aea18f42fb84eb0f92000c1fd908c813f027c04d85bd0792159c0fb85870147139c44a409f963636d204ec21516da3f0a04dc22b1b1902663339008812f0fb43d981b708ed024e33c83c5012607243b5902d077a11f203cc55d1da21e543c68ecd0ee2033437d40458d66135a021c41b16bd00ee0ca819b1c1100660f685c4802b156c05d8574801f044c88f4009815a002400a800f0076010c37a809704b2011431483a9077601e42c1826d06e20dbc5d786f30d4210741238373002a002401d8259008a18a41b8800f00861bd4758809707520eec03c85830772104c4c4810300322c1a021c09704b20054004803b008a18a41d483bb00f2003c2c1837107620dbc24f86d10136101420984c9099e010c29e85a90f16205c1b78098813702b40078871001e256c2158015001200ec24f809707520eec03c800f0b060dc41b7840b013610742648e4f1cc22fd48ef409b801e25a204bc00f00f23eea046c3cf23be42cc1c04045801e0054004803b011a1bc2007c259001e152c021400f86de010c1c9800f0086032403c8015001200ec1b8836f0b8e011404b809b052e107404f808300ce08bc04e8257014605b445540a393fa10ac4b5409f82b6003a04ec86510e610a4433409b808a026a04bc045013611d40228015001200ec2e3800f0b8216ec295849f0daa13240ad80970106102c07f809d07e61ecc3d8878f1d4a027c1b08e05209e380a04fc36f1da2393c42b8e88813b398c6d48e60812f01e400a800900761acc4af891d12b225744b085f7054a189c40683b4808b003c0218015001200ec2e085c7019201e41b78395012e0a7402280d71145) (q (ReplayFast.packedGroup 6 0xc2c1bb8d17241a1e320dfc0ad1dee3fda001c0eb0072000c2b383c5057233a402b81c31bea00b46ab90130e421ccc07d8d8f020a429c64440038572000c1e28009007206fc0808d16837f039408080390f46335a0bdc1cb0135000e15c8039000603ec0828c8902f6055c6cf87250f96073412882090746053c242804082f700e415c8003020a32242b383c500ae070c07d8d731b76077c14e8310800700b41ed80391986000c0bd8d18800700b41ed80390ace16d41858d1707ce46dc39f878d03961fdc10487210e461d54001879d06ee06fc1bf80cb1f3e03dc66b41578226055a15cd02f05710c2e016830a81ab07240f280d482a707ec0588567078a032407e85d71912070c4e9882311823de41a0815311890ae601c82b920ca37da15cc039062e00b41ed831d1b1e16d41e285670bce32248a487130f320ae41bf84171be90c762b383c500fa070c6fa85b5005a2fbc0e481eb01ab035464443179e6e0a8e01c8df3062e345401c83c901e636e401683db01fe32243fa87210e461ccc3aa879d054635c4004886d1cb90c5e01c902f1be50c4e2528d1e861746cc80942a99a2a419472f428fa41a0c4211dc23b05520044832823b855200e411d8d1900ae0f2407f81f701e63fec32d8dbd01ce139c303828f062508ee185823b01e600e48148c4c84770df41858397055216e401c823b00ae0f2407f81f701ce3fec32d84e70c0e0a3c09583131b7601046448b3522810c4e84f8311805a00e483589f91ae50c2e15485b9005a159c01c87d90616335c7f6878d1d4a46dc1f38d1701be404c661430b8fb216e42b38bad061300b401c8ea5236e41ac1f38d1685db21b468b42a980720aa46fb830920ca0bb2184c02d00720f240798d8f1fda1e34752906b13f237d40048d56860f06340da42eb8e6e1c944fc42a980720aa41758e5e8553089c2b38039136e102c1bb878d0f2e1e6438e886d202a399c17683e7055246da045c1df005a0f6c3fa820904a21c8439185630aca000c3aa878f0f3a06fc1bb9151057e1034204808a855300e42db8e73005a0f6c07f8c8903be0d041544169966e0bc200dc45b02d2100400d42f18bca116c2ec850485df0164047801a85db00e468c8ce905d7072c0cb802d07b64662154c2a90fe90b961c989e685c72c0c2d642d3976e0d82148c29105a6327216fc9b71a310b4e148819718fd0a460ca819b1bed09b60e68df284af0654617404f839e013a117c3bd045d09560e791f682ff28840bf8a22849b042c7a641bd8ace16dc2d441b7878a16dc126414789de102c88a40c5881a102417240a78ac20b4a046c44104ad00f615f88c080733e9c14883cf06fa06f40468135014e00e45c481b71a46440c06f8cc908862c7401e4039828e06f41be808d014e09b406285c300720f3c1be839504aa1fca062c291079e03147a38f70818b421414883cf09963d1c69c85bd018a0b5c90b8d3a85af0f9c531427d8d8e2c12136c1bd05220f3c52682cd036f06f41be80f7011904ee0508d24814f0df40de808d028e0a440538a4d1a560a441e78c5300f60b441488f471a660f1407e8be904fa34d42dc856707ce08940048b670eda20b415f8cc8814f0df40de808d028e029c14883cf02763d1c62a85c3044e06dc83d8c4e836f0a441be80fd036e315c2b383e7044a2d9c8e6876d072a241a0dbc02d052225c4273826c82770a445268c50814f0df40de808d028e0a441e78f4705ae41ec01680f71a4a170c04a8cfb014e349c2b3813b07ce06dc69442dda43234a216bc291079e293407b82cc85a742b406f8c42828f0a441be8147037a023407b905919d50b4683d8d22859b41ec69042c5a0f6349a15dc6910d2d00be01789fe85730f9c0168ea50f3201c46cf8207021216b41c18f9c856f159c23842b583c212ec786422f805a3a943cc8071045e367a159c8130d3d0abe0f4885285531d8c39342a5887a128c7b9911a8547073414b415f82be446a150c1951ab50a7639087330eaa0a5a069c0d30e410a5e0858550852b078c0ef8b068523016c1be80f305210a4e2778fc685233e9c046428f827602b4345428b936e3202142c3e7015a090c3458517211502b61f380ac85071d2c744427d805a029a13cd07b1c0502b6229856f018d023604b808d015909c614a829102523a7a046c58f011905fe26485cc815b05fc056809709863c9c50187b102163a9483f80eb199909b66238bb3014e312212dc5c109ad094613687f681a71ccc3aa80d2849b159c802417f820202b2046c02d0986280c8ef808d0216043c3d987b1049a1e3c75283771d5a101c0bf87e50fa6169437d424d926a455a119c25102920d0c1b040ad812e09c412680ad04b6025c13c87a31e4e34843d883e71d4a1e644fc8d9f22a23314084841508aa08cc24e4279815a096c2ed8271815a096c137c74b1a4909b60e582091fbd096e3a580971e8e455c3d88ea513f2096a126c4f7049909a625e849a84b7039c6c042578aca1dd2056d059015909563da8637004e40dc12d424d926a243a056c0ad012e095c3ec8d230b8600b412682551a4d096e3d987b10f1e1e641bc8fa10701095e04b8257219e313a12bc097219e130c501810b01ce318a126c56704ae2ee43d88d2123be04ec2638d2884870f9c0f9824c815b0f3c83d80ad0ace025c1218d230b6a) (ReplayFast.packedGroup 6 0x13e42768759038a174c109877d239106d60018d071b5638fc0e18e411912017c38c8ed30006102c2708411074639240da87588387000c02f87191da61d0c38b87910e263a9408983df00e608246f4885f1c7e15f464481331c9240ec0db4125807a025c09287d90792015c1ac806d0b6a000c2b3823903f204147fb868109fa13ec12181c2847300f409287d900da0a8c11c42b9812e044c1048729223d0a9e7528209223d0a8e08081248473025c1e4805706b216d4001856703860f9c0569113018e114477b8bfd050a19cc1b484c30466136458941c38e963c9c8608deb1c96003e104800e824b000c01e806d0b6a159c0e182390006025c2b38125078a1a142c184e7242104961ea8261024908e65fb823903aa0c2211cc3d5024b049404b41c3807a000c15c809707aa0a9c0e18239078a0f54176800923ee344c6608f2702160a8a176c3d523ee342c68981131e4e0a8e7b687d484730f140db867909ce192c1ea91f717ca342a0e1c0030572025c00183d5024b04940a9c4bd073d04968fb8d0880db00f400181c30472054c6f48e431b5608241768d690546341c0928e49068a131403642a380060a8a176c197000603b43328d0682a70bb401e80970472070c001830702a635b40858209223e1c847c8901501fe3432183c097000601f46aa83170216089409580ff01060e4c4de426183aa072c6734153832e130c0a94239838600f40018311047232246f48e431b560cfc0cb820904621d7c7c887330eaa0a5c6b4901501ce341a11cc00303860c44176803d012e0c1c11c8def1c3e35b419f8209145d08e602b831d044a130c18f819707e61ee444e823904c10c7e6f6830b1aa90c7618b8197063a386c17c8d60863b0f5411c875f113a1ccc3aa87b921760a5c6b543179bd60be46aa430780060c1a188c1d303960d82176c0e705d909861b0819704c10c1e15c803d012e1e9c183430b900e40820e1c7d9007a000c0e18003012e1e6c18342ed807a025c001830701d60bb2183cd0d05d7130c11e42b983aa2e42153d1f719ed00f6079803c8037006c22d83ff0a410a3e72f8e73186a399a046d015100e1c4a01ec0f701ea00f2026cb8301c6355a01ec08d191200f40d28033009a0a3c1538f371cbd0a9e0f59044851f346467481970163077c604404d991201ec026801100f602c20dac207056d013668c81d30099054e14783f281ab0824855408d81ee0232058c3071f1102368a7803d034a0232048c44308160a9a046ca5f0e96348a026c08d181100f60018567009a02441e281b50b6a00f468385e70006341c2b385b51bd203540a980b11c81054e00181531bd102c602f871301d6201c6b4403d836a0244001804d007a16d41e285670bce07541e2805f0e2e1e4415c403d87aa16d41e28567007a1a142d88582807b339c1e2856719ee077c1758d0b044a02c40648cc103f6175c01e42eb878a12a48a687b30f1e0ae61bc84e70c5d06d6001804d05d60244001804d036a408c38b8f910f221ecc1bc84e707aa06dc1f882b88123013418580031a0e37a40f080908617000c026830900061d2c3828dea86131d2c68442eb9bd20a8c68341b594be3432026c0f700f616e400182eb009a187c30d8b77182214c40da42eb800614ac17580111a0d0bae29580111a12037c08f8cc0809b089c01f8003072601340e1cd0720ca390a026c07b0b720bac0fa81c300990bae17582ed83aa017c38b87911fda1d2c72642eb80f6343467b84f303a63b240c68fa31c490ae659981488547411c721428f8f722274130c1cb1ff908ee0cd80c4838708641a88260823f110c08f40d399d206d46fb40cd99d22ae46ab40698ace0f9c03480c6818b074c604408d831a3e22013c4cb1279000e0138003020208ea001c08d004e039c01383c9000607dc32d80570b723fec3038227007e159c27d824309ce427c147408d81e6009e0698039004e335c00185670b7203345fb82b91a29009e00185670b7203345fb803901a634540e1803901a6009c06f8cc2804f034c01c8d170ace000c2dc80cd17ee08ec1ed8095189a009c68a8b790b1e404c08c87210e463f8c3c7879d06f20ddc8b4808d01890a3e6cf815700720c446dd40d38006159c2dc80cd17ee0a8a066c0d3051e00e40668d148573102c1848fcc819b00e420583770f1a1e6406682ec851f034c14742a390f608ea099c4b3187d034e075803901a6330c099828f847621ec0014133807232240698cc303d6000c2dc856701ee010403187131d4a0a3a069c00301a608ec09982a3007234540e1c0cd117904ce01c8c8910f6345c68a83d702320afc016813281a7070c01c8c8905460afc0e980f719ae042c06989f8854700e404480630e2603360668002838700e464480f7054600e404481c28547345c66b82eb214d070e01c81c320ce36ea0e1c8072001022e21d90988007000c15182b90072159c0458ce900ae0f240798d8f0972102c84190fb1bea10ec1f380c68117070c073800303860f2407980ff00ae0a8c2b3830b07ce031c21d803919120c5c18e8ba71756022a18ed09713f10c5e01c8bc51782022a185c0390006070c07982a30616052e016814a861735cc5c38dba853b17743a041c3800608ec2da82a3057200e42b381c308160ddc3c680df0612335a0e1c039198608ec2da85670816))) (q (q (ReplayFast.packedGroup 6 0x9c148811d1fda1e5c38e901501a5047672f90311bed036e32e8c410686042415e82e6804f001c001802701b6312c08e83d510f62ccc63e4115822604ca06dc02701b60d6400380030ace163c1f2844f229e2d04621811d0a563d842da851b111216a40c2876d00160e3c3f7817b188e02041718845103620b40bc81810a2a045440f87d703260c6a0bdc3e50ace146c2da85a911120614005838f0fde004c3b6844f188615f402a91cd18a2058608c8882823b009c003914f07aa2d64629407f83aa0eda017ca5f0021009e06d8007229e047400180271a1600945dc80f7012d009e0018225005e344c1ca88350982009c03f411da29e036c1ac80070ace0f9408e852b1ec216d428d84bf11120614005876d071e1fbc0b082070006159c2c7808105c6211440d882d02f2060430b8515103e1f5c0cc873b1125058628d83e506b212fc2da85671112061400580131ec2081c227857d00aa05ec1e8802502c105ee1d78cc7004a0fdc15f8ab5226d047608e914f01b6113c8148bd1199104768a780db000e04740d8808104ae207c1128ced136a34aa08ec5b920520d64695817b023a0094273820704e9068e02f87170f2228020c8c0251f2506162b385b522260f140638203089606da08ec17b044a002c22483e50ace444c1e290a30b5a1a9c28f811d0cfe18341ce847309123d220bdc2250026002c1f2856722260f142c1867f0cda2d4408ec5eb08320e747a4405587ca159c2dc91131ec2146c10c84bf00aa0e3c35381a3042e106477b855304b218aa06dc00701b604740bd818520ca06446528011228e32020c8c3e5194e146c25f86a3195a130400891631901061608e817b01b60cb40128f93002238047b08207137e0fdc775417b896a3c2408ec0db000e1d2c62783d5004a047469090291a463d841038161a26e3a945b7411d804a0f541f2811d1a463d8428d8207097e44dc35182dc823b00941ea8ecf0e1618dc75287b500e2081c15b8f0f1a51046e32e82a481b7001c00180db0236405438b86370a1e0e9464a411b9a12312c1ea8884813f027c1d240db800e000c184874b192a37ac19680108163046425190c281170094251911b21861ecc3da811b023a1e3c31b8377222210240cc8191216d02268238e5e80cb130c8b1403d87a2095200ec3392381001e00e80070116036c032844f034a022401e8057044a041464487d91cce05ec6fb403d807a01940d2801d0116113c06d800700ae0894044812b0f3e11340828057044a1f640858c89059602c46fa81df067e065c15f8a6514a6058452c4089820a32243ec8d571aea077c19f84f3032e08240ba85ab046101f668c86251a3d001e06d80650116113c00e81a5007a0614112845d000e0224167857d0d0a020c03e884f03c2208c18282f505fe20a44168831053617ec31e834505310226644808922921c4c398871b1d9a411414b8d74800f089468c8cc309e6042c0038b370206089464482cb057e074c46088830b02379c84e88eb10d202bc3f8418580ca022c227801d034a06d40818184836b34646ba8bc31ccd0616032801d0116036c22784f3191206140448ed8830b330c68b80b1a14e418c39a408b803a01940d281850fb2022c72f8df3032e03fc0588c888117036c0c283c900ca159c02b808b1f51061600e8065034a0aa40c280db003a01940d281b51a3235d418c805c836b41940c280db003a2e1c6614185803a01940d282a9003a01940d281851e6e34620c2c4f3205a13cc0da806501b6007401984b909c6070c0c280e919110616032801d07ca197468f86a3030a06f20dac4f3205a036c00e90831a2d036e00e8065034a00f46de80db0fb226dc6c740db80ca007401e81a51b7a419466b401d80ca071402b87d9034a00f41ea801d089e0414112812b01b6297c52e8213036a015c1128105075e130c3db8f66836b08942588be509ce06dc11983690369084e2278d5b061638220dac4d714d1036e01e8065003a071402b8225034a297c6e784a9034a113c3ec8d9500ae08946e78157054e11b200ec1c50fb201940d281b5042600743a58e011afe042c2618f270f7603fc3a28f671c61007603281a5042606d40e283c900121d2c73d84b1229a06d40e283c9001201940d282130e9639ec25880ed0ace015c7d4801d0fb20f94019803d0f623a943d480da84270bac0da40db89a60f5421d80570ace044c88f8487040e1a4c85185b70b6608cc1b48a6901b609220e2d14f00ca071422781a5007a07e41758cc902163c9c3d987b10f761e3c75287452076447c0db82091a6e33bc2be87d519fd07e61ea8b5919b9071603281a507aa06d43a581c505d6130c008869703c238020e2c2eb1a45070e00f82ee824b007c09241b587aa01940d2803d02631d2c5ac8dc6824b0614177406d92ca3fb2032c03d00da04940da810100c9032609891b880cb000c3ec8de90792015c6d58c071806159c71f806507ce03240638d6908a212e420581bf1c6e07240fc87bd04124554644406580061f646f480651c7e36ac72084a702263d9c3a08f311c7e1e1472041b58006341c6d585b50ace075402f871b0e263b3439881c31c8206d41e280c91ad20a5c2f38c88836b000c6d58d0703aa30146008e3f036a0b3c0ea805f0e323b4c38d8ecd0972102c270888d1c6e119c1d18441087e) (ReplayFast.packedGroup 6 0x1754318412f87ba0e3208dc003149103be0ec8c3481c7020c51440d596622c5c3618b2e81a7025c6d540cb8196073c00540d195d61adc5764007800e034406987e11b75026e593809b1651001e00390791b85034e25984a51b7103462638a07095e3712065c4bb095e073c69040c5818a129425d8df4818b37fc2578df28163276c4f6822913f502a651c8a3d0d6a28ea051cb2b16521ae4589409f93de278416c89e281371ad4595408b947628e43618a1a80e3284450b82d51459015625d84af10ea348201fcb0d04fa2c2a01dc62117fd009e7008ba519dd008e1a08b12803724345144013851e3462005cd150626345a004cb2b164e1af45894007900a060a001c00b01fe000c0098009000e009c6f4400780123224001801303a6002c02b8007044a39041e480fb03ee196c0778157166a35a409589a6800f002c07f8003002600240038c930046006a013c0130012000c003822b1925008e00580e7002600240018d691912074c15f8c0300160f240fb865b007603cc59a8e410256055c52c401b845637a2009c00b00ae159c1f280130036008c2da851b097e222401381848047002c07f8009000e002c009801b052206c42b3894100ae08941e490431912008c6308c9b18fe04640978f7b14a608245418f1d066602a429040238012001c00580130036159c4a080570792410c0978c89052206c41ce80550456355a00dc227007e01c2009c00b01fe002c009801b004500de20580d0804700dc2da83e50ace146c44480570792410c22a8023004f0a245d0401b8012322400580570792410c1f280130b6a159c8898f61040e10ec11381f71ff6196c01f801b09fa13ec32a8ba3224235c472e81d3029d004e00980091912001c04d8c9d09e6022c1488c7f03be009c7bd82090e8e05d204dc00b01fe002404d8c89000e0a4411580c51bed026e00580ff0117002c113803f00ae0f241f281f70cb607cc7fd90430076009c178400980160404004407180ae0f2482183e5044a159c2dc81f70cb6444c4e990190a3e2c02011c023006d002600580ff0011006e1e4856700ae0f9c06384510b6a444c0df401381fe002a004c013000e000c004874b1929002600983590016000c045803b0146002c1ac808b00760f242b3805707ce031c228843b015a00242da91131dee2ff41428673003608ac038401b84560d82004c00b06b2022c01d83c900ae02b40048013000e000c04d81b1072e006c04f819503be29e204fd0291bdd006e0e482cb0456006a04dce1f136a0d8201dc3c90ace015c1f380c7015a16e40fb91130075022e00980030116028c001809b013e2f5c5e98068814708ac6f5409b845637b2045c00b079207dc0518ffa80ff00945dc40698162022a00dcd55057e06c46f7819b13a2019c53a4013800e004c00583c900fe002401b801b0e9601a203fc0070026002c01380370362006c04d80cb03be01fc0cb80d30b6e30942688a7b00ce275a069c9db00ce29fa065cc8118ba057c641409b875e0d8462f82d307aa04640e580d4806f015c1e4904307ca159c7b085b5006d008e02b83c92086115c22c83e50ace16d428d911316023bdc0118bfc80ff32bc04d8c64804719cc0118ba280d30a2c653401b800e002c02b83c9208610ec009801b0b6e16d403f918480ab0afc54d403b80d2015200dc013004e006c00580570792410c21d83e506b2001c2b380cb007606c41ce807f155d032e1f285672226015c1e4904308a202b415b86a30b52062428f821b0bd60c9c33986f10c022ff203fc19516320b4c038c1590291006e0098007003616dc2da807f2309006e01380130016001c01089cf00ae0f2482183e50ace006c01dcf61006f146c038818705c5006e02b83c920860f942b381b102d22ff40f9801b006e0b8c1c389d51632066c15080b10075006e1f2801a80ff065458c803b05a6046c0a4407187ca146c25f838f0c9a123a02ac5871e1630ca013c0e70015008e1f2851f09ca059c171401380160d6402b83e50ace16e488983c903ee410c61981f30b0e181c345806901ce116c1ff84e707ca0bc47b0851b040e0e3c01182748017009c00380030016324c6838013032237a2009c0270016004c001887b1a0d004e01380070006002c64990291c85002e01380070ace0f9406985b50a3612fc444807f16f63134038844f030a330c00580130eda0e3c3f7822b19d215f402a8c891a2e0afc0b040819f7e3eac7f8407180fe009c68a8007189a00940698f61040e3efc3ca878d1d9a3a9437d80811412335c012912500e20e840e380cb01c6330a040c02700fe345403f802701a632240e98007189a00947b082071f7e1e543c68ecd1d4a3aaa03fc0d30b6a0f942b3851b111212fc003807f02f215f404082e30512211c0c2417981a6009c003887b03aa3d8410391a500be1c6c38b889d0f2225347df8df280ff034c2da83e50ace146c44484bf000e05e443d808100fe07ec4e9820282f3034c0138c8903d6001c8a48f61040e3aa48d2411d8cca37da069c027000e034c08e8c4d1a3205e467481cb05c231320bcc57d0476322208ec007023a40a4003802701a605e40d88291089e37dc6ba90150e263a94040881f2296089473341798afa32240f581a281a7009c00380d3189a40a468c40d381a6001c08ec02720ca3272069c0070f9e)) (q (ReplayFast.packedGroup 6 0x397468b805d0e361c643bf874301d20ebc32e87c70876023c0ec80da813701a400486b309aa001c009809b075e0d0c589809d1a423c4c3d98f310816264204eca29049e076456b409b81d20112034c0090026000c6e98dbb16863712022c009020e000c0048013008a1acc26a800700d2397468b8bb5013a1acc00190c903ea2b5c18182fb0b0a026c585817702d62ac204ec00303ea027458986b90f8d01a68b08d2105f2331a022c6b3000e336c6e98dbb00470f4c8af401380d20404009802300d2002402280030206322406580c903920882064c00302063224065869506860f1425986b3053e032458a40cb868612cc68e805d0e321d0c0a1810d23c901a601184b300121acc26a8069029a008c009806900121acc26a80cb0229032608980c914dd032e359800319120d0c25981670fb2000c0658ca0822b008c0098069191204cc08a8d14826704cc32e8eb2826712cc0018e631a3a10f432e87c68197044c3b0906f026501a607f80130046002435984d502c6000c0b086950966032c1a28df300d233a20b0c0031bf603fc68e805d0e321d0c713816082cf1a54065416380121acc26a80230966004c00181f5013a1a540b180ff1a39058e34a8bc302c303a46bc409d8d66032c59583391e2e471c343876704b901a65e686a48047004c00480031b821a541ee80231b1e000c0b08dc08047002400980031b821a5401187d918de00940018dc10ac22f52011c0031b821a541ee8cd7000602746e040138026008c0348227095e0024359816309ae04140a641638026008c0348227095e002435984d501fe0532011c0230d2a002400984af0d66000c26b8162825f1ee43d887eb0f5204ba0b1c6b3041e2e3a011c00900d2004c0018227095e1acc011810506d2369c1a08227043e082457440238006089c35984d501fe0da40118da680d300240098227095e1acc26b80e2802701a4080806902c60024359800302ce1a5426b84af0d66004a0b3c3d1095e33841f781130f761d1408181331a0501a60b180090d66000c26a8068829b0da41198b1280d312bc35980690d2a004a034c3d1095e01a47028cf31b32044c1f787bb01fe1d14620836080d301a425781710fb205340b7816682e30f4425783ef0f623a943d98f311a4e05c48858113223e07d40dd8ad680d305cc6708dcb179e1f640348c7882e3349c7a78d02829b05d40b887d91a4e340c089814d188105d61e884af02d105c61e884af1922315c6558343079207dc21e8113053a050a0b7c3d102d30fac3d88ea50ec1059e07f8c5682c70f44257915e822b3c1408a414d9e063d3a009c0cb16560ce478b86470d0d00260048013029a058c6fa83af00061c447354163802605340b180f91a2d058e009814d000639ac00488811be9056e0728d56829b03cc0a6869507ba056c0b0c20f01171584045887c81a30794068415b8012004c67482230299054610a88d0829b004c00480031bf6053468e414f84122ae40728d78829b000c08ed0150e263a94104904901df037c6bc40d59dea4372062c03f07a641ec6ff40a381ae0d82009c0f30012000c00980a3018a072c4d98c3081a33b7c02f40c5844633b2051ce0d22a634ba009c0130012000c25783d10146091c06240cb9656432458940c58006002400980a3018a0f4425783ef0f621ea43e180e5197d031600180090026028c34a83d10139030e0dc83ee81470f4425780a322c603f4681820902a1028e7438cf28027002400180130146030c4408d210afe240a061c0c51e1233b2051ce0d1a5e0ad473f40138012004c1e884af048e002400984af1e12255c675401380060154257916300231d2c702400981e603dc004400b843a017a004c00b0012004c0018d171a3a1a5400840098026002c35980091cba028c04a8c89095619742058ed48147004c00490651ccd0026004869507ba02762b08215207a022e3f68598802301ec0088a3c8013004c0018e6301de002464440138016000c0098add00220b3403d898500ab1d2c69340138016000c00480110026088c01fc74b1cfd004e03d898516c205c471a401180f61acc86486ab1e2e471c7e285d50116223c131400980161acc04a800880170044001800b189a345468e8d17087a0f840128561042a06ca005c87b00150046005852b0006004c008803f0e96313a01fcc31007e1ed2009c173002500fe0128b390139004e0088c57172a349c0348d2e80171acc001800900261acc001803f0015004e64480132052326464d8ca121da3132009c01303d63462005c00b15ba0fbc3d9878f1fda028c629400b847a0042004c00b00aa0d5c0018f170011028e0088d2b1a462e345c4806880ab0d5c0fa800b0006030a01fcc25095e12ec8148e7a801703fc001800b0146022c86480a88017028c0b38003043e002c864816301360314065805502c2085457d814d15f9002e001816714c21ac4355828d04fe177c59b8525035e161406a87af0392056c1828687007e0154005816f0239028e4d0800302ce05a40e4814f01a2134405140d1843e01540b0821515f61b1406841699dfe161459b86010c620d7c13f8b3b0619059e00181f506ae161459b86ab1ab22982061c997018626020b0ce63094a39aa004c4ab09a200220acc1591c8d057e4ed8a1b045a27ea0acd02f1a39053e35886ab04fe) (ReplayFast.packedGroup 6 0x1840848713045e19da062c0c501df3d8c73a40e38e361fac24b8ad30caa1bd43498802818b1c4c752871b092e415c42b8e44812739840998df2811f052473b8f631a3d005e079801680430984010403f9356289c218842b1472140c5124017807e005c674874b01ee33aa00bc0f7007e006c001808f15ba0b3401f801b011e000c56e84a907d61ec4752801700a9023e01f801b01ee000c68e8d171a2a10f468b83dd13e1005e00b820f01be4124662408d807242fa022c4a322ed00fe00d803f008a02340a44045807e011400d80031d0e023480e8e90811b133c049403f808a006c001803f1d0e031201fc0450036000c046901d007d02368a380458036000c0228dfb1bea47b46f980e51aae11141f08150808b2204001811d1cd500f60f0815c8037002c01e801b0202380c3a58df88037006c005803d008a33c45e180eb1ab9011601e800b003637e45b08e02807b006c005803d0f0601140808df2808b10f41ef87a4807b002c00d808f07a200f40468cd1096201140b48c46808b00e46738083144601141c88cee807b023c00d803d0016023425483d101fa0fac8348cea811b006c046808f80163e94674403d80160d8401e8083040a07b44f6404587a245ba01ec0450016052400d803d0072023467380e3011e311c0728bd1197d038e1b081ed01c5023e267808e81c733bc2778046807b006c0058ce9008a0d8401e815a808b002c00d8045011a43bc675408d83ba3cb2022cdf319d210f40ee83df104e018a01ec8070e261bf2005c045020203bc046800b01c6006c08a8c77007a315208ac3d1004a2ee40e587cd19bd023600580e301de006c1e8808d148a32e2046c0450036002c07e84cf052a0232077c1150036011400580e301de049c08083910106288a093c01b008a002c07180ef05710456005801b01c6011407783d116b20f4425483ef0f623a944208dd681df03ec07791471a7503be07784cf011e03ec01c91471a1d03be07d83d116b2451c699408d83fa0232071c2f70015023e1c88142811b12a456b400b808a006c815808d020236fc68d811303c2405400590f9027e1c4c64f874d1c8a3a9475c8be31cde069473a408da056011400d80fb1a3603940468d7680e704641ef81e1202a43e4389874d1d4a2f646cf807315a2156472282071cea3eb404740db89ee3b6c79240878ab6021a064c5e11a0d011e1b6820515b50116022801b008e39841ea80c9148a32a2064c3d5019237240898eed07d903261ea84a9229a1ecc7c880bf8072393c5ac90151d06038c692404780362d84023408f9d7239ba023c01b008a023c0238c9e811f0f7c21e89f11cea023c0d289b71cdd023e0a58e44808b006c0a6804481031a3451d40458192011400d83df1fba3262023c02501010116023801b011e032406d8db909ee01140d28e63017e0b045f14045808a397a06dc07523861ce472f40c9803610f41ef8ffe811f006c0478ab71c7d023e00d80c91eae023a064c01b07ae023e21e8ffe808f023c00d8047019200e45de8d08811f011c00d812703d2011c00d805f0e261e64356808e808f058402340c987a218ca023c1670036011c0d280c91a2a29ac68e40c983c6017c38d87130e32125c76980bf087a03241ef866f0816036a05fc0bf1cc5032621e83df0cde201c077404782ce0db427b8f631a32032408a80471641059e7b190db1899058e01c8e4e82c3006c0a6c4a90935050e2548b1e803b195400e406980d21f12093c1271a0d04ce7b18d14822b13c489a4007800e28a206dcdc11d46398a047c86d1c7d006e00d808f1c161c1c704401980320672047c01b011e036c52f8e8c8197042c7b340c989ee28c200dc01b01e6032c0478e0b19da032464181dd23f1032e065801b011e036c07d83d51a5a214c0f880fd160d043606080508197023c06d80ca81c701d48e140cb8e9639f2052d07b1cfd006e047801b1b26032c70580391bda06944718e0c80370294080801a81b70bdc047401b811e036c00d401583c613dc00a40db811e038c06d410783c613dc3ee40e38722134c4868b1e80370214269801a81b7025c01c8e4b04d23952052c08f014a382c6c98ced0192032e8698c82819300e46f681a523e63832052c08f014a37441ea82551a5902960478083014a03240658cdb21a63142065c1e910e903261c88a22814b00e47b18d0a813b07a42ad820f07c217243ff8ec51006215c56891a30b2e05f41748029064609ea047ce69205637d2034c49708ed01160cb874e804300e44298ce6802700840098009000601147358dbb1a2e37d41a2820b039e067c79e4045802600840228003011e01a41d78f130f7222748b0905519d901a60818068811f131c7848d2e80d3002401080450d66135426380e2808b002401080130006336c6e9901d1b2500860108101004203ac00980451a2e002403483af00ba1c4c398871b1d9a35cc047809b83b21542047c10b1b75011602280eb0041011600980090006011403483af0686458466384c70216107c789406982060082022ccdb1ba60f4c260915e8043004c00486b30006001c26a804500d2008472e80e70fb2326c0018e6b176a35cc07f83af0cba118c3de83e10cc5008607387d901fe00841d780a50686023c58982450e5d023e6c390c51965011600486b3000e004c02280690136)))) (q (q (q (ReplayFast.packedGroup 6 0x40ac68d40218052008201bc01f021900a60018223011d00860498009002e1acc00e85cd034a010c32c81e10d5d00762e880030b9d005e00b801d1a3e002468a840b0b82346c2dd80871a3900760f08009002e007429580210b8201ac7328c2b1cf205741f0820f0b1a102c02f888d0326063c38d87130e3213b444e87eb1d4a3b4c11b8ec515a200a418a8777102a1f5c28985970b3612842af869a80432e947308e6309ee172200ec5bb03c22e94732401785be073c5d280888013008400e8003002e002401b80fb01fa132c1b08047043e026467984c10e5d02660ec91dc808f0d846fd89b119d100de07980370042011c03ac74b19d5011e01080170d6600dc4488f08806f008467480211e6e37ca010c01d0006005c00480370042087c26584c104122bca010c0f3002e00dc010801d0012454c1f1874b003e030452f84c1173e348c1c88051230e294429f8682806f00740018037008e03ec07e821f042a32240fd81cd158d011e0798021002e007401b804700120f8c1c891870a160f8412f40478d66011c68c8d1500fa13cc0cb840b0a69011e04480df202a1c64769820f12ea02646ba4037803a005c07980031a3a00dc07e814f191100de0018d1d202a1c64769871b1d9a078473184b7081608240e083a308c1008601b804700720f5403a80fb004101d61ea808c808f00dc0798ce9003a000c01ec2231bf500de00e8003002e00f401b803901f603f41ea80471102037c5ba8b7119ee045c6604047807203ec07e8d11008e388201bc017003a00f407e8c89068203ec01b820f00ea215c865872680eb0344683403d803a000c01e8075043e03c201ec03d003a000c1ea803901be1c146848d11025a330201ec0f3003a005c001803c811f34748188e62807b037c047803d1a2a341c1798856807b405401e87130e323a9476988571ad20266221840b096e1182047c0991a3900f671f803d1cc5007600e80c5011e03241ea80fb04f1023e047801d002e031407d83d509820fa43d98f910e9602fa077c0390e96393a062c01d018a03241ea8cf1002e130415d40c9803a005c26083d51fa50316047801d002e454c260914d243e00e43a587b114b6343c69287a901be06941c88ccb1a7243c43e184cb1a59023e17b801c80e704bc1f740159a4e2e0400a401d811e03e4047801d1bf2005c07d8df30cb201ca047c01d19d20074040cfa51bf10076079801c80e701d43598080803b40ac68d81cf1a362e9473080eb1a36007c0608ba51cc20074265808f1c8a411c73781a500e60142047c05f0e26057416b8e7480e739d40c6858c808f0d0410480d0808740bc722401d9a3635dc0398e68802f03cc00e8043002e011c3a580f71a51011e00180f707aa0524440907b1d15005e023801d00860d640018017018a023c0648cf3124233ba064c0c901cb03f4071c1ad06c1032600883d30191033683d8e00819344643d9878f20f63fb470040c58072339c1ea8b2d0119011e00b801d00860d64023808f018a0f5407b8a5f05a1023e01983e30076133404740c58e0a0072023c01d0072011c1ea907b0191011e8a7801c8087010c02380c501ee380a062cb0f0039010e07a8042808f1d2c00e4043808600740238d3b10f221d2023c01d008600e428481e7018a011c68940c5808614240f388750039010e00e804305ee2c1a021c01d002e010c0628c1307aa1334060820515ae290c21a91bc818b0794062404383ce010c023c20515aa0e4427b8046818b1334060820515ae1f8c5214043803a010c01c80c5019303dc68440c5803a0384157409d81c241ea021c01d002e1334102809d04ee010a04ec1e3008712d456b401d81e60074021809d01fa039464480031bf60854066409d813a37ca047c3910712023c8c3409d9e6e33a2021c043003a03d406f8c890006347466183e116f22df408b404381ee03d402140999e6e398a047c41b0832146428e835301320552021cc8900860072030c33d00c1010e0f2804300c61c6c76680030316478a030c1930461010e06f800301c500de0018158803b005c00e814919d200dc07b8dfb07c237e42ad8df301be355c7db87131f3500de6748df9008600dc6f98781021233a46fc8f2b1bd100de6748df9006e010e0d2905b1bed00de07a8de907b604846ab8df91e0e322200ec017003a347c07a80371a3a0f841078d1b00860f8c64480610ab600cc82b87db0fbe1eac3c885970a160e2c1c882931a3100de07a8d1b0086069468c84ef0242330c644803700c303dc68a40378cbe110c01b40438192346a00ec08f022a00744408e74803b005c08a809d018a07a426680610e36125c44e87eb0086083c5698803003a08da021c3e31cc6112446e8c2700660f8c01d905b1ce2010c1c440e3910235e2062c0c501ea3222062c1e90cbe018438d8719092e3b4c82b80df1af2110c7a2409d818a07a403087131d4a027442b80f71cc502763898ea50e361fac44e809c818b031426681e900c20d6c07180ee813b391c6008c050139031664481e9018a018208acf37022a03dc73041159e6e005c0f48115034a04741ad8a2b0caa19f43448e5e823b322400b8f37022a07a402f871b1d9a069400b812120b62fac6ba4115822a0d6c515867d0125045664481e900c21c6c76681e9024204545f58d68822b1a8c26683db1e52) (ReplayFast.packedGroup 6 0x1ecc3dd878f0e8a022400f805100ee09cc080848a80a3000400f8b0f1a4a3fb41268d3303520144059814081132c3c0b1810100c5021e0448555010d005e00b8000810f0f5483d808681132c3c00080091b2d021e58780871b9203cc6924087961e040407b8cde810315b42078472808303b40204005800a000203fc36d14b627aa03aca5b112901ce085814080bf035c67b405586223f0a027c3d30986030a026c07b1015011e25a84c319b100a610489f48003013417b80470002013c63b804d00523c9c3d98f910202405462a404f8002011c026802901f61c1462a404d805204040264029808e017c02a8c710052013a02fc04f07aa12d47e9405580fe0bdc027c04700021d2c65440018002040402740018006000402380548003013c07f859d0001014e10589f1011611fc48a404f8006011c0298c57009a073c0278003008e014c62b805f1f221ecc03940538b3a0132027c003008e013c8a78c56809f014c07e804d008e013c09c8c48809f013c026405380a6011c62790dd0f660f4c0534053a03a0132027c227009e4672023d195008d013603f8047009a014c03a8c4518a2434462a407580a602447d28b531961014e0298c4518a2044c00189d918ad014e0298003204a1ecc3b490dd196501ae1088bb280a73a1c639404d80fe014c023804d00d61554622802918a901ae001806b188a315c79387b11d4a26e408580eb188501ae0019025165a1ecc86e8c791e2632ea026c04700fe0004026874b011d0136074800300d631c46278c63009a32aa035c003023e0202014d20f1da1000601480eb000100a600081010052000c03f8053008e021c00185551886311403a8c548053011c03f802918d6317c6248c91009b017408589cb0e2500a60268c43188a315c15f810b00510136026805d0e261cc438d8ecd0102076414b404d936231e2000c00101ce01fc023874b189e01340018088809b313c6458c71009a32aa000c07f008e1d2c6318c8b057e31c41ea810b005232ac0018ca903b601ac00080ce8053158410a802881233e9463b407f81ee03cc06f807e810f2fe4624407f808e014c03f8087011f313c044cfa51951021e2aa808680ff03cc03f4087823e310a03fc0df008e000c03f808198862634633407f800601544c6811f189d01563a58caa80a7014c08080470e963202029c047188e014c02387891909014e0238c47008e000c4c68c86808f021c0808089008e014c0a48081161e33c48b08d9680a7021c0808047011201541ea805300fd0156043808f0f02042402a408f808e0204047808910ea434c280408f99e6238c6784081810e0404023808f010e000c04083ed0f623a948a78ced22963d2a047c08f0202021a047c003010e011c0448b1b19e6366459690b11e260522044c0f7010f1d2c0238be117ba021c0508e02810f011c3a580031636381203fcced00fe3342040c3d307a23832033cceb168633ca026c1d922d9011e02381010099011e2aa8067161e2c6c023800321a6337a033c0f7009901561ea90c3113202047ac404d8e96013402a800301e6019c07380f301fe021c1ea84f71da233f43c687911d4a1ed49054087804a0f546d0804103da01e2026c74b00aa03cc58d804c80ab15543a5805500062e145c0813a808b011468540558f9e2c6c02a4081886a3d0203acf270af61eca039d1f5229901ae85e857b0e41019e8698dc880c700e4687404da1a6372a023d0d319c1010e25484c31ba100f6254889e806f1d6c06b4029948e26e2003c01d09aa001a013cac100ce27ca011c65f09ee3c9401187950746386200dc6b30b76006a011c4651e4900861f18391230e00cc092401983ca079c68d4015864a0ca4155401180723422004c0f3004203f400a802900ea005400c8027005200242e088910006008c0084029804203f400a80190042009c6f9840b001217040a484b70099009e01380fd0041009e013801500ea009c00c801507aa02340d2801123e61d2c7014027802a0204674402181ee008400a80e30051008600a8ce900420d8400189b11bf5008600a8021004e2c3c678402794ee21d2010c01506c233a46fc81dd004203dc6f940218cbe018c498871907463b4c7a2401981e600640138021002a33bc001892119e500a61ea8ceb01be024465f4019803203f40138021002a03cc0144019804e008400a801901f633bc9038cf0805333bc6788ceb07aa051c1f64019804e005452f83611c2200647004027802a00840798ce88043005401080e5002a00840138a5f0446384a013c0150042000c01383d5240e09e2013c05b1c2207bc0134021802a37dc00a803d002a000c82d8df8802b03dc0798014802f12bc039401581ea011c00a8003002e00a41ea8cfb0042349a014c705002d008609b83ec802b005c00480390086008403581a5072200dc894853b0052461c1e68853002901ae0708d09055e393a010c043002e002403581a5072200dc894853b01be461c1e683e3174a008458390ef075d008601080911995008632f8021054a227c08380a480d7027400b40478e96005a010c65f0041010e00b869100860bdc01440438d22005c17b8ba5136e34ca014c8751a49008675d82ae802f03cc0e58021002e00a40018d1d041e0f8400486b3003a158463a808b04a2142c34a8d071a2e0e441f191868053)) (q (ReplayFast.packedGroup 6 0x28e0008dbe814300046fc409d800237ea04cc0011be5025e0008d14812b000473040938002397a048c0011cc9023e0008d16811b0004736408b80023282044c0011cc5021e0008d8e80ff00046ba40778002370a03ac0011b7101b60008d7680d700046bc4067800235ca032c0011ae1018e0008d7a80bf00046304057800235a202ac0011aad014e0008df680a30004733404f800236f2026c0011ce5011e0008e40808b00046834043800238fa01ec0011bd100e60008e48806f000464c40358002328a018c00118dd00be0008c7e80430004674401780023462009c00116fd004678c878c801f00040078d1501e636e2007c00101ee040466b40059352295a000c021002e004c0088005026a0f5448684d3005e453c0188a5f006a04d41ea800f0006000483d8e851cfe03fc1c881131c6a29b419f8f83162100868a780170026004400283d5005e00c452f84c3006a000400283d507de1eec3a280170026003c001907b1d0a03fc0108e350196360a01ac039001e000c83d8e50805f003c001907b1c09005e8a780050022004c00b802f14be04040078003043e04d40008083041234d41c889f4805f00e41ea800f0006344408284c307d238843dd80eb0e8a032c6b74017801e000c0808cf280270044002813507aa0004009801700b6020c490804f011a130c0668391005d005e00280110026167400b402f84a6003a00bc3d5001e000c261806707de1ecc3aa80ff0145004e8a780110026041486e87b30eaa0152009c0050022004c09a80010106005c1c8800f0006087c8bf4017802200e41ea80dd19cd004e49081010b3a33ba008c02f0002003c3ec8011000600141ea803109860fa444a823d0f66139c69a87330eaa2ecc68180eb03a60a5c6664011805e005c000800f0fb2001409a83d5008e0fbc3d987b90f621d543c787eb1d4a004401980430b860e442b0821501ae26e40e385970b32042c08981110c820b0c2858779071620441f1801305f900463a58010802f00bc00283d50072130c1f787b30eaa000400787d9112a139c00b85c303522ecc02f83910aae2abc1588240802f00141ea892109860fbc3d88ea50002003c3ec80eb1372042c6644005a29e0012006c92501ad001601a8005001a025c1ea800f0006000401e80450722005c48684d30176003c001821f07aa41ec577820f1b21005e0008005001a025c01a803d008a0e440078003020a013410f80171b3212a41048aef04b62bc200bc00f0006087c00b8361006e447200bc001012e0e441ea820f002e014428481cd00a501461078001012e0e4400785c115e1013600781050006364c6e98139075d01161ea8101026100f601a8005001a025c00780030002338466d8cd1010612a4490911d041e33741c8812f144617046714035800a0034000800f0fb2336c0018ce1012e0f54254805707d21ecc3c78fed06f233741c881a90b8603ac557815702da2452006c00d000200248e283d50002003c00487d901ee00f4028400d8002003c00487d907aa03dc0188001001e00243ec80f7001a00f42e181a9012a01ec1ea83e90f661d543c7837706f2101427380c12112092c2a9805f0a1604f2006c001001e00243ec80f7000600346938d2f00da34d2006c001001e00243ec80f7001a34346848fed0e1e0112006c001001e00243ec83d5005a3fa46958d232216128c21e911b0f621e643d483810b22037c2438119199100161ea800f00060004006803307c600141c8838b006a013402b80bb0002003c3ec850b07aa41ec12f8d90809b04041ea800d07c60004019800507220e2c2858035001e0e2420c803b06b2000c670821518ea097c0e98cd119a6170c4a3806a806b00040198391009a0022002c00d07aa001401a813080af41ec66c4035801a001408081f8800b0f54000800f00121f6407b807b00660f8c01d8359003e03040028123006a06841a88165093e01461f487b30f1e010e7f683770816348a006c3d5001e000404b80090fb2010c07b8031001a41ec6844031801e000c162400d8002002400785c3035201ec001801f01823e240068031027a142c028922504c9014610a81c91f861d4c3ab84e70f22154c1bb84050dfd010e0078003000200243ec83d501ee41ec1d38d22801f0144007806500ed003e03183d500ee2c3c0008051044e002402b804307de1ecc3d887551d4a01d40d28b0f00a2003c04340578002018c5878075034a015c1418063000201dc58780510e963c9c3d880211d4a36040858ad080af000403180750722069403f810500ad01fe03b8b0f0002014411380090106130c0bf826e80eb015c07f807480af2c3c583806307aa01dc0008051044e002403f805700860fbc3dc889d011206940808f7f041e0a0a02bcb0f160e018c03b800100a2022c0d280570506083c06a8f7e80af018c1f1808b00fe015c5878b0700ee0f1c22480c70ab20f8c0008391230e142c1ea8b0f00a2130c79387b90f761fac3a280cb220a06940108d888117018c03f8089961e040452f874b1d0501fe0008051044e00240419129040a01fc1c889e680c72c3c0318b0f020203ba043c87d1d1d01de587800100a2089c004809714be375c0d28ddb0b3a014603b83d5010e014402d869123ed01de2aa8051961e0144678874b0202380a028c08702a6130c58780011e4e) (ReplayFast.packedGroup 6 0x40410f81d103fe020c7af40018002001c006800b141202ec007c40b01b5002e04a90db006d001e000800d000e002c008852b034a003c5c385e100ad003e2f0800e8017001c0008011001a002c00a84f71c463a5c3e240158e7201fa008c03d0129002e39c8092800f039c0038001001a089c041800b0122136400880288017089c041800b00b20f2c05680e901a2041c100833f05ca27942dd8015058e0d8c155828103563c74058400b80b20f2c05683e7044e069400d84b9001603a426c80d10d1a0da408f82c900e1006e04b80950e1a024a005c059079602b411380e901a2041c100833f13d2279400a86e5058e0d8c156809e800f039c00084d3001a089c041800b0122001c0d2801d00230d1450b80e906d1001e1138006801700041e5800d044e020c26986b30036002c02884ad00220e4c510401189a612b408989c107ca016400880d9018d00462cf8052800300341138011010a040401580eb003e0e540008035068a131450a869d00420e5411380850202009c01189bc8043033403680210175007e0068011020200ac075801f0065008e08580ef0046017a00fc44907ce09c41138085099202bc3c086a30836106409482870666007c01285b2806700d401980cd0176073c8fe4035814a00d401180c0805700341138011010a040422e80eb005612b426280a70086006c0464029814a3d8c06040118202004200ec08d0f4600e2008c01d01d600a400880cc80530034023801d01d600040148033868a4402013c029068a11d41138083000a04240948027061e0ccc194832f0d5202d405c89f3141e287c106826b0c82185439682b28053018c01c90670181009e0138345028a1d0439f8f911d4a367c87f8044804f009c01c4001844e020c3c0810301a216bc0008f5a803b011c00681a5003a033482380be803b089c04180eb07ce00cc01d81a5003a131401f80af083600a201fc05b018100a624f8227015e1e0420c8129050e0ccc00f811b004b0e14014401f88920f9c1e083ad0ade020200ec033034a089c041801f0092412c02580eb009a00744bc802503d2016c1a28a1b007e28a44f6836906021224054404d815e106c02a4049834a00cc1138083017a03ac0248f4900aa0074773802503d201341a28a1b145227b41b48301034e02a2026cf7700990156264878102520ccc029c20913ed012611380830092014c00e8ee7004a015402d89c31472042c312807e80b71c34026405582520ccc194815e80a713243c089d702520ccc19489f7045a285a023c053008e029c3d180b2808f0034113808308ba03ac033802b095a023c02381e91e51014e0068227010611740d280eb005612b4028c043014d00ae0958067001a00144e084d70d6600ac0054043811e1c34028402b8d66019c09589c10dce1b8437686d5138a271c4dd89c90bde0cfc19d9122804b089c00e807d1471008e0f491fc801b008c0808025001a001406740258046040400680cd00560094064402b80460034066802b034a01141ed802d01d601e4061402b819a1c1c00b4023801a008c04b8095003303fc00c40238056008c073803d970e01b2011c40b004500ae0068005019e003401e80cd081612e45c380c30056005c14987931da63e5c08b402b834a011420584b9005603440348f96805700b41ed802b04ce01ba01ec03d012a00dc012c02501f100f601e840b141202ec011c0ff0046034201eca09019100ae085811c804f41c46cf4021816e3c14039400d801a1554050400d804200140068555013a0154833905b007a069402940218aaa07745d280eb013100362aa800c801f024c0d28042801b00bc05b8886800b0014086800d001e001406f88810189003e002800f01be021a002c00f0b1e008407f80d7000a087c0138099041e03440718065067e03ea013c05b01f900162c7800f043e102c25c80d7004203fc06f83e101a20854078833f01ca038406e8561039a358c0138441087e16bc0028111021e158443e81191d9a3b741bd87270eba13e42768ec500c21f2401540f187c2045402a40d781ce008601081051e6e035a010c021044603c208ac561022900860078f370041041644080f081cb042c71b907515a1019e08580668123131425c8090802302cc833806c801f088c0078105004a0f84072400f801e041401283e10021047e22a8e95055504663ca87931d9a3b4c0e081c705b6119a082c1050232003607f800d01a1046608280fd02321f6404a80ff209e034208ec0e90185046607e8036808301040684105820a03c406bc40b06ee2e1c3ca80c31d9a035c08bc0e901a104567fa8e36821b003c02d810481bf03cc06f407983ae01e2011c1ed0045006e001801a80c3077c030400b844e002a083c227225100460088fbe820b037c11180c481bf088c0788fbf0f1a0f8406f80c30886405a07ec10101e103ee1678135021600142d7802680cf044c03340f181e2025a07cd0931f0d03c600780ef122a074c07640ef821603ac06140ed82060342072d17d20b9006611f80d08003000400c40e3800209b203ec00100f903860008baa81bb00045d340d5800239d2068c0011911033e0008d1c819b000468d40cb80023702064c001189903160008cd68187000466140c18002347a05fc0011cdd02ee0008c9e8167000472240a7800239a2052c0011ced))) (q (q (ReplayFast.packedGroup 3 0x1d3411581d70af213dc11f8f331836021c32c80d1040e06342de80ab00ed004600080030146003c00381a501a60f6c0168079047e0102007c0010016013c00180a300ea00361498795092e13bc31a400b8202000400280cb000f001c00080031f4a028a003c0c50003001c000800d0202003a000c00f020200043ec80ff000e002c002806b01a20274044810b067e12e43df8e22801f001c005800500d6033c085805d0e361c4c38c8ecd0e623b4c7118089013603b2005c0e700150036002808b14120222005c0eb000e00140678f370111001e0018001800e001400080d50112003c0064007800a000406a800d044e) (ReplayFast.packedGroup 2 0x1c0798000800f001c005800d1f4a08ac050400d8aaa002e11a80cc800f0004003800b001202ec7b1802e80171554003c00100261fec06680c9001201ec003800b002e06a42de8f8906ba3cfc7e2400b819a003404b400781ee000600280010196000400180a30aba003c003800b00ea00440188fbf0f2a)) (q (ReplayFast.packedGroup 1 0x1f3c0674007800a000c003800100121f6406780f7011203d420580d103d63ce2005c22b0139001e001800501aa0064002800301aa3e9406740038006) (ReplayFast.packedGroup 0 0x18005000e022c00580050006001c045800101e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26399 : (runProg 6 (evenMask 217) (s26399,get4 s26399 0) p26399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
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
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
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
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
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
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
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
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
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
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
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
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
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
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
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
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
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
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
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
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h7 h8 h18 h21 h34 h36 h38 h44 h56 h71 h74 h78 h82 h85 h98 h104 h108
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
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u18 (R u1 Z45 1) 18) 34)
  have u10 := (R u74 Z459 74)
  have u14 := (R u78 Z671 78)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s26399 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3866,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1145 u85 85),(R Z4829 u8 8),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u121 Z2109 121),(R Z6569 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2974 121),Z7674,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z4204,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R u91 Z1380 91),Z5324,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2401,Z6823,Z2401,Z2401⟩,⟨Z3202,Z7836,Z3202,Z3202⟩⟩,⟨⟨(R u78 (R u74 Z715 74) 78),Z4468,(R u78 (R u74 Z715 74) 78),(R u78 (R u74 Z715 74) 78)⟩,⟨Z1541,(R Z5598 u36 36),Z1541,Z1541⟩,⟨(R Z2589 u82 82),Z6989,(R Z2589 u82 82),(R Z2589 u82 82)⟩,Z3322⟩,⟨⟨(R u91 Z967 91),Z4670,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1788 u33 33) u36 36),Z6077,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2797,Z7385,Z2797,Z2797⟩,Z3613⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z3988 u8 8),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R Z1198 u71 71) u85 85),(R (R Z4861 u8 8) u36 36),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R Z2220 u108 108),(R Z6614 u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7703,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4252,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1399 27),Z5361,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2436 44),(R Z6861 u104 104),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3240⟩,⟨⟨Z754,Z4526,Z754,Z754⟩,⟨(R u27 Z1571 27),(R (R Z5775 u36 36) u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2639,Z7022,Z2639,Z2639⟩,Z3384⟩,⟨⟨Z1021,Z4726,Z1021,Z1021⟩,⟨(R u37 Z1880 37),Z6246,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2837,Z7438,Z2837,Z2837⟩,Z3649⟩⟩,⟨⟨⟨Z174,(R Z4026 u8 8),Z174,Z174⟩,⟨Z1233,Z4940,Z1233,Z1233⟩,⟨(R u37 Z2284 37),Z6709,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z3118 57),(R Z7771 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u74 Z602 74),Z4322,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u21 Z1467 21),Z5420,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u44 Z2452 44),Z6923,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3276⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R Z4566 u36 36),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨Z1621,Z5955,Z1621,Z1621⟩,⟨Z2684,Z7296,Z2684,Z2684⟩,Z3470⟩,⟨⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),(R Z4777 u8 8),(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨(R u101 Z1903 101),(R Z6317 u104 104),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2896,(R Z7466 u104 104),Z2896,Z2896⟩,Z3745⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),Z4080,(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38)⟩,⟨Z1251,Z5230,Z1251,Z1251⟩,⟨(R (R Z2351 u14 14) u38 38),(R Z6771 u104 104),(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,⟨Z3179,(R Z7805 u104 104),Z3179,Z3179⟩⟩,⟨⟨(R u78 Z699 78),(R Z4384 u36 36),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1515,Z5519,Z1515,Z1515⟩,⟨(R u121 Z2529 121),Z6944,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3304⟩,⟨⟨Z821,Z4620,Z821,Z821⟩,⟨Z1652,Z6021,Z1652,Z1652⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7344,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3547⟩,⟨⟨(R u18 Z1107 18),(R Z4800 u8 8),(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R u37 (R u7 Z1974 7) 37),Z6471,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨(R u121 Z2940 121),Z7637,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3876,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 (R u7 Z1151 7) 21),(R Z4835 u8 8),(R u21 (R u7 Z1151 7) 21),(R u21 (R u7 Z1151 7) 21)⟩,⟨(R u34 Z2122 34),Z6577,(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨(R u121 Z2978 121),Z7678,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z406,(R Z4214 u36 36),Z406,Z406⟩,⟨(R u91 Z1384 91),Z5337,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2414,(R Z6831 u104 104),Z2414,Z2414⟩,⟨Z3206,Z7840,Z3206,Z3206⟩⟩,⟨⟨Z724,(R Z4476 u36 36),Z724,Z724⟩,⟨(R u78 Z1545 78),(R (R Z5613 u36 36) u56 56),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R (R Z2593 u82 82) u98 98),Z7003,(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,Z3341⟩,⟨⟨(R u91 Z980 91),Z4682,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1813,Z6085,Z1813,Z1813⟩,⟨Z2803,Z7395,Z2803,Z2803⟩,Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3998 u8 8),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1202,(R (R Z4885 u8 8) u56 56),Z1202,Z1202⟩,⟨(R u44 Z2226 44),(R Z6626 u104 104),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z3089,(R Z7709 u104 104),Z3089,Z3089⟩⟩,⟨⟨(R u91 Z541 91),(R Z4276 u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1403 27),Z5370,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u44 Z2440 44),Z6871,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3257⟩,⟨⟨(R Z771 u71 71),(R Z4538 u56 56),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u91 Z1585 91),(R Z5848 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2646,Z7026,Z2646,Z2646⟩,Z3390⟩,⟨⟨Z1034,(R Z4740 u8 8),Z1034,Z1034⟩,⟨(R u101 Z1890 101),(R Z6262 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2853,Z7443,Z2853,Z2853⟩,Z3665⟩⟩,⟨⟨⟨Z187,(R (R Z4036 u8 8) u56 56),Z187,Z187⟩,⟨Z1237,Z4982,Z1237,Z1237⟩,⟨(R u101 Z2304 101),Z6720,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3138 121),(R Z7775 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z618,(R Z4332 u36 36),Z618,Z618⟩,⟨Z1496,Z5428,Z1496,Z1496⟩,⟨Z2464,Z6928,Z2464,Z2464⟩,Z3291⟩,⟨⟨(R u78 Z804 78),(R (R Z4576 u36 36) u56 56),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1628,Z5970,Z1628,Z1628⟩,⟨Z2688,Z7302,Z2688,Z2688⟩,Z3489⟩,⟨⟨Z1095,(R Z4783 u8 8),Z1095,Z1095⟩,⟨(R u101 Z1941 101),Z6326,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2906 u104 104),Z7476,(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3750⟩⟩,⟨⟨⟨Z296,Z4094,Z296,Z296⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5261,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2367,Z6781,Z2367,Z2367⟩,⟨Z3187,(R Z7809 u104 104),Z3187,Z3187⟩⟩,⟨⟨(R u78 (R u74 Z703 74) 78),Z4416,(R u78 (R u74 Z703 74) 78),(R u78 (R u74 Z703 74) 78)⟩,⟨(R Z1525 u14 14),(R Z5538 u56 56),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R u34 Z2547 34),(R Z6974 u104 104),(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3308⟩,⟨⟨(R (R Z878 u82 82) u85 85),(R Z4636 u56 56),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨Z1656,Z6040,Z1656,Z1656⟩,⟨(R u101 Z2732 101),(R Z7362 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3564⟩,⟨⟨Z1111,(R Z4806 u8 8),Z1111,Z1111⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6482,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2944 121),(R Z7652 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3882,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 (R u7 Z1160 7) 21),(R Z4842 u8 8),(R u21 (R u7 Z1160 7) 21),(R u21 (R u7 Z1160 7) 21)⟩,⟨(R u74 Z2162 74),Z6588,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2982 121),Z7682,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4224,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1389 91),Z5341,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2427,Z6837,Z2427,Z2427⟩,⟨Z3210,Z7848,Z3210,Z3210⟩⟩,⟨⟨(R u7 Z732 7),(R Z4500 u56 56),(R u7 Z732 7),(R u7 Z732 7)⟩,⟨(R u27 Z1554 27),(R Z5710 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2616,Z7007,Z2616,Z2616⟩,Z3359⟩,⟨⟨(R u18 Z992 18),Z4690,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨Z1854,Z6093,Z1854,Z1854⟩,⟨Z2817,Z7428,Z2817,Z2817⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4006 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1222 u8 8),(R (R Z4890 u8 8) u56 56),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 Z2233 44),Z6657,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z3100,Z7719,Z3100,Z3100⟩⟩,⟨⟨Z560,Z4290,Z560,Z560⟩,⟨(R u91 Z1424 91),(R Z5399 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2444,Z6875,Z2444,Z2444⟩,Z3262⟩,⟨⟨(R Z775 u71 71),Z4546,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u91 Z1592 91),(R Z5858 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2656,Z7030,Z2656,Z2656⟩,Z3441⟩,⟨⟨(R Z1038 u82 82),(R Z4750 u8 8),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u101 Z1894 101),Z6277,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2857,Z7457,Z2857,Z2857⟩,Z3689⟩⟩,⟨⟨⟨Z191,(R Z4044 u8 8),Z191,Z191⟩,⟨Z1242,(R (R Z5017 u36 36) u56 56),Z1242,Z1242⟩,⟨(R u101 Z2313 101),Z6726,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3150 121),Z7785,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R (R Z640 u5 5) u14 14),Z4346,(R (R Z640 u5 5) u14 14),(R (R Z640 u5 5) u14 14)⟩,⟨Z1501,Z5447,Z1501,Z1501⟩,⟨(R (R Z2482 u104 104) u108 108),Z6934,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3296⟩,⟨⟨Z812,(R Z4588 u36 36),Z812,Z812⟩,⟨Z1640,Z5986,Z1640,Z1640⟩,⟨Z2693,Z7306,Z2693,Z2693⟩,Z3510⟩,⟨⟨(R u21 Z1099 21),(R Z4787 u8 8),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1960 37),Z6450,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2911 u104 104),Z7480,(R Z2911 u104 104),(R Z2911 u104 104)⟩,Z3784⟩⟩,⟨⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),(R Z4108 u56 56),(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5313,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u78 Z2374 78),Z6787,(R u78 Z2374 78),(R u78 Z2374 78)⟩,⟨Z3194,(R Z7813 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u78 Z707 78),(R Z4432 u36 36),(R u78 Z707 78),(R u78 Z707 78)⟩,⟨(R u78 Z1532 78),(R (R Z5547 u36 36) u56 56),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u18 Z2554 18),Z6979,(R u18 Z2554 18),(R u18 Z2554 18)⟩,Z3312⟩,⟨⟨(R u18 Z901 18),Z4650,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6065,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2753,(R Z7371 u104 104),Z2753,Z2753⟩,Z3574⟩,⟨⟨Z1115,(R Z4813 u8 8),Z1115,Z1115⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z6491,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨(R u57 Z2948 57),Z7659,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3976 u8 8),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1183,(R Z4853 u8 8),Z1183,Z1183⟩,⟨Z2207,Z6600,Z2207,Z2207⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7697 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u78 (R u74 Z498 74) 78),Z4242,(R u78 (R u74 Z498 74) 78),(R u78 (R u74 Z498 74) 78)⟩,⟨Z1394,Z5352,Z1394,Z1394⟩,⟨Z2432,(R Z6857 u104 104),Z2432,Z2432⟩,Z3233⟩,⟨⟨(R u7 Z739 7),Z4512,(R u7 Z739 7),(R u7 Z739 7)⟩,⟨(R u27 Z1564 27),(R Z5747 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2623,(R Z7012 u104 104),Z2623,Z2623⟩,Z3376⟩,⟨⟨(R u18 Z1003 18),(R Z4712 u56 56),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R (R Z1868 u98 98) u108 108),Z6100,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R Z2830 u56 56),Z7432,(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3642⟩⟩,⟨⟨⟨Z141,(R Z4014 u8 8),Z141,Z141⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z4898 u8 8) u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u44 Z2242 44),Z6693,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3105,Z7723,Z3105,Z3105⟩⟩,⟨⟨(R u44 Z584 44),Z4308,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u91 Z1429 91),(R Z5412 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 Z2448 44),Z6882,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3268⟩,⟨⟨Z784,(R Z4556 u36 36),Z784,Z784⟩,⟨Z1606,(R Z5871 u56 56),Z1606,Z1606⟩,⟨Z2679,Z7034,Z2679,Z2679⟩,Z3447⟩,⟨⟨(R u21 Z1044 21),(R Z4772 u8 8),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1898 101),Z6306,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2889,(R Z7462 u104 104),Z2889,Z2889⟩,Z3694⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4060,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1246,Z5210,Z1246,Z1246⟩,⟨(R u101 Z2322 101),Z6730,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3172,Z7795,Z3172,Z3172⟩⟩,⟨⟨(R u78 Z648 78),Z4364,(R u78 Z648 78),(R u78 Z648 78)⟩,⟨Z1507,Z5494,Z1507,Z1507⟩,⟨(R (R Z2487 u104 104) u108 108),Z6940,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3300⟩,⟨⟨(R u78 Z817 78),Z4600,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1647,Z6006,Z1647,Z1647⟩,⟨Z2700,Z7338,Z2700,Z2700⟩,Z3524⟩,⟨⟨(R u21 Z1103 21),(R Z4793 u8 8),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 Z1970 37),(R Z6461 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2933 121),Z7485,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3799⟩⟩,⟨⟨⟨Z393,Z4194,Z393,Z393⟩,⟨(R Z1355 u82 82),(R Z5317 u36 36),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2388,Z6791,Z2388,Z2388⟩,⟨Z3198,(R Z7817 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u78 Z711 78),Z4448,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R u78 Z1536 78),Z5575,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u34 (R u18 Z2561 18) 34),(R Z6984 u104 104),(R u34 (R u18 Z2561 18) 34),(R u34 (R u18 Z2561 18) 34)⟩,Z3316⟩,⟨⟨Z936,Z4662,Z936,Z936⟩,⟨(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R Z6069 u104 104),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1735 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨(R Z2778 u38 38),(R Z7375 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3591⟩,⟨⟨Z1141,(R Z4820 u8 8),Z1141,Z1141⟩,⟨(R u57 Z2076 57),Z6510,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2952 57),(R Z7664 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),Z3868,(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,⟨(R (R Z1146 u82 82) u85 85),(R Z4831 u8 8),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z2112,(R Z6570 u104 104),Z2112,Z2112⟩,⟨(R u121 Z2975 121),Z7675,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z4206,(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨(R u91 Z1381 91),Z5328,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2403,Z6824,Z2403,Z2403⟩,⟨Z3203,Z7837,Z3203,Z3203⟩⟩,⟨⟨(R u78 (R u74 Z716 74) 78),Z4470,(R u78 (R u74 Z716 74) 78),(R u78 (R u74 Z716 74) 78)⟩,⟨(R u78 Z1542 78),Z5601,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R (R Z2590 u82 82) u98 98),Z6990,(R (R Z2590 u82 82) u98 98),(R (R Z2590 u82 82) u98 98)⟩,Z3326⟩,⟨⟨(R u91 Z971 91),Z4672,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1791 u33 33),Z6078,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2800,Z7386,Z2800,Z2800⟩,Z3614⟩⟩,⟨⟨⟨Z88,(R Z3990 u8 8),Z88,Z88⟩,⟨(R Z1199 u71 71),(R (R (R Z4864 u8 8) u36 36) u56 56),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R Z2221 u108 108),(R Z6618 u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3052,(R Z7706 u104 104),Z3052,Z3052⟩⟩,⟨⟨(R u27 Z522 27),Z4256,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1400 27),(R Z5363 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2437,(R Z6862 u104 104),Z2437,Z2437⟩,Z3245⟩,⟨⟨Z757,Z4528,Z757,Z757⟩,⟨(R u27 Z1572 27),(R (R Z5783 u36 36) u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2641,Z7023,Z2641,Z2641⟩,Z3385⟩,⟨⟨Z1022,Z4728,Z1022,Z1022⟩,⟨(R u37 Z1885 37),Z6249,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2839,Z7439,Z2839,Z2839⟩,Z3651⟩⟩,⟨⟨⟨Z180,(R Z4028 u8 8),Z180,Z180⟩,⟨Z1234,(R Z4962 u56 56),Z1234,Z1234⟩,⟨(R u37 Z2285 37),Z6715,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3132 121),(R Z7772 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u74 Z605 74),Z4324,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1470,(R Z5421 u36 36),Z1470,Z1470⟩,⟨(R u44 Z2453 44),(R Z6924 u104 104),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3277⟩,⟨⟨(R (R Z801 u8 8) u14 14),(R Z4568 u36 36),(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨Z1622,Z5965,Z1622,Z1622⟩,⟨Z2685,Z7298,Z2685,Z2685⟩,Z3472⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4780 u8 8) u56 56),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1904 101),(R Z6318 u104 104),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2898,(R Z7467 u104 104),Z2898,Z2898⟩,Z3746⟩⟩,⟨⟨⟨(R (R (R (R Z272 u2 2) u5 5) u14 14) u38 38),(R Z4084 u36 36),(R (R (R (R Z272 u2 2) u5 5) u14 14) u38 38),(R (R (R (R Z272 u2 2) u5 5) u14 14) u38 38)⟩,⟨Z1252,(R Z5237 u36 36),Z1252,Z1252⟩,⟨(R (R Z2353 u14 14) u38 38),Z6773,(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,⟨Z3180,(R Z7806 u104 104),Z3180,Z3180⟩⟩,⟨⟨(R u78 Z700 78),Z4398,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1518,Z5526,Z1518,Z1518⟩,⟨(R u121 Z2532 121),Z6945,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3305⟩,⟨⟨Z823,Z4624,Z823,Z823⟩,⟨Z1653,Z6026,Z1653,Z1653⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z7345 u104 104),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3550⟩,⟨⟨(R u18 Z1108 18),(R Z4801 u8 8),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u101 Z1995 101),Z6474,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2941 121),Z7638,(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3879,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 Z1152 21),(R Z4836 u8 8),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u44 (R u34 Z2128 34) 44),Z6578,(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,⟨(R u121 Z2979 121),Z7679,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z429 u10 10),(R Z4216 u36 36),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u91 Z1385 91),Z5338,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2415,Z6833,Z2415,Z2415⟩,⟨Z3207,Z7842,Z3207,Z3207⟩⟩,⟨⟨(R u7 Z726 7),Z4478,(R u7 Z726 7),(R u7 Z726 7)⟩,⟨(R u78 Z1546 78),(R Z5634 u56 56),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2594,Z7004,Z2594,Z2594⟩,Z3351⟩,⟨⟨Z985,Z4684,Z985,Z985⟩,⟨Z1814,Z6086,Z1814,Z1814⟩,⟨Z2804,Z7423,Z2804,Z2804⟩,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4000 u8 8),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1203,(R Z4886 u8 8),Z1203,Z1203⟩,⟨(R u44 Z2227 44),(R Z6627 u104 104),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z3093,(R Z7710 u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u91 Z544 91),Z4280,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1404 27),Z5371,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 Z2441 44),Z6872,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3258⟩,⟨⟨(R Z772 u71 71),(R Z4540 u56 56),(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u91 Z1586 91),(R Z5849 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2647,Z7027,Z2647,Z2647⟩,Z3403⟩,⟨⟨Z1035,(R (R Z4747 u8 8) u56 56),Z1035,Z1035⟩,⟨(R u101 Z1891 101),(R Z6263 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2854,(R Z7453 u104 104),Z2854,Z2854⟩,Z3666⟩⟩,⟨⟨⟨Z188,(R Z4038 u8 8),Z188,Z188⟩,⟨Z1238,Z4988,Z1238,Z1238⟩,⟨(R u101 Z2307 101),Z6722,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3142 121),Z7782,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z630,Z4336,Z630,Z630⟩,⟨(R Z1498 u85 85),Z5429,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2465,Z6929,Z2465,Z2465⟩,Z3293⟩,⟨⟨(R u78 Z805 78),(R Z4580 u36 36),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1629,Z5971,Z1629,Z1629⟩,⟨Z2690,Z7303,Z2690,Z2690⟩,Z3491⟩,⟨⟨(R u21 (R u18 Z1096 18) 21),(R Z4784 u8 8),(R u21 (R u18 Z1096 18) 21),(R u21 (R u18 Z1096 18) 21)⟩,⟨(R (R Z1957 u98 98) u104 104),Z6327,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R Z2908 u104 104),Z7477,(R Z2908 u104 104),(R Z2908 u104 104)⟩,Z3754⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4096,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5269 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u78 Z2368 78),Z6782,(R u78 Z2368 78),(R u78 Z2368 78)⟩,⟨Z3188,(R Z7810 u104 104),Z3188,Z3188⟩⟩,⟨⟨(R u78 (R u74 Z704 74) 78),Z4422,(R u78 (R u74 Z704 74) 78),(R u78 (R u74 Z704 74) 78)⟩,⟨Z1527,Z5540,Z1527,Z1527⟩,⟨(R u18 Z2548 18),Z6976,(R u18 Z2548 18),(R u18 Z2548 18)⟩,Z3309⟩,⟨⟨(R u18 Z894 18),Z4640,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1657,Z6042,Z1657,Z1657⟩,⟨(R u101 Z2734 101),Z7364,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3566⟩,⟨⟨(R u18 Z1112 18),(R Z4807 u8 8),(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6485,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2945 121),Z7654,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3883,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 (R u7 Z1162 7) 21),(R Z4843 u8 8),(R u21 (R u7 Z1162 7) 21),(R u21 (R u7 Z1162 7) 21)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6590,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7683,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u78 (R u74 Z486 74) 78),Z4226,(R u78 (R u74 Z486 74) 78),(R u78 (R u74 Z486 74) 78)⟩,⟨(R u91 Z1390 91),Z5345,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2429,(R Z6848 u104 104),Z2429,Z2429⟩,⟨Z3211,Z7850,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z733 7),Z4504,(R u7 Z733 7),(R u7 Z733 7)⟩,⟨(R u27 Z1558 27),(R Z5734 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2618,Z7008,Z2618,Z2618⟩,Z3372⟩,⟨⟨(R u18 Z1000 18),Z4700,(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z6094,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2824,Z7429,Z2824,Z2824⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4008 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1223 u56 56),(R Z4891 u8 8),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u44 Z2235 44),Z6665,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R Z3101 u108 108),Z7720,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z565,Z4292,Z565,Z565⟩,⟨(R u91 Z1425 91),Z5401,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2445,Z6876,Z2445,Z2445⟩,Z3264⟩,⟨⟨(R Z776 u71 71),Z4548,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u91 Z1596 91),(R Z5863 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2662,Z7031,Z2662,Z2662⟩,Z3443⟩,⟨⟨(R Z1039 u82 82),(R Z4769 u8 8),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u101 Z1895 101),Z6282,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2858,Z7458,Z2858,Z2858⟩,Z3690⟩⟩,⟨⟨⟨Z192,(R Z4046 u8 8),Z192,Z192⟩,⟨Z1243,Z5196,Z1243,Z1243⟩,⟨(R u101 Z2316 101),Z6727,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3155,Z7786,Z3155,Z3155⟩⟩,⟨⟨(R (R Z642 u5 5) u14 14),Z4348,(R (R Z642 u5 5) u14 14),(R (R Z642 u5 5) u14 14)⟩,⟨Z1502,Z5457,Z1502,Z1502⟩,⟨(R (R Z2483 u104 104) u108 108),Z6935,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3297⟩,⟨⟨(R u78 Z814 78),Z4592,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1642,Z5993,Z1642,Z1642⟩,⟨Z2695,Z7332,Z2695,Z2695⟩,Z3517⟩,⟨⟨(R u21 (R u18 Z1100 18) 21),(R Z4788 u8 8),(R u21 (R u18 Z1100 18) 21),(R u21 (R u18 Z1100 18) 21)⟩,⟨(R u37 Z1961 37),Z6457,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2929 57),Z7481,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3786⟩⟩,⟨⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),Z4112,(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5314,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2376,Z6788,Z2376,Z2376⟩,⟨Z3195,(R Z7814 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u78 (R u74 Z708 74) 78),Z4436,(R u78 (R u74 Z708 74) 78),(R u78 (R u74 Z708 74) 78)⟩,⟨Z1533,(R Z5568 u56 56),Z1533,Z1533⟩,⟨(R u34 (R u18 Z2557 18) 34),Z6980,(R u34 (R u18 Z2557 18) 34),(R u34 (R u18 Z2557 18) 34)⟩,Z3313⟩,⟨⟨(R u18 (R (R Z904 u2 2) u17 17) 18),Z4652,(R u18 (R (R Z904 u2 2) u17 17) 18),(R u18 (R (R Z904 u2 2) u17 17) 18)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6066,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2771,(R Z7372 u104 104),Z2771,Z2771⟩,Z3575⟩,⟨⟨Z1135,(R Z4815 u8 8),Z1135,Z1135⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z6492,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2949 57),(R Z7661 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z3982 u8 8),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1195 u71 71) u85 85),(R (R Z4855 u8 8) u56 56),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨Z2214,(R Z6605 u104 104),Z2214,Z2214⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7699,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u74 Z501 74),Z4244,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1395 27),(R Z5353 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2433,(R Z6858 u104 104),Z2433,Z2433⟩,Z3234⟩,⟨⟨(R u7 Z742 7),(R Z4516 u36 36),(R u7 Z742 7),(R u7 Z742 7)⟩,⟨(R u27 Z1565 27),(R Z5748 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2626,(R Z7013 u104 104),Z2626,Z2626⟩,Z3378⟩,⟨⟨(R u18 Z1005 18),(R Z4716 u56 56),(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R (R Z1869 u104 104) u108 108),Z6233,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R Z2831 u56 56),Z7433,(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3644⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),(R Z4018 u8 8),(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨Z1229,(R (R Z4899 u8 8) u56 56),Z1229,Z1229⟩,⟨Z2276,Z6698,Z2276,Z2276⟩,⟨(R u57 Z3106 57),Z7724,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z586 u10 10),Z4316,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u91 Z1430 91),Z5415,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2449,Z6883,Z2449,Z2449⟩,Z3270⟩,⟨⟨Z787,(R Z4560 u36 36),Z787,Z787⟩,⟨Z1614,Z5918,Z1614,Z1614⟩,⟨Z2680,Z7035,Z2680,Z2680⟩,Z3449⟩,⟨⟨(R u21 Z1046 21),(R Z4773 u8 8),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u101 Z1899 101),Z6313,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2890,(R Z7463 u104 104),Z2890,Z2890⟩,Z3696⟩⟩,⟨⟨⟨Z247,Z4064,Z247,Z247⟩,⟨Z1247,(R Z5212 u36 36),Z1247,Z1247⟩,⟨Z2325,Z6764,Z2325,Z2325⟩,⟨Z3173,Z7796,Z3173,Z3173⟩⟩,⟨⟨Z657,Z4368,Z657,Z657⟩,⟨Z1509,(R Z5495 u56 56),Z1509,Z1509⟩,⟨(R u57 Z2490 57),Z6941,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3301⟩,⟨⟨(R u78 Z818 78),(R Z4608 u56 56),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1648,Z6014,Z1648,Z1648⟩,⟨(R u37 Z2703 37),Z7339,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3525⟩,⟨⟨(R u21 Z1104 21),(R (R Z4795 u8 8) u56 56),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 (R u7 Z1971 7) 37),(R Z6462 u104 104),(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨(R u121 Z2934 121),Z7486,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3810⟩⟩,⟨⟨⟨Z396,Z4196,Z396,Z396⟩,⟨(R u27 Z1377 27),Z5320,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2389,Z6792,Z2389,Z2389⟩,⟨Z3199,Z7833,Z3199,Z3199⟩⟩,⟨⟨(R u78 Z712 78),(R Z4456 u56 56),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u78 Z1538 78),(R Z5582 u56 56),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2568,Z6986,Z2568,Z2568⟩,Z3317⟩,⟨⟨(R u27 Z941 27),Z4664,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R Z6070 u104 104),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38)⟩,⟨Z2790,(R Z7376 u104 104),Z2790,Z2790⟩,Z3593⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R (R Z4822 u8 8) u56 56),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u57 Z2083 57),Z6518,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u57 Z2953 57),(R Z7665 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3874,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1147 u82 82),(R Z4832 u8 8),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z2117,(R Z6571 u104 104),Z2117,Z2117⟩,⟨(R u121 Z2976 121),Z7676,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z4208,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨(R u91 Z1382 91),Z5334,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2404,Z6826,Z2404,Z2404⟩,⟨Z3204,Z7838,Z3204,Z3204⟩⟩,⟨⟨(R u78 Z717 78),Z4472,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u78 Z1543 78),(R Z5604 u56 56),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R (R Z2591 u82 82) u98 98),Z6991,(R (R Z2591 u82 82) u98 98),(R (R Z2591 u82 82) u98 98)⟩,Z3327⟩,⟨⟨(R u91 Z977 91),(R Z4678 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1799,Z6079,Z1799,Z1799⟩,⟨Z2801,Z7388,Z2801,Z2801⟩,Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3992 u8 8),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1200 u71 71) u85 85),(R (R Z4872 u8 8) u56 56),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨Z2222,(R Z6621 u104 104),Z2222,Z2222⟩,⟨(R u44 Z3069 44),(R Z7707 u104 104),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u27 Z528 27),Z4264,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u27 Z1401 27),Z5364,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2438,Z6869,Z2438,Z2438⟩,Z3247⟩,⟨⟨Z760,Z4530,Z760,Z760⟩,⟨(R u91 Z1580 91),Z5829,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2642,Z7024,Z2642,Z2642⟩,Z3386⟩,⟨⟨Z1032,Z4732,Z1032,Z1032⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z6257,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨Z2840,Z7441,Z2840,Z2840⟩,Z3661⟩⟩,⟨⟨⟨Z185,(R Z4030 u8 8),Z185,Z185⟩,⟨Z1235,Z4980,Z1235,Z1235⟩,⟨(R u37 Z2291 37),Z6716,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3136 121),(R Z7773 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z608,Z4326,Z608,Z608⟩,⟨(R Z1494 u85 85),Z5425,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u44 Z2454 44),Z6926,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3280⟩,⟨⟨(R Z802 u8 8),(R Z4572 u36 36),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1626,Z5966,Z1626,Z1626⟩,⟨Z2686,(R Z7299 u104 104),Z2686,Z2686⟩,Z3475⟩,⟨⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),(R Z4781 u8 8),(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R u101 Z1939 101),(R Z6319 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2900,Z7474,Z2900,Z2900⟩,Z3747⟩⟩,⟨⟨⟨Z285,Z4088,Z285,Z285⟩,⟨Z1253,Z5247,Z1253,Z1253⟩,⟨(R (R Z2354 u14 14) u38 38),Z6775,(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,⟨Z3181,(R Z7807 u104 104),Z3181,Z3181⟩⟩,⟨⟨(R u78 Z701 78),(R Z4408 u56 56),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R Z1521 u14 14),Z5529,(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2537,Z6971,Z2537,Z2537⟩,Z3306⟩,⟨⟨Z828,Z4626,Z828,Z828⟩,⟨Z1654,Z6028,Z1654,Z1654⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7348,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3551⟩,⟨⟨Z1109,(R Z4802 u8 8),Z1109,Z1109⟩,⟨(R u101 Z1996 101),Z6477,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2942 121),Z7640,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1154 7),(R Z4837 u8 8),(R u7 Z1154 7),(R u7 Z1154 7)⟩,⟨(R u34 Z2134 34),Z6581,(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨(R u121 Z2980 121),Z7680,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4218,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1387 91),Z5339,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2418,Z6834,Z2418,Z2418⟩,⟨Z3208,Z7843,Z3208,Z3208⟩⟩,⟨⟨Z728,Z4486,Z728,Z728⟩,⟨Z1548,(R Z5647 u56 56),Z1548,Z1548⟩,⟨Z2600,Z7005,Z2600,Z2600⟩,Z3352⟩,⟨⟨Z989,Z4686,Z989,Z989⟩,⟨Z1815,Z6087,Z1815,Z1815⟩,⟨Z2805,Z7425,Z2805,Z2805⟩,Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4002 u8 8),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1206,(R Z4887 u8 8),Z1206,Z1206⟩,⟨(R u44 Z2229 44),(R Z6628 u104 104),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z3096,(R Z7711 u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u91 Z548 91),Z4284,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1421 91),(R Z5376 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2442 44),Z6873,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3259⟩,⟨⟨Z773,Z4542,Z773,Z773⟩,⟨(R u91 Z1590 91),(R Z5853 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2649,Z7028,Z2649,Z2649⟩,Z3408⟩,⟨⟨(R Z1036 u82 82),(R Z4748 u8 8),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u101 Z1892 101),Z6269,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2855,Z7455,Z2855,Z2855⟩,Z3668⟩⟩,⟨⟨⟨Z189,(R Z4040 u8 8),Z189,Z189⟩,⟨Z1240,Z4991,Z1240,Z1240⟩,⟨(R u101 Z2310 101),(R Z6723 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3143 121),Z7783,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z637,Z4340,Z637,Z637⟩,⟨(R Z1499 u85 85),Z5430,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2471,Z6930,Z2471,Z2471⟩,Z3294⟩,⟨⟨(R u78 Z806 78),(R Z4582 u36 36),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1631,Z5981,Z1631,Z1631⟩,⟨Z2691,Z7304,Z2691,Z2691⟩,Z3495⟩,⟨⟨(R u21 Z1097 21),(R Z4785 u8 8),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1958,Z6341,Z1958,Z1958⟩,⟨(R Z2909 u104 104),Z7478,(R Z2909 u104 104),(R Z2909 u104 104)⟩,Z3756⟩⟩,⟨⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z4098,(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5270 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2369,Z6784,Z2369,Z2369⟩,⟨Z3192,(R Z7811 u104 104),Z3192,Z3192⟩⟩,⟨⟨(R u78 Z705 78),Z4424,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u78 Z1529 78),Z5541,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u34 (R u18 Z2551 18) 34),Z6977,(R u34 (R u18 Z2551 18) 34),(R u34 (R u18 Z2551 18) 34)⟩,Z3310⟩,⟨⟨(R u18 Z896 18),Z4644,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨Z1658,Z6054,Z1658,Z1658⟩,⟨(R u101 Z2738 101),Z7366,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3570⟩,⟨⟨(R u18 Z1113 18),(R (R Z4809 u8 8) u56 56),(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6489,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2946,Z7655,Z2946,Z2946⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3886,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 (R u7 Z1164 7) 21),(R (R Z4849 u8 8) u36 36),(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,⟨Z2170,Z6597,Z2170,Z2170⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7686,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u78 (R u74 Z496 74) 78),Z4230,(R u78 (R u74 Z496 74) 78),(R u78 (R u74 Z496 74) 78)⟩,⟨(R u91 Z1392 91),Z5349,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2430,Z6850,Z2430,Z2430⟩,Z3219⟩,⟨⟨(R u7 Z735 7),Z4506,(R u7 Z735 7),(R u7 Z735 7)⟩,⟨(R u27 Z1559 27),Z5737,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2619,(R Z7010 u104 104),Z2619,Z2619⟩,Z3373⟩,⟨⟨(R u18 Z1001 18),Z4704,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z6095,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R Z2827 u56 56),Z7430,(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4010 u8 8) u36 36),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4892 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u44 Z2236 44),Z6669,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R Z3102 u108 108),Z7721,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u44 Z572 44),(R Z4300 u56 56),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u91 Z1426 91),(R Z5404 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2446 44),Z6877,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3265⟩,⟨⟨Z777,Z4550,Z777,Z777⟩,⟨(R u91 Z1597 91),(R Z5869 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2673 u36 36) u56 56),Z7032,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3445⟩,⟨⟨Z1040,(R Z4770 u8 8),Z1040,Z1040⟩,⟨(R u101 Z1896 101),Z6285,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2886,Z7459,Z2886,Z2886⟩,Z3691⟩⟩,⟨⟨⟨Z193,(R Z4048 u8 8),Z193,Z193⟩,⟨Z1244,Z5206,Z1244,Z1244⟩,⟨(R u101 Z2317 101),Z6728,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3158,Z7788,Z3158,Z3158⟩⟩,⟨⟨(R (R Z643 u5 5) u14 14),(R Z4356 u56 56),(R (R Z643 u5 5) u14 14),(R (R Z643 u5 5) u14 14)⟩,⟨Z1504,(R (R Z5469 u36 36) u56 56),Z1504,Z1504⟩,⟨(R Z2485 u104 104),Z6937,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3298⟩,⟨⟨(R u78 Z815 78),Z4596,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1645,(R Z5998 u104 104),Z1645,Z1645⟩,⟨Z2696,Z7334,Z2696,Z2696⟩,Z3519⟩,⟨⟨(R u21 (R u18 Z1101 18) 21),(R (R Z4789 u8 8) u36 36),(R u21 (R u18 Z1101 18) 21),(R u21 (R u18 Z1101 18) 21)⟩,⟨(R u37 (R u7 Z1962 7) 37),Z6458,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨(R u121 Z2931 121),Z7482,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3789⟩⟩,⟨⟨⟨Z390,Z4114,Z390,Z390⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5315,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2382,Z6789,Z2382,Z2382⟩,⟨Z3196,(R Z7815 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u78 (R u74 Z709 74) 78),Z4444,(R u78 (R u74 Z709 74) 78),(R u78 (R u74 Z709 74) 78)⟩,⟨(R u78 Z1534 78),Z5569,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u34 Z2558 34),Z6981,(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3314⟩,⟨⟨(R u18 (R (R Z906 u2 2) u17 17) 18),(R Z4658 u56 56),(R u18 (R (R Z906 u2 2) u17 17) 18),(R u18 (R (R Z906 u2 2) u17 17) 18)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),Z6067,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z7373 u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3577⟩,⟨⟨Z1136,(R (R Z4816 u8 8) u36 36),Z1136,Z1136⟩,⟨(R u57 Z2067 57),Z6498,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2950 57),(R Z7662 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z3984 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1196 u85 85),(R Z4857 u8 8),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2217 u108 108),(R Z6606 u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7700,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u78 (R u74 Z504 74) 78),Z4246,(R u78 (R u74 Z504 74) 78),(R u78 (R u74 Z504 74) 78)⟩,⟨(R u27 Z1397 27),Z5356,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2434,(R Z6859 u104 104),Z2434,Z2434⟩,Z3236⟩,⟨⟨(R u7 Z744 7),Z4520,(R u7 Z744 7),(R u7 Z744 7)⟩,⟨(R u27 Z1566 27),(R Z5749 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2630,(R Z7014 u104 104),Z2630,Z2630⟩,Z3380⟩,⟨⟨Z1008,(R Z4720 u56 56),Z1008,Z1008⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z6235,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨Z2834,Z7435,Z2834,Z2834⟩,Z3645⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),(R Z4022 u8 8),(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨Z1230,(R (R Z4900 u8 8) u56 56),Z1230,Z1230⟩,⟨(R u37 Z2278 37),Z6700,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3112 57),Z7725,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u74 Z593 74),Z4318,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1447,Z5417,Z1447,Z1447⟩,⟨Z2450,Z6917,Z2450,Z2450⟩,Z3271⟩,⟨⟨Z796,(R Z4562 u36 36),Z796,Z796⟩,⟨Z1617,(R Z5923 u104 104),Z1617,Z1617⟩,⟨Z2681,Z7036,Z2681,Z2681⟩,Z3463⟩,⟨⟨(R u21 Z1051 21),(R (R Z4774 u8 8) u36 36),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 Z1901 101),Z6314,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2892,(R Z7464 u104 104),Z2892,Z2892⟩,Z3742⟩⟩,⟨⟨⟨(R (R (R (R (R Z269 u2 2) u5 5) u8 8) u14 14) u38 38),Z4072,(R (R (R (R (R Z269 u2 2) u5 5) u8 8) u14 14) u38 38),(R (R (R (R (R Z269 u2 2) u5 5) u8 8) u14 14) u38 38)⟩,⟨Z1249,Z5215,Z1249,Z1249⟩,⟨Z2329,Z6767,Z2329,Z2329⟩,⟨Z3174,(R Z7803 u104 104),Z3174,Z3174⟩⟩,⟨⟨Z670,Z4374,Z670,Z670⟩,⟨Z1511,Z5496,Z1511,Z1511⟩,⟨(R u57 Z2499 57),Z6942,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3302⟩,⟨⟨(R u78 Z819 78),Z4612,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1649,Z6016,Z1649,Z1649⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7340,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3545⟩,⟨⟨(R u21 Z1105 21),(R Z4797 u8 8),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1972 37),Z6469,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2938 121),Z7487,(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3811⟩⟩,⟨⟨⟨(R Z400 u71 71),Z4198,(R Z400 u71 71),(R Z400 u71 71)⟩,⟨(R u91 Z1378 91),Z5321,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2392,Z6820,Z2392,Z2392⟩,⟨Z3200,Z7834,Z3200,Z3200⟩⟩,⟨⟨(R u78 Z713 78),Z4460,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1539,(R Z5583 u56 56),Z1539,Z1539⟩,⟨Z2578,Z6987,Z2578,Z2578⟩,Z3319⟩,⟨⟨(R u27 Z945 27),Z4666,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1765,(R Z6071 u104 104),Z1765,Z1765⟩,⟨Z2792,Z7383,Z2792,Z2792⟩,Z3596⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z4824 u8 8),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u121 Z2093 121),Z6522,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2956 57),(R Z7666 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1148,(R (R Z4834 u8 8) u56 56),Z1148,Z1148⟩,⟨(R u44 (R u34 Z2119 34) 44),(R Z6572 u104 104),(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,⟨(R u121 Z2977 121),Z7677,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z405 u104 104),Z4210,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u91 Z1383 91),Z5335,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2406,Z6827,Z2406,Z2406⟩,⟨Z3205,Z7839,Z3205,Z3205⟩⟩,⟨⟨(R u78 Z721 78),(R Z4474 u36 36),(R u78 Z721 78),(R u78 Z721 78)⟩,⟨Z1544,(R Z5608 u36 36),Z1544,Z1544⟩,⟨(R (R Z2592 u82 82) u98 98),(R Z7001 u104 104),(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,Z3339⟩,⟨⟨(R u91 Z979 91),(R Z4680 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1801,Z6082,Z1801,Z1801⟩,⟨Z2802,Z7390,Z2802,Z2802⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3994 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1201,(R (R Z4879 u8 8) u56 56),Z1201,Z1201⟩,⟨(R u44 Z2224 44),(R Z6622 u104 104),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z3074,(R Z7708 u104 104),Z3074,Z3074⟩⟩,⟨⟨(R u27 Z531 27),Z4272,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1402 27),Z5366,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2439,Z6870,Z2439,Z2439⟩,Z3251⟩,⟨⟨Z766,Z4536,Z766,Z766⟩,⟨(R u91 Z1584 91),(R Z5847 u56 56),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2644,Z7025,Z2644,Z2644⟩,Z3388⟩,⟨⟨Z1033,(R Z4738 u8 8),Z1033,Z1033⟩,⟨(R u101 Z1889 101),(R Z6261 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2841,Z7442,Z2841,Z2841⟩,Z3663⟩⟩,⟨⟨⟨Z186,(R (R Z4034 u8 8) u56 56),Z186,Z186⟩,⟨Z1236,(R Z4981 u36 36),Z1236,Z1236⟩,⟨(R u37 Z2296 37),Z6719,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3137 121),(R Z7774 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z616 u108 108),Z4328,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1495 u85 85),(R Z5427 u56 56),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2455,Z6927,Z2455,Z2455⟩,Z3283⟩,⟨⟨(R (R Z803 u8 8) u14 14),(R (R Z4574 u36 36) u56 56),(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨Z1627,Z5969,Z1627,Z1627⟩,⟨Z2687,Z7301,Z2687,Z2687⟩,Z3488⟩,⟨⟨(R u21 (R (R Z1068 u5 5) u17 17) 21),(R Z4782 u8 8),(R u21 (R (R Z1068 u5 5) u17 17) 21),(R u21 (R (R Z1068 u5 5) u17 17) 21)⟩,⟨(R u101 Z1940 101),Z6325,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2903,Z7475,Z2903,Z2903⟩,Z3749⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4092,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1254,(R Z5248 u36 36),Z1254,Z1254⟩,⟨(R (R Z2355 u14 14) u38 38),Z6777,(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,⟨Z3186,(R Z7808 u104 104),Z3186,Z3186⟩⟩,⟨⟨(R u78 (R u74 Z702 74) 78),Z4412,(R u78 (R u74 Z702 74) 78),(R u78 (R u74 Z702 74) 78)⟩,⟨(R Z1524 u14 14),Z5530,(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨Z2541,Z6973,Z2541,Z2541⟩,Z3307⟩,⟨⟨(R u65 Z872 65),Z4628,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1655,Z6038,Z1655,Z1655⟩,⟨(R u101 Z2729 101),Z7352,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3563⟩,⟨⟨Z1110,(R (R Z4803 u8 8) u36 36),Z1110,Z1110⟩,⟨(R u101 Z1998 101),Z6478,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2943 121),Z7642,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3881,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1158 7),(R Z4838 u8 8),(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R u74 Z2150 74),Z6585,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2981 121),Z7681,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4222,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1388 91),Z5340,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2420,Z6835,Z2420,Z2420⟩,⟨Z3209,Z7846,Z3209,Z3209⟩⟩,⟨⟨(R u7 Z729 7),Z4490,(R u7 Z729 7),(R u7 Z729 7)⟩,⟨Z1553,Z5656,Z1553,Z1553⟩,⟨Z2606,Z7006,Z2606,Z2606⟩,Z3353⟩,⟨⟨(R u18 Z990 18),Z4688,(R u18 Z990 18),(R u18 Z990 18)⟩,⟨Z1817,Z6090,Z1817,Z1817⟩,⟨Z2806,(R Z7426 u104 104),Z2806,Z2806⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4004 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1212,(R Z4888 u8 8),Z1212,Z1212⟩,⟨(R u44 Z2230 44),Z6654,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R Z3099 u108 108),Z7718,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u91 Z557 91),Z4288,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1422 91),(R (R Z5378 u36 36) u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2443,Z6874,Z2443,Z2443⟩,Z3260⟩,⟨⟨(R Z774 u71 71),Z4544,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u91 Z1591 91),(R Z5857 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2651,Z7029,Z2651,Z2651⟩,Z3433⟩,⟨⟨(R Z1037 u82 82),(R Z4749 u8 8),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u101 Z1893 101),Z6270,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2856,Z7456,Z2856,Z2856⟩,Z3670⟩⟩,⟨⟨⟨Z190,(R Z4042 u8 8),Z190,Z190⟩,⟨Z1241,Z5010,Z1241,Z1241⟩,⟨(R u101 Z2311 101),Z6725,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3144 121),Z7784,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R (R Z639 u5 5) u14 14),Z4344,(R (R Z639 u5 5) u14 14),(R (R Z639 u5 5) u14 14)⟩,⟨Z1500,Z5436,Z1500,Z1500⟩,⟨Z2477,Z6931,Z2477,Z2477⟩,Z3295⟩,⟨⟨(R u78 Z807 78),(R Z4584 u36 36),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1635,Z5982,Z1635,Z1635⟩,⟨Z2692,Z7305,Z2692,Z2692⟩,Z3496⟩,⟨⟨(R u21 Z1098 21),(R Z4786 u8 8),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1959 37),Z6343,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2910 u104 104),Z7479,(R Z2910 u104 104),(R Z2910 u104 104)⟩,Z3763⟩⟩,⟨⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),Z4100,(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5297,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u78 Z2371 78),(R Z6785 u104 104),(R u78 Z2371 78),(R u78 Z2371 78)⟩,⟨Z3193,(R Z7812 u104 104),Z3193,Z3193⟩⟩,⟨⟨(R u78 Z706 78),Z4428,(R u78 Z706 78),(R u78 Z706 78)⟩,⟨Z1530,(R Z5544 u36 36),Z1530,Z1530⟩,⟨(R u34 Z2553 34),Z6978,(R u34 Z2553 34),(R u34 Z2553 34)⟩,Z3311⟩,⟨⟨(R u18 Z898 18),Z4648,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6058,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2740 101),Z7368,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3572⟩,⟨⟨(R u18 Z1114 18),(R Z4811 u8 8),(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6490,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2947 57),Z7656,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3974 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1181,(R Z4852 u8 8),Z1181,Z1181⟩,⟨(R u44 Z2175 44),Z6598,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7687,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u78 (R u74 Z497 74) 78),(R Z4240 u56 56),(R u78 (R u74 Z497 74) 78),(R u78 (R u74 Z497 74) 78)⟩,⟨(R u91 Z1393 91),Z5350,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2431,Z6855,Z2431,Z2431⟩,Z3232⟩,⟨⟨(R u7 Z738 7),Z4508,(R u7 Z738 7),(R u7 Z738 7)⟩,⟨(R u27 Z1560 27),(R Z5739 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2621,(R Z7011 u104 104),Z2621,Z2621⟩,Z3375⟩,⟨⟨(R u18 Z1002 18),(R Z4710 u56 56),(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R (R Z1867 u98 98) u104 104),Z6098,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R Z2829 u56 56),Z7431,(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4012 u8 8) u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4894 u8 8) u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u44 Z2239 44),Z6678,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R Z3103 u108 108),Z7722,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u44 Z583 44),Z4304,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1427 91),(R Z5408 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2447 44),Z6880,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3267⟩,⟨⟨Z783,Z4552,Z783,Z783⟩,⟨(R u91 Z1598 91),(R Z5870 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2675,Z7033,Z2675,Z2675⟩,Z3446⟩,⟨⟨(R Z1041 u82 82),(R Z4771 u8 8),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u101 Z1897 101),Z6302,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2887,Z7460,Z2887,Z2887⟩,Z3692⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4054,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1245,Z5208,Z1245,Z1245⟩,⟨(R u101 Z2320 101),Z6729,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3167,Z7789,Z3167,Z3167⟩⟩,⟨⟨(R u78 Z647 78),Z4360,(R u78 Z647 78),(R u78 Z647 78)⟩,⟨Z1505,(R Z5490 u56 56),Z1505,Z1505⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z6938 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3299⟩,⟨⟨(R u78 Z816 78),Z4598,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1646,Z6005,Z1646,Z1646⟩,⟨Z2699,(R Z7335 u104 104),Z2699,Z2699⟩,Z3521⟩,⟨⟨(R u21 (R u18 Z1102 18) 21),(R Z4792 u8 8),(R u21 (R u18 Z1102 18) 21),(R u21 (R u18 Z1102 18) 21)⟩,⟨(R u37 Z1969 37),Z6459,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2932 121),Z7483,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3792⟩⟩,⟨⟨⟨Z391,Z4116,Z391,Z391⟩,⟨(R Z1330 u10 10),Z5316,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2386,Z6790,Z2386,Z2386⟩,⟨Z3197,(R Z7816 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u78 (R u74 Z710 74) 78),Z4446,(R u78 (R u74 Z710 74) 78),(R u78 (R u74 Z710 74) 78)⟩,⟨Z1535,Z5572,Z1535,Z1535⟩,⟨(R u34 (R u18 Z2560 18) 34),Z6983,(R u34 (R u18 Z2560 18) 34),(R u34 (R u18 Z2560 18) 34)⟩,Z3315⟩,⟨⟨(R u18 (R (R Z908 u2 2) u17 17) 18),(R Z4660 u56 56),(R u18 (R (R Z908 u2 2) u17 17) 18),(R u18 (R (R Z908 u2 2) u17 17) 18)⟩,⟨(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),Z6068,(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38),(R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z7374 u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3579⟩,⟨⟨Z1137,(R Z4819 u8 8),Z1137,Z1137⟩,⟨(R u57 Z2074 57),Z6509,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2951 57),(R Z7663 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z3986 u8 8),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R Z1197 u71 71) u85 85),(R Z4858 u8 8),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R Z2219 u108 108),(R Z6610 u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7701,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u74 Z509 74),Z4250,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u27 Z1398 27),Z5360,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2435,(R Z6860 u104 104),Z2435,Z2435⟩,Z3237⟩,⟨⟨Z747,Z4524,Z747,Z747⟩,⟨(R u27 Z1570 27),(R (R Z5770 u36 36) u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2632,(R Z7015 u104 104),Z2632,Z2632⟩,Z3382⟩,⟨⟨Z1014,Z4724,Z1014,Z1014⟩,⟨(R u37 Z1879 37),Z6245,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2836,(R Z7436 u104 104),Z2836,Z2836⟩,Z3647⟩⟩,⟨⟨⟨Z172,(R Z4024 u8 8),Z172,Z172⟩,⟨Z1231,Z4939,Z1231,Z1231⟩,⟨(R u37 Z2281 37),Z6701,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z3117 57),(R Z7770 u104 104),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z596,Z4320,Z596,Z596⟩,⟨(R u21 Z1455 21),Z5418,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2451,Z6920,Z2451,Z2451⟩,Z3274⟩,⟨⟨(R (R Z798 u8 8) u14 14),(R Z4564 u36 36),(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨Z1620,Z5954,Z1620,Z1620⟩,⟨Z2682,Z7295,Z2682,Z2682⟩,Z3469⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),(R Z4776 u8 8),(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u101 Z1902 101),Z6315,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2894,(R Z7465 u104 104),Z2894,Z2894⟩,Z3743⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),Z4078,(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,⟨Z1250,Z5216,Z1250,Z1250⟩,⟨Z2341,Z6768,Z2341,Z2341⟩,⟨Z3178,(R Z7804 u104 104),Z3178,Z3178⟩⟩,⟨⟨(R u78 (R u74 Z698 74) 78),Z4380,(R u78 (R u74 Z698 74) 78),(R u78 (R u74 Z698 74) 78)⟩,⟨Z1513,Z5515,Z1513,Z1513⟩,⟨(R u121 Z2516 121),Z6943,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3303⟩,⟨⟨Z820,Z4616,Z820,Z820⟩,⟨Z1651,Z6018,Z1651,Z1651⟩,⟨(R u37 Z2714 37),Z7342,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3546⟩,⟨⟨(R u18 Z1106 18),(R Z4799 u8 8),(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R u37 (R u7 Z1973 7) 37),Z6470,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨(R u121 Z2939 121),Z7488,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3813⟩⟩,⟨⟨⟨(R (R Z401 u71 71) u104 104),Z4200,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨(R u91 Z1379 91),(R Z5323 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2398,(R Z6821 u104 104),Z2398,Z2398⟩,⟨Z3201,Z7835,Z3201,Z3201⟩⟩,⟨⟨(R u78 (R u74 Z714 74) 78),Z4464,(R u78 (R u74 Z714 74) 78),(R u78 (R u74 Z714 74) 78)⟩,⟨(R u78 Z1540 78),Z5591,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨(R Z2588 u98 98),Z6988,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3321⟩,⟨⟨(R u27 Z954 27),Z4668,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z6072 u104 104),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2794,Z7384,Z2794,Z2794⟩,Z3603⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R Z4827 u8 8),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u121 Z2102 121),Z6525,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2973 121),Z7673,(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26399 ok26399)
