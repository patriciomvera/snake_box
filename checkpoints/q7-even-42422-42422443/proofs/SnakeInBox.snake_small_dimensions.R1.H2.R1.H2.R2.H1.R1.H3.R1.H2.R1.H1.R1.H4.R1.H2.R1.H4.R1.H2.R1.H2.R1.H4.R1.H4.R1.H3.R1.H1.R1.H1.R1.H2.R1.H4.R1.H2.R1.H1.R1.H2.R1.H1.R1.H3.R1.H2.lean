import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s20070 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1134999474403246120) (lf 155655) (lf 155655)) (node (lf 34637904994319) (lf 6641611587432091074604) (lf 34637904994319) (lf 34637904994319)) (lf 12839492374438441811996) (lf 141304359002305)) (node (node (lf 96766755176584) (lf 954870336271843392) (lf 96766755176584) (lf 96766755176584)) (node (lf 1466535) (lf 12013748250) (lf 1466535) (lf 1466535)) (lf 1108012517094375590) (lf 3326257)) (node (node (lf 6241624093) (lf 1117019160754192486) (lf 6241624093) (lf 6241624093)) (node (lf 8523341855) (lf 1622030) (lf 8523341855) (lf 8523341855)) (lf 9372026984762366017710) (lf 3187075)) (node (node (lf 8412526040113757855876) (lf 1144039659342381156) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5839167571) (lf 140752253354076) (lf 5839167571) (lf 5839167571)) (lf 8523833451) (lf 1135014318682636312))) (node (node (node (lf 1597587) (lf 1116987274916986924) (lf 1597587) (lf 1597587)) (node (lf 1369121227842879528) (lf 8486367059599694495788) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 53332690001951) (lf 9482770506747171700960)) (node (node (lf 1237015) (lf 1144021520621748288) (lf 1237015) (lf 1237015)) (node (lf 8120639529) (lf 15973376110) (lf 8120639529) (lf 8120639529)) (lf 8255283307) (lf 3408193)) (node (node (lf 122056462254230) (lf 1144052856904466556) (lf 122056462254230) (lf 122056462254230)) (node (lf 96718788228421268288241712) (lf 10335256602) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 2007251) (lf 107212853870620)) (node (node (lf 101716705222821) (lf 9150341751067296202780) (lf 101716705222821) (lf 101716705222821)) (lf 1540295949585891350) (lf 114852675792889672658419772) (lf 131951865454620))) (node (node (node (lf 92919001325703) (lf 1135014320159031342) (lf 92919001325703) (lf 92919001325703)) (node (lf 132503030833297) (lf 9298023806540972556346) (lf 132503030833297) (lf 132503030833297)) (lf 6510338141) (lf 3260687)) (node (node (lf 1269787) (lf 1144030866671910996) (lf 1269787) (lf 1269787)) (node (lf 104466155454618) (lf 6493947545257412608012) (lf 104466155454618) (lf 104466155454618)) (lf 139104127639781) (lf 3408215)) (node (node (lf 1297089473536049180) (lf 783713206245113886) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1035945575865442498) (lf 130852890460196) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 8389566549) (lf 123158389719136)) (node (node (lf 3288703013) (lf 9150611967044938924060) (lf 3288703013) (lf 3288703013)) (lf 16711852185) (lf 1153060609204256988) (lf 1026907585788018718))) (node (node (node (lf 95118293082253) (lf 1116999922052169780) (lf 95118293082253) (lf 95118293082253)) (node (lf 3825639461) (lf 9372063005305799114848) (lf 3825639461) (lf 3825639461)) (lf 893029) (lf 3293473)) (node (node (lf 1946378253) (lf 1135030260728823904) (lf 1946378253) (lf 1946378253)) (node (lf 68723839311925) (lf 13288701964) (lf 68723839311925) (lf 68723839311925)) (lf 9298240007367613317292) (lf 3244397)) (node (node (lf 95119098552483) (lf 837768496401563700) (lf 95119098552483) (lf 95119098552483)) (node (lf 1794243) (lf 1622076) (lf 1794243) (lf 1794243)) (lf 974951) (lf 810731505138958360)) (node (node (lf 59927477723173) (lf 8412490009113151242280) (lf 59927477723173) (lf 59927477723173)) (lf 16846135515) (lf 9408965512754617893054) (lf 864783496760524840)))) (node (node (node (node (lf 1138821) (lf 878300894926897196) (lf 1138821) (lf 1138821)) (node (lf 131403519221927) (lf 8264925065921484406828) (lf 131403519221927) (lf 131403519221927)) (lf 139103322218709) (lf 141304358904033)) (node (node (lf 221203) (lf 1008913531800387648) (lf 221203) (lf 221203)) (node (lf 2023615) (lf 1466428) (lf 2023615) (lf 2023615)) (lf 843877) (lf 3522869)) (node (node (lf 120956816408716) (lf 1144040762276560998) (lf 120956816408716) (lf 120956816408716)) (node (lf 17114341567) (lf 15838576654) (lf 17114341567) (lf 17114341567)) (lf 9372022478413690945710) (lf 3416479)) (node (node (lf 15503532199) (lf 1135043455203901560) (lf 15503532199) (lf 15503532199)) (node (lf 14698602707) (lf 130857722298476) (lf 14698602707) (lf 14698602707)) (lf 16980599003) (lf 774704907143184412))) (node (node (node (lf 11074084997) (lf 1144021519279570988) (lf 11074084997) (lf 11074084997)) (node (lf 132503030849709) (lf 9298113870836938735660) (lf 132503030849709) (lf 132503030849709)) (lf 105784551419033653416149022) (lf 9482770504547611443392)) (node (node (lf 10268893331) (lf 1008922877850550356) (lf 10268893331) (lf 10268893331)) (node (lf 12416622745) (lf 1114126) (lf 12416622745) (lf 12416622745)) (lf 16040960235) (lf 3178821)) (node (node (lf 2080612377) (lf 774704907478728732) (lf 2080612377) (lf 2080612377)) (node (lf 1153027620231119024) (lf 120956614574106) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 2056419) (lf 107213659177000)) (node (node (lf 6789194545579406164104) (lf 8264916049926136627228) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14967038151) (lf 141304224768237) (lf 1134992877333479452))) (node (node (node (lf 684626317392527492) (lf 954862086377865268) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 132504104607889) (lf 9150593972437638709312) (lf 132504104607889) (lf 132504104607889)) (lf 141302345490653) (lf 3227925)) (node (node (lf 10404369013426501156891) (lf 1035945571368353878) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1126004372998078618) (lf 8117261023746805940236) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 139104396091597) (lf 3195229)) (node (node (lf 811043) (lf 783718703803252776) (lf 811043) (lf 811043)) (node (lf 745551) (lf 1062946276330930224) (lf 745551) (lf 745551)) (lf 16712114405) (lf 126456924602470)) (node (node (lf 4094009381) (lf 1117024659453181980) (lf 4094009381) (lf 4094009381)) (lf 1117015867253227672) (lf 115457138711704186634747966) (lf 131954482855966))) (node (node (node (lf 6346382602072256233604) (lf 1144021519816441908) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101167217918116) (lf 1117024664285020260) (lf 101167217918116) (lf 101167217918116)) (lf 130307497681061) (lf 3227941)) (node (node (lf 4093878299) (lf 1035953267949748324) (lf 4093878299) (lf 4093878299)) (node (lf 33538661785629) (lf 130851279847436) (lf 33538661785629) (lf 33538661785629)) (lf 13503584176538449985582) (lf 3162479)) (node (node (lf 125906229436579) (lf 1026922979286351930) (lf 125906229436579) (lf 125906229436579)) (node (lf 1925259) (lf 15838576700) (lf 1925259) (lf 1925259)) (lf 2023655) (lf 954846693215076376)) (node (node (lf 130304007577765) (lf 8486285992607378423848) (lf 130304007577765) (lf 130304007577765)) (lf 14967070875) (lf 70927023841345) (lf 963862688562855976)))) (node (node (node (node (lf 1138823) (lf 954870334929666092) (lf 1138823) (lf 1138823)) (node (lf 130853696299174) (lf 9371729710346070769708) (lf 130853696299174) (lf 130853696299174)) (lf 9298167940976811344076) (lf 141304224751841)) (node (node (lf 945853788618670227) (lf 1035935129564659776) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 9076653869361316282518) (lf 2023622) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 843817) (lf 3522871)) (node (node (lf 14765236364) (lf 138554572824700) (lf 14765236364) (lf 14765236364)) (node (lf 12819226783) (lf 1062971565098647566) (lf 12819226783) (lf 12819226783)) (lf 141303419347121) (lf 3383707)) (node (node (lf 15503581351) (lf 7084261378811794538524) (lf 15503581351) (lf 15503581351)) (lf 696403) (lf 16846250171) (lf 837755301926486044))) (node (node (node (lf 2617368583) (lf 954870335063883822) (lf 2617368583) (lf 2617368583)) (node (lf 106114751783057) (lf 9372062976718496792620) (lf 106114751783057) (lf 106114751783057)) (lf 140202699579551) (lf 3178765)) (node (node (lf 14429642899) (lf 1035944475614822484) (lf 14429642899) (lf 14429642899)) (node (lf 16711688377) (lf 1114172) (lf 16711688377) (lf 16711688377)) (lf 16846282987) (lf 3293509)) (node (node (lf 6509813785) (lf 1008892088102420508) (lf 6509813785) (lf 6509813785)) (node (lf 140750441873584) (lf 140747824168986) (lf 140750441873584) (lf 140750441873584)) (lf 1859763) (lf 107214464483380)) (node (node (lf 828759099802157192) (lf 6862999529118679597084) (lf 828759099802157192) (lf 828759099802157192)) (lf 15101255893) (lf 141304224719069) (lf 878296495940796446))) (node (node (node (lf 756688309946753156) (lf 1008913530995081268) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 8855301943827363070096) (lf 1117024661869101120) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 6913040483) (lf 3195163)) (node (node (lf 102815008792731) (lf 1026943869671735392) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723839311931) (lf 9445471633052583362572) (lf 68723839311931) (lf 68723839311931)) (lf 139104127590573) (lf 3211615)) (node (node (lf 1351717) (lf 783720902826508332) (lf 1351717) (lf 1351717)) (node (lf 1679555) (lf 1153030368070205488) (lf 1679555) (lf 1679555)) (lf 16980549845) (lf 136352529252472)) (node (node (lf 7315365933) (lf 7084324430306089467934) (lf 7315365933) (lf 7315365933)) (lf 1794139) (lf 141304358985919) (lf 1135014319085289502))) (node (node (node (lf 7527046286980775231620) (lf 1026927929907249210) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 466967) (lf 1144050660901109880) (lf 466967) (lf 466967)) (lf 129757741858980) (lf 3195179)) (node (node (lf 237581) (lf 1117018061242564708) (lf 237581) (lf 237581)) (node (lf 95509714830349899516968988) (lf 10334978062) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 140203907735783) (lf 3342703)) (node (node (lf 125905424130181) (lf 1026926277821235264) (lf 125905424130181) (lf 125905424130181)) (node (lf 15906480269) (lf 14765572188) (lf 15906480269) (lf 15906480269)) (lf 17249018101) (lf 1026904287253135384)) (node (node (lf 129754184655012) (lf 8486529186987256873000) (lf 129754184655012) (lf 129754184655012)) (lf 1810525) (lf 70926889590881) (lf 1026913083346157608)))) (node (node (node (node (lf 1204363) (lf 1026927928967725100) (lf 1204363) (lf 1204363)) (node (lf 1450033) (lf 9297969755648862617644) (lf 1450033) (lf 1450033)) (lf 9298154428528259072156) (lf 141304224555201)) (node (node (lf 5704687645) (lf 1116999922857476160) (lf 5704687645) (lf 5704687645)) (node (lf 8120639541) (lf 16577691740) (lf 8120639541) (lf 8120639541)) (lf 991273) (lf 3277117)) (node (node (lf 4228112399) (lf 1135043458626453624) (lf 4228112399) (lf 4228112399)) (node (lf 4362575921) (lf 8117360110635189665818) (lf 4362575921) (lf 4362575921)) (lf 1007733) (lf 3309953)) (node (node (lf 3288670245) (lf 8264898035527627112476) (lf 3288670245) (lf 3288670245)) (lf 16443482325) (lf 70926889492573) (lf 1008892087766876188))) (node (node (node (lf 13355901063) (lf 1026927929101942830) (lf 13355901063) (lf 13355901063)) (node (lf 97318390276241) (lf 9150620984139798331438) (lf 97318390276241) (lf 97318390276241)) (lf 9371954918371161129118) (lf 3293453)) (node (node (lf 466969) (lf 1117009268907638868) (lf 466969) (lf 466969)) (node (lf 1531963) (lf 15838806124) (lf 1531963) (lf 1531963)) (lf 1639370194860933164) (lf 3260747)) (node (node (lf 6510092317) (lf 1134992877669023772) (lf 6510092317) (lf 6510092317)) (node (lf 827477) (lf 13288898596) (lf 827477) (lf 827477)) (lf 8121131109) (lf 107215269789760)) (node (node (lf 1342130966965370924) (lf 9298113862040845713436) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 15101255833) (lf 1153060609606975724) (lf 878307491057238046))) (node (node (node (lf 17985404941) (lf 1035935128759353396) (lf 17985404941) (lf 17985404941)) (node (lf 1532083) (lf 9298185957018279116896) (lf 1532083) (lf 1532083)) (lf 15772475619) (lf 3326235)) (node (node (lf 8043618171440365453450) (lf 131956428857440) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064438813) (lf 8707655913298387664908) (lf 33539064438813) (lf 33539064438813)) (lf 9298240007368016167084) (lf 3514795)) (node (node (lf 55528894341157) (lf 1026915282704957484) (lf 55528894341157) (lf 55528894341157)) (node (lf 1695939) (lf 130853695766576) (lf 1695939) (lf 1695939)) (lf 16443416757) (lf 139651064135806)) (node (node (lf 59926672416805) (lf 1080969474288910366) (lf 59926672416805) (lf 59926672416805)) (lf 8255168603) (lf 140203773386943) (lf 783718703467708456))) (node (node (node (lf 1216014783430770703) (lf 1135009370007896122) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1515687) (lf 12013633548) (lf 1515687) (lf 1515687)) (lf 131407143526599) (lf 3326251)) (node (node (lf 6241361933) (lf 1144039659006836836) (lf 6241361933) (lf 6241361933)) (node (lf 4362592287) (lf 1153018270220419086) (lf 4362592287) (lf 4362592287)) (lf 140203773485287) (lf 3408249)) (node (node (lf 8412526040113757855906) (lf 1144019868133081152) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7449731087) (lf 17181491328) (lf 7449731087) (lf 7449731087)) (lf 2056315) (lf 131954482806808)) (node (node (lf 1433647) (lf 1080990365681238056) (lf 1433647) (lf 1433647)) (lf 68725718556701) (lf 14167680482238152835136) (lf 131952670761000))))) (node (node (node (node (node (lf 286727) (lf 1135014319756378152) (lf 286727) (lf 286727)) (node (lf 61026184060943) (lf 6862972516317008347180) (lf 61026184060943) (lf 61026184060943)) (lf 139103322218715) (lf 141304358969585)) (node (node (lf 11812348044) (lf 963875882702389312) (lf 11812348044) (lf 11812348044)) (node (lf 1466519) (lf 12013830180) (lf 1466519) (lf 1466519)) (lf 1108016365720617126) (lf 3375413)) (node (node (lf 51131384569869) (lf 1117019164512288870) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953575611) (lf 140750776958990) (lf 12953575611) (lf 12953575611)) (lf 8855513644349823500462) (lf 3219847)) (node (node (lf 3154452519) (lf 131956831551590) (lf 3154452519) (lf 3154452519)) (node (lf 14430150867) (lf 129757271130206) (lf 14430150867) (lf 14430150867)) (lf 8523833403) (lf 1143997877564981272))) (node (node (node (lf 1597603) (lf 1116999921515298860) (lf 1597603) (lf 1597603)) (node (lf 1369129474381430828) (lf 9150449846254446313516) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 69825498701855) (lf 9482770506747171700928)) (node (node (lf 2080579607) (lf 963886877818667092) (lf 2080579607) (lf 2080579607)) (node (lf 8120639513) (lf 16577839214) (lf 8120639513) (lf 8120639513)) (lf 893035) (lf 3440961)) (node (node (lf 122058542669978) (lf 864774701003046936) (lf 122058542669978) (lf 122058542669978)) (node (lf 141300197744817) (lf 990876586591354906) (lf 141300197744817) (lf 141300197744817)) (lf 2007219) (lf 86871083409438)) (node (node (lf 97318121808009) (lf 6641602571436743295004) (lf 97318121808009) (lf 97318121808009)) (lf 1540295950055694358) (lf 114852675792889672658288700) (lf 131954482839580))) (node (node (node (lf 92919001325701) (lf 1144009972192886830) (lf 92919001325701) (lf 92919001325701)) (node (lf 106114751733905) (lf 9150611983537613340730) (lf 106114751733905) (lf 106114751733905)) (lf 8657838175) (lf 3293455)) (node (node (lf 32437673631771) (lf 1008923973604081750) (lf 32437673631771) (lf 32437673631771)) (node (lf 137451705688242) (lf 693631312455745548) (lf 137451705688242) (lf 137451705688242)) (lf 139104396091621) (lf 3490135)) (node (node (lf 1297089473536032792) (lf 864777999537930270) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 963883583311200390) (lf 140748495257636) (lf 963883583311200390) (lf 963883583311200390)) (lf 8389566517) (lf 125353990381668)) (node (node (lf 4094042157) (lf 9371972895929856196636) (lf 4094042157) (lf 4094042157)) (lf 16711950489) (lf 2089087) (lf 1026927928028200990))) (node (node (node (lf 112710479126669) (lf 1135006071473012788) (lf 112710479126669) (lf 112710479126669)) (node (lf 4094074917) (lf 9372081019704308629600) (lf 4094074917) (lf 4094074917)) (lf 7315693605) (lf 3326241)) (node (node (lf 4093878299) (lf 1135030264486920288) (lf 4093878299) (lf 4093878299)) (node (lf 35738221912093) (lf 120955675049996) (lf 35738221912093) (lf 35738221912093)) (lf 1957999) (lf 3260781)) (node (node (lf 99517145063587) (lf 864790094165835828) (lf 99517145063587) (lf 99517145063587)) (node (lf 1925315) (lf 120959567364156) (lf 1925315) (lf 1925315)) (lf 974935) (lf 878300893584719896)) (node (node (lf 59926403915789) (lf 9150359772062875484200) (lf 59926403915789) (lf 59926403915789)) (lf 14832853147) (lf 2105473) (lf 878307491728326696)))) (node (node (node (node (lf 1204357) (lf 878304193461829676) (lf 1204357) (lf 1204357)) (node (lf 131404458762415) (lf 8486285994806401679404) (lf 131404458762415) (lf 131404458762415)) (lf 139103322218653) (lf 141304358904001)) (node (node (lf 10403111059) (lf 1026926277485690944) (lf 10403111059) (lf 10403111059)) (node (lf 1368215) (lf 974908) (lf 1368215) (lf 1368215)) (lf 6913040425) (lf 3359031)) (node (node (lf 14765236378) (lf 136355549110392) (lf 14765236378) (lf 14765236378)) (node (lf 12819325103) (lf 15972810766) (lf 12819325103) (lf 12819325103)) (lf 141303419363565) (lf 3441021)) (node (node (lf 11745419427) (lf 1144050654458658936) (lf 11745419427) (lf 11745419427)) (node (lf 14430134419) (lf 140753327095916) (lf 14430134419) (lf 14430134419)) (lf 16980598971) (lf 878296495806578716))) (node (node (node (lf 11074117765) (lf 878300895061114926) (lf 11074117765) (lf 11074117765)) (node (lf 106114751783081) (lf 8486529189186280128556) (lf 106114751783081) (lf 106114751783081)) (lf 105785658228184424664121374) (lf 9482761497348356702400)) (node (node (lf 10671562903) (lf 1026937272601968724) (lf 10671562903) (lf 10671562903)) (node (lf 16711622837) (lf 10335879194) (lf 16711622837) (lf 16711622837)) (lf 15906726115) (lf 3195205)) (node (node (lf 4362330141) (lf 810733704497758236) (lf 4362330141) (lf 4362330141)) (node (lf 140750441922744) (lf 122056126218266) (lf 140750441922744) (lf 140750441922744)) (lf 2056403) (lf 94567664803884)) (node (node (lf 828759099802173604) (lf 9150359765465805717532) (lf 828759099802173604) (lf 828759099802173604)) (lf 14967038103) (lf 141304224768221) (lf 1144000076588236828))) (node (node (node (lf 756683911430455428) (lf 954870335466537012) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8855301943827497320616) (lf 9298167925027583557696) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 17248821471) (lf 3277077)) (node (node (lf 10404369013426366930962) (lf 131955757768790) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738222026805) (lf 9445426597056309575692) (lf 35738222026805) (lf 35738222026805)) (lf 139104396091565) (lf 3277149)) (node (node (lf 11208532131) (lf 1026913083681701928) (lf 11208532131) (lf 11208532131)) (node (lf 876635) (lf 1153018270220517424) (lf 876635) (lf 876635)) (lf 16712114389) (lf 16107307147)) (node (node (lf 3020201997) (lf 9372062967922403770396) (lf 3020201997) (lf 3020201997)) (lf 136353804877976) (lf 115457138711704186634616894) (lf 1116979578335592478))) (node (node (node (lf 7526974222789667537028) (lf 954870335869190202) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134152768102578) (lf 9298276031209849946212) (lf 134152768102578) (lf 134152768102578)) (lf 134706081079461) (lf 3309861)) (node (node (lf 6241361947) (lf 1035953271707844708) (lf 6241361947) (lf 6241361947)) (node (lf 68723570810925) (lf 140746884644876) (lf 68723570810925) (lf 68723570810925)) (lf 110621361574202983892762670) (lf 3211631)) (node (node (lf 99517413531813) (lf 1135009370343440442) (lf 99517413531813) (lf 99517413531813)) (node (lf 8634058124478226382986) (lf 15972810812) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 2023639) (lf 954870333587488792)) (node (node (lf 130304007577741) (lf 7084360464600666636328) (lf 130304007577741) (lf 130304007577741)) (lf 14698569883) (lf 70927023808609) (lf 963877533915988008)))) (node (node (node (node (lf 1204359) (lf 963877534184423468) (lf 1204359) (lf 1204359)) (node (lf 130854635831471) (lf 6862999537914772619308) (lf 130854635831471) (lf 130854635831471)) (lf 8265136760400524181660) (lf 141304224751809)) (node (node (lf 3557007385) (lf 131954281373760) (lf 3557007385) (lf 3557007385)) (node (lf 1515577) (lf 14764703795) (lf 1515577) (lf 1515577)) (lf 991333) (lf 3359035)) (node (node (lf 1302559) (lf 139654083993726) (lf 1302559) (lf 1302559)) (node (lf 17114325167) (lf 738675005310926874) (lf 17114325167) (lf 17114325167)) (lf 132507124990128) (lf 3408255)) (node (node (lf 15503515783) (lf 8412426952121298173980) (lf 15503515783) (lf 15503515783)) (lf 761941) (lf 16846119099) (lf 864776899690758172))) (node (node (node (lf 10134560903) (lf 1008901983371526190) (lf 10134560903) (lf 10134560903)) (node (lf 132504104607919) (lf 9372080991117006307372) (lf 132504104607919) (lf 132504104607919)) (lf 9371954918371161194702) (lf 3195149)) (node (node (lf 14429708439) (lf 131955623551060) (lf 14429708439) (lf 14429708439)) (node (lf 12416524441) (lf 1622152) (lf 12416524441) (lf 12416524441)) (lf 1941613) (lf 3342661)) (node (node (lf 6510092319) (lf 1026906486611935260) (lf 6510092319) (lf 6510092319)) (node (lf 1630403) (lf 96768029491236) (lf 1630403) (lf 1630403)) (lf 9224480056518695862450) (lf 102264246198330)) (node (node (lf 3959808045) (lf 7084360458003596869660) (lf 3959808045) (lf 3959808045)) (lf 16711868629) (lf 141304224653533) (lf 783713205909569566))) (node (node (node (lf 1155211) (lf 1026919680415924276) (lf 1155211) (lf 1155211)) (node (lf 434227) (lf 1135039060378615872) (lf 434227) (lf 434227)) (lf 13060772241828668530722) (lf 3244315)) (node (node (lf 6862900449933387776138) (lf 1026943873429831776) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 33539064504365) (lf 891809492638236684) (lf 33539064504365) (lf 33539064504365)) (lf 130307497500845) (lf 3277151)) (node (node (lf 29140078370853) (lf 810742500590780460) (lf 29140078370853) (lf 29140078370853)) (node (lf 1794253) (lf 120958090969136) (lf 1794253) (lf 1794253)) (lf 16980549813) (lf 138548129915004)) (node (node (lf 7315234829) (lf 8412490003615593103390) (lf 7315234829) (lf 7315234829)) (lf 6376104027) (lf 141304358887647) (lf 1144001176099864606))) (node (node (node (lf 1215997190170861574) (lf 131953878720570) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 93696104730989123072213014) (lf 1144052859924365436) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 134155788370084) (lf 3244331)) (node (node (lf 499741) (lf 1117018065000661092) (lf 499741) (lf 499741)) (node (lf 1564735) (lf 11006148622) (lf 1564735) (lf 1564735)) (lf 132507192058031) (lf 3391859)) (node (node (lf 125906229502117) (lf 131954281414720) (lf 125906229502117) (lf 125906229502117)) (node (lf 1695823) (lf 14899789918) (lf 1695823) (lf 1695823)) (lf 16712114361) (lf 1026927927625547800)) (node (node (lf 129754184654988) (lf 1080989266169593896) (lf 129754184654988) (lf 129754184654988)) (lf 68725718605909) (lf 70926889590849) (lf 1026927928699289640)))) (node (node (node (node (lf 1335435) (lf 1035922481624170540) (lf 1335435) (lf 1335435)) (node (lf 35737416622121) (lf 7084387488397454164012) (lf 35737416622121) (lf 35737416622121)) (lf 9298167940976408625308) (lf 141303956250849)) (node (node (lf 1243022086335823890) (lf 1135012668542779456) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 4362543145) (lf 14899634270) (lf 4362543145) (lf 4362543145)) (lf 1925227) (lf 3326269)) (node (node (lf 6375596047) (lf 1144050654123114616) (lf 6375596047) (lf 6375596047)) (node (lf 70922862567473) (lf 8191147086930162090010) (lf 70922862567473) (lf 70922862567473)) (lf 111830139851395718072385586) (lf 83572548526104)) (node (node (lf 3825541157) (lf 8412471988117571960860) (lf 3825541157) (lf 3825541157)) (lf 134155184283858) (lf 70926889492541) (lf 1008913529384468508))) (node (node (node (lf 13356032135) (lf 131953073414190) (lf 13356032135) (lf 13356032135)) (node (lf 132503030833321) (lf 7084387492795500675124) (lf 132503030833321) (lf 132503030833321)) (lf 9371954918370892693662) (lf 3326221)) (node (node (lf 10268893321) (lf 1135023663659057236) (lf 10268893321) (lf 10268893321)) (node (lf 4094124059) (lf 15973023854) (lf 4094124059) (lf 4094124059)) (lf 1639378441399517228) (lf 3293515)) (node (node (lf 6510092313) (lf 1144000076923781148) (lf 6510092313) (lf 6510092313)) (node (lf 21744091220) (lf 120957285662756) (lf 21744091220) (lf 21744091220)) (lf 8121131093) (lf 116561319952468)) (node (node (lf 1342130966965354530) (lf 8412724189696705167388) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 16711868569) (lf 1153060609606975708) (lf 954849991749959710))) (node (node (node (lf 17985536013) (lf 131953476067380) (lf 17985536013) (lf 17985536013)) (node (lf 1466531) (lf 1117024664016584800) (lf 1466531) (lf 1466531)) (lf 15504007331) (lf 3178785)) (node (node (lf 8043618172539877081226) (lf 131956429316192) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723570860077) (lf 9445525676248111906828) (lf 68723570860077) (lf 68723570860077)) (lf 8855504637150434525356) (lf 3309923)) (node (node (lf 10773348923201055662114) (lf 131952939237420) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1794255) (lf 140749300564016) (lf 1794255) (lf 1794255)) (lf 9298276040562678857908) (lf 711652313336627224)) (node (node (lf 59927477755949) (lf 1080989265498505246) (lf 59927477755949) (lf 59927477755949)) (lf 6376087579) (lf 9445881521099734106302) (lf 810740301231980584))) (node (node (node (lf 97316510998665) (lf 1135014320964337722) (lf 97316510998665) (lf 97316510998665)) (node (lf 1515671) (lf 16577036300) (lf 1515671) (lf 1515671)) (lf 131407143297191) (lf 3178801)) (node (node (lf 6241624093) (lf 1144039662764933220) (lf 6241624093) (lf 6241624093)) (node (lf 8523358271) (lf 13288046606) (lf 8523358271) (lf 8523358271)) (lf 131407411994799) (lf 3424633)) (node (node (lf 8412490009117514285188) (lf 131956697333860) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14966972615) (lf 122060555403356) (lf 14966972615) (lf 14966972615)) (lf 8523849851) (lf 1116976279800709144)) (node (node (lf 3288719375) (lf 9150620980841263448104) (lf 3288719375) (lf 3288719375)) (lf 12839366271999406669852) (lf 14167680481138641207360) (lf 131954482937896))))) (node (node (node (node (node (lf 286739) (lf 1144006673658003496) (lf 286739) (lf 286739)) (node (lf 4228243471) (lf 7084333445201925619756) (lf 4228243471) (lf 4228243471)) (lf 123709890977949) (lf 141304358969569)) (node (node (lf 11812348040) (lf 963877535526600768) (lf 11812348040) (lf 11812348040)) (node (lf 1564839) (lf 12013928496) (lf 1564839) (lf 1564839)) (lf 9076870067985174806694) (lf 3391797)) (node (node (lf 121506572230797) (lf 1135033563021803622) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575599) (lf 14764703758) (lf 12953575599) (lf 12953575599)) (lf 9372026984762365821102) (lf 3375485)) (node (node (lf 6912548903) (lf 136355549151352) (lf 6912548903) (lf 6912548903)) (node (lf 14698586323) (lf 130856782774366) (lf 14698586323) (lf 14698586323)) (lf 17114833147) (lf 756690508633669660))) (node (node (node (lf 7158066364012550996100) (lf 1135014320024813612) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1369129474381414440) (lf 9298023798844391161900) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 69825364451359) (lf 9482770506747171569856)) (node (node (lf 5838675991) (lf 963886881576763476) (lf 5838675991) (lf 5838675991)) (node (lf 12953526453) (lf 17181335680) (lf 12953526453) (lf 12953526453)) (lf 909419) (lf 3522881)) (node (node (lf 122058542669974) (lf 711654512695427100) (lf 122058542669974) (lf 122058542669974)) (node (lf 141300197695665) (lf 999883785980313626) (lf 141300197695665) (lf 141300197695665)) (lf 2056439) (lf 107212988088350)) (node (node (lf 101716168319113) (lf 6862963500321660567580) (lf 101716168319113) (lf 101716168319113)) (lf 14967038163) (lf 114852675792889672121417788) (lf 1116978478823964700))) (node (node (node (lf 92919001391241) (lf 864790093830291508) (lf 92919001391241) (lf 92919001391241)) (node (lf 132504104607913) (lf 8412724209487914467392) (lf 132504104607913) (lf 132504104607913)) (lf 8657838173) (lf 3326223)) (node (node (lf 10404224882845128286226) (lf 1026938372113596502) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1126004372998078618) (lf 891797398010150924) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 132507057823949) (lf 3539287)) (node (node (lf 1335331) (lf 1026907586123563038) (lf 1335331) (lf 1335331)) (node (lf 1035941177349128326) (lf 9445795905419894161444) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 7852433461) (lf 125357412974692)) (node (node (lf 3288702989) (lf 1080990364875931676) (lf 3288702989) (lf 3288702989)) (lf 136354475983060) (lf 70927023726687) (lf 1035935127282958366))) (node (node (node (lf 112711552868493) (lf 1135014320561684532) (lf 112711552868493) (lf 112711552868493)) (node (lf 93091568025198314593337380) (lf 1080990369707769956) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 827429) (lf 3178789)) (node (node (lf 6241361947) (lf 1144037459983581280) (lf 6241361947) (lf 6241361947)) (node (lf 68723839311917) (lf 122055186694156) (lf 68723839311917) (lf 68723839311917)) (lf 69826438291503) (lf 3309933)) (node (node (lf 125905424130211) (lf 1135006071808557108) (lf 125905424130211) (lf 125905424130211)) (node (lf 1925339) (lf 14764703804) (lf 1925339) (lf 1925339)) (lf 2040055) (lf 864774700667502616)) (node (node (lf 59927477723149) (lf 6862972514117985091624) (lf 59927477723149) (lf 59927477723149)) (lf 14967070931) (lf 70927023841401) (lf 954855489308098600)))) (node (node (node (node (lf 1335429) (lf 864785695783780396) (lf 1335429) (lf 1335429)) (node (lf 104465417232550) (lf 9150368781461153497132) (lf 104465417232550) (lf 104465417232550)) (lf 139103053717661) (lf 141304358772929)) (node (node (lf 14161207443) (lf 1026927930309902400) (lf 14161207443) (lf 14161207443)) (node (lf 2023591) (lf 2023484) (lf 2023591) (lf 2023591)) (lf 991335) (lf 3408183)) (node (node (lf 120956816408716) (lf 136355549569144) (lf 120956816408716) (lf 120956816408716)) (node (lf 12819325087) (lf 17180917774) (lf 12819325087) (lf 12819325087)) (lf 132507192107185) (lf 3539325)) (node (node (lf 15503515811) (lf 1144052853481914492) (lf 15503515811) (lf 15503515811)) (node (lf 8043744303020015894674) (lf 140753461313646) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17114816731) (lf 810733704162213916))) (node (node (node (lf 1105927) (lf 837765197531136046) (lf 1105927) (lf 1105927)) (node (lf 97318524493969) (lf 9150611975841031946284) (lf 97318524493969) (lf 97318524493969)) (lf 105785658223678075989245982) (lf 3318163)) (node (node (lf 10268893319) (lf 1026937276360065108) (lf 10268893319) (lf 10268893319)) (node (lf 12953526441) (lf 11006967844) (lf 12953526441) (lf 12953526441)) (lf 16846266603) (lf 3227973)) (node (node (lf 6509813789) (lf 837755302262030364) (lf 6509813789) (lf 6509813789)) (node (lf 140750441922736) (lf 129752707727386) (lf 140750441922736) (lf 140750441922736)) (lf 2056371) (lf 95667176431662)) (node (node (lf 792726454291169416) (lf 9371720694350722990108) (lf 792726454291169416) (lf 792726454291169416)) (lf 14430036119) (lf 139105067180253) (lf 756691608145297438))) (node (node (node (lf 756688309476966532) (lf 963869285632622644) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8855234388183685070992) (lf 9371954901322555981888) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 17248821469) (lf 3293461)) (node (node (lf 10404369013426501148690) (lf 1135024763170685014) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 35738222026797) (lf 738667308729532428) (lf 35738222026797) (lf 35738222026797)) (lf 132507057627309) (lf 3342685)) (node (node (lf 15235063971) (lf 131952670801960) (lf 15235063971) (lf 15235063971)) (node (lf 181426532859982) (lf 13288996912) (lf 181426532859982) (lf 181426532859982)) (lf 16712114357) (lf 16107724944)) (node (node (lf 7315234853) (lf 6862945487022662680606) (lf 7315234853) (lf 7315234853)) (lf 136354475983000) (lf 115457101795695841518534718) (lf 1116999920575774750))) (node (node (node (lf 7527046280383705464964) (lf 1008908580441292858) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1098979476296319140) (lf 1117024664419237990) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 134156258156770) (lf 3326245)) (node (node (lf 33537051025421) (lf 131956697292900) (lf 33537051025421) (lf 33537051025421)) (node (lf 95507501207548606221221916) (lf 9445795892225754628108) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 132507192090855) (lf 3285391)) (node (node (lf 125905692598437) (lf 954868683783176256) (lf 125905692598437) (lf 125905692598437)) (node (lf 15906611405) (lf 17180917820) (lf 15906611405) (lf 15906611405)) (lf 2039929) (lf 963853892469833752)) (node (node (lf 130303739076749) (lf 8412553059507934543912) (lf 130303739076749) (lf 130303739076749)) (lf 16846119067) (lf 70927023808577) (lf 1008898684836642856)))) (node (node (node (node (lf 1335431) (lf 1008900883859898412) (lf 1335431) (lf 1335431)) (node (lf 1071961176731410598) (lf 7084360466799689891884) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 9298167940976811344028) (lf 141304224686305)) (node (node (lf 5704491033) (lf 131954483134528) (lf 5704491033) (lf 5704491033)) (node (lf 4362543157) (lf 14765416540) (lf 4362543157) (lf 4362543157)) (lf 8120999977) (lf 3391803)) (node (node (lf 2080595983) (lf 139654084452478) (lf 2080595983) (lf 2080595983)) (node (lf 17114325151) (lf 90170288537626) (lf 17114325151) (lf 17114325151)) (lf 140753663541424) (lf 3441023)) (node (node (lf 8486285992611741450374) (lf 1080950782456741916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 958549) (lf 9372081034554964132026) (lf 878307490923020316))) (node (node (node (lf 11208302727) (lf 1008913530592428078) (lf 11208302727) (lf 11208302727)) (node (lf 132503030849681) (lf 8486529190285791756334) (lf 132503030849681) (lf 132503030849681)) (lf 8265145767599913156766) (lf 3244301)) (node (node (lf 14429642887) (lf 131955624009812) (lf 14429642887) (lf 14429642887)) (node (lf 16711622825) (lf 14765064284) (lf 16711622825) (lf 16711622825)) (lf 68726792429613) (lf 3162443)) (node (node (lf 4362313753) (lf 131951865495580) (lf 4362313753) (lf 4362313753)) (node (lf 1728707) (lf 11006345252) (lf 1728707) (lf 1728707)) (lf 2007157) (lf 107214867136570)) (node (node (lf 1342104577880981538) (lf 7084387479601361141788) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 14430150809) (lf 139104664527069) (lf 878300893987373086))) (node (node (node (lf 1269899) (lf 1026927929504596020) (lf 1269899) (lf 1269899)) (node (lf 483379) (lf 1144046259633373248) (lf 483379) (lf 483379)) (lf 15504023779) (lf 3277083)) (node (node (lf 8043492070650799079562) (lf 1035951068926492768) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 33539064504349) (lf 96766418878476) (lf 33539064504349) (lf 33539064504349)) (lf 139104127393965) (lf 3318163)) (node (node (lf 55528357437477) (lf 837764098355052588) (lf 55528357437477) (lf 55528357437477)) (node (lf 1925325) (lf 122057602613296) (lf 1925325) (lf 1925325)) (lf 16443547861) (lf 138551552508028)) (node (node (lf 33538393350181) (lf 1080958479172468766) (lf 33538393350181) (lf 33538393350181)) (lf 6241869851) (lf 141304358887615) (lf 774711504212951080))) (node (node (node (lf 1216014782356905990) (lf 1116994971498381370) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1515699) (lf 1466504) (lf 1515699) (lf 1515699)) (lf 134156258156708) (lf 3260715)) (node (node (lf 761885) (lf 1135032459752079460) (lf 761885) (lf 761885)) (node (lf 4362592315) (lf 11811553294) (lf 4362592315) (lf 4362592315)) (lf 140203907735759) (lf 3252619)) (node (node (lf 125906229436549) (lf 1116998270368809024) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449862223) (lf 15839314028) (lf 7449862223) (lf 7449862223)) (lf 17249018041) (lf 1035911486507892760)) (node (node (lf 129753983254668) (lf 9150611973642008690728) (lf 129753983254668) (lf 129753983254668)) (lf 68725987057749) (lf 70926889394241) (lf 1035920282600914984)))) (node (node (node (node (lf 1597579) (lf 131952939196460) (lf 1597579) (lf 1597579)) (node (lf 35737416605737) (lf 9297996777246626889772) (lf 35737416605737) (lf 35737416605737)) (lf 1826911) (lf 141303956250817)) (node (node (lf 1243039678521868306) (lf 1135014321366990912) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 4362543129) (lf 16577708126) (lf 4362543129) (lf 4362543129)) (lf 7449976939) (lf 3350935)) (node (node (lf 52228882915343) (lf 1144050657881211000) (lf 52228882915343) (lf 52228882915343)) (node (lf 8657575997) (lf 9445525683944693301274) (lf 8657575997) (lf 8657575997)) (lf 2056437) (lf 107212585435160)) (node (node (lf 92919941079177) (lf 8486258964412544385052) (lf 92919941079177) (lf 92919941079177)) (lf 1761367) (lf 70926889361469) (lf 1026906486276390940))) (node (node (node (lf 84122371432583) (lf 131954482987054) (lf 84122371432583) (lf 84122371432583)) (node (lf 106114751766673) (lf 9297996781644673400884) (lf 106114751766673) (lf 106114751766673)) (lf 9371950412022486253726) (lf 3162383)) (node (node (lf 12416393353) (lf 1135023667417153620) (lf 12416393353) (lf 12416393353)) (node (lf 8254890043) (lf 17180983424) (lf 8254890043) (lf 8254890043)) (lf 13429788191944845590572) (lf 3342667)) (node (node (lf 1297071879068287000) (lf 756691608480841758) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 127008023109831) (lf 122056797306916) (lf 127008023109831) (lf 127008023109831)) (lf 8121131061) (lf 117660831580246)) (node (node (lf 1342130966965370914) (lf 9150593952646429409308) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 16711950549) (lf 1153060609606910172) (lf 954870333990141982))) (node (node (node (lf 147337511141389) (lf 131954483036212) (lf 147337511141389) (lf 147337511141389)) (node (lf 1466515) (lf 1135039062526099552) (lf 1466515) (lf 1466515)) (lf 8634112179769926238370) (lf 3211553)) (node (node (lf 1286173) (lf 1117015862219309152) (lf 1286173) (lf 1286173)) (node (lf 35738221977645) (lf 9395732492) (lf 35738221977645) (lf 35738221977645)) (lf 9298240007368015970476) (lf 3178861)) (node (node (lf 10773348927599370608674) (lf 1116987275252531244) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1925327) (lf 8707854091473201627184) (lf 1925327) (lf 1925327)) (lf 991351) (lf 756688309610414104)) (node (node (lf 59926672416781) (lf 6420241649148895789096) (lf 59926672416781) (lf 59926672416781)) (lf 14967087323) (lf 9445881521099733975230) (lf 878300894658461736))) (node (node (node (lf 96766755176584) (lf 1144016569262653498) (lf 96766755176584) (lf 96766755176584)) (node (lf 2023609) (lf 1466382) (lf 2023609) (lf 2023609)) (lf 1108016365720846534) (lf 3211569)) (node (node (lf 4093878285) (lf 131956831510630) (lf 4093878285) (lf 4093878285)) (node (lf 8523341883) (lf 491534) (lf 8523341883) (lf 8523341883)) (lf 140203773452463) (lf 3449251)) (node (node (lf 8412526037914533249156) (lf 1117018061578109028) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16040714439) (lf 129757136912476) (lf 16040714439) (lf 16040714439)) (lf 8389615723) (lf 1116999920173121560)) (node (node (lf 7449485359) (lf 1117024660258488360) (lf 7449485359) (lf 7449485359)) (lf 12839492374438441861148) (lf 141304359002361) (lf 1116985075893731368))))) (node (node (node (node (node (lf 1106053) (lf 1144021519011135528) (lf 1106053) (lf 1106053)) (node (lf 7449468943) (lf 7822203208151649861676) (lf 7449468943) (lf 7449468943)) (lf 139103053766813) (lf 141304358969537)) (node (node (lf 96766755176584) (lf 1008911878976176192) (lf 96766755176584) (lf 96766755176584)) (node (lf 1564823) (lf 491571) (lf 1564823) (lf 1564823)) (lf 8121016421) (lf 3424565)) (node (node (lf 10537353356) (lf 1144040758518464614) (lf 10537353356) (lf 10537353356)) (node (lf 12953575583) (lf 14898937870) (lf 12953575583) (lf 12953575583)) (lf 9372026984762097385646) (lf 3391869)) (node (node (lf 11745435815) (lf 139654084034686) (lf 11745435815) (lf 11745435815)) (node (lf 14295916691) (lf 140752387571806) (lf 14295916691) (lf 14295916691)) (lf 16980599019) (lf 878294296783290396))) (node (node (node (lf 9463472261) (lf 1144008872681259052) (lf 9463472261) (lf 9463472261)) (node (lf 97318524526737) (lf 9371810775139363586092) (lf 97318524526737) (lf 97318524526737)) (lf 69825364418591) (lf 9482770506746634698944)) (node (node (lf 5838725143) (lf 1008922874092453972) (lf 5838725143) (lf 5838725143)) (node (lf 12416622761) (lf 9396355084) (lf 12416622761) (lf 12416622761)) (lf 876643) (lf 3547567)) (node (node (lf 999903581552459926) (lf 756690508969213980) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115624272048) (lf 13288816666) (lf 106115624272048) (lf 106115624272048)) (lf 2023603) (lf 92368641548328)) (node (node (lf 101716705222793) (lf 7084324429206577840156) (lf 101716705222793) (lf 101716705222793)) (lf 14430134471) (lf 114852675792886373586534460) (lf 1116999920441557020))) (node (node (node (lf 6198790635083801870468) (lf 878307492533633076) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 132503030800529) (lf 1080987068756918336) (lf 132503030800529) (lf 132503030800529)) (lf 15101321437) (lf 3178773)) (node (node (lf 10404368998033204142098) (lf 1026938375871692886) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 137451504287898) (lf 84671790792716) (lf 137451504287898) (lf 137451504287898)) (lf 132507057823917) (lf 3178845)) (node (node (lf 303139) (lf 131951999713310) (lf 303139) (lf 303139)) (node (lf 8486466157489704943750) (lf 11811651632) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16980582645) (lf 126453502009446)) (node (node (lf 7315267629) (lf 9150620974244193681436) (lf 7315267629) (lf 7315267629)) (lf 123159665344664) (lf 115457138711704186634747998) (lf 131951999672350))) (node (node (node (lf 112711552966797) (lf 1144013270727770164) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702591025317) (lf 9150621013826612281444) (lf 134702591025317) (lf 134702591025317)) (lf 7315693605) (lf 3195173)) (node (node (lf 1946378253) (lf 1144037463741677664) (lf 1946378253) (lf 1946378253)) (node (lf 68723839311901) (lf 129751768203276) (lf 68723839311901) (lf 68723839311901)) (lf 13503516619794991923246) (lf 3342701)) (node (node (lf 99517413499043) (lf 864793392700719162) (lf 99517413499043) (lf 99517413499043)) (node (lf 1794187) (lf 14898937916) (lf 1794187) (lf 1794187)) (lf 2089207) (lf 878307490654584856)) (node (node (lf 97318390243469) (lf 8412499016312405999656) (lf 97318390243469) (lf 97318390243469)) (lf 16846151899) (lf 70927023841377) (lf 954870334661230632)))) (node (node (node (node (lf 1597573) (lf 878307491996762156) (lf 1597573) (lf 1597573)) (node (lf 1071961176731410598) (lf 9297942734051098345516) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 139103053652125) (lf 141304224751857)) (node (node (lf 14161240211) (lf 1035933476740448320) (lf 14161240211) (lf 14161240211)) (node (lf 2023575) (lf 1622195) (lf 2023575) (lf 2023575)) (lf 8121016361) (lf 3506487)) (node (node (lf 120956816408716) (lf 138554572365948) (lf 120956816408716) (lf 120956816408716)) (node (lf 17114325179) (lf 1062970465587003406) (lf 17114325179) (lf 17114325179)) (lf 141303419363505) (lf 3359103)) (node (node (lf 11745419399) (lf 6420178592157042720796) (lf 11745419399) (lf 11745419399)) (node (lf 1744981) (lf 8707863122861712195676) (lf 1744981) (lf 1744981)) (lf 17114816699) (lf 878300893853155356))) (node (node (node (lf 1543626759) (lf 878307492130979886) (lf 1543626759) (lf 1543626759)) (node (lf 132503030849705) (lf 9298276000423524368428) (lf 132503030849705) (lf 132503030849705)) (lf 140202833862815) (lf 3547567)) (node (node (lf 14429659287) (lf 1035944471856726100) (lf 14429659287) (lf 14429659287)) (node (lf 12953526425) (lf 11812274224) (lf 12953526425) (lf 12953526425)) (lf 16040943843) (lf 3260741)) (node (node (lf 4362330137) (lf 864776900026302492) (lf 4362330137) (lf 4362330137)) (node (lf 1153027620231119024) (lf 130852219371546) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1859795) (lf 107214061830190)) (node (node (lf 828759099802173576) (lf 7084333436405832597532) (lf 828759099802173576) (lf 828759099802173576)) (lf 9076798001593970114710) (lf 141304224719085) (lf 878294296917508126))) (node (node (node (lf 756688309946753158) (lf 1008905281906409524) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 8855301943827497320592) (lf 1080989267780206656) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 140752589668572) (lf 3162395)) (node (node (lf 87421711769747) (lf 1144031962425442390) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738222026781) (lf 90169349013516) (lf 35738222026781) (lf 35738222026781)) (lf 139104127590605) (lf 3162463)) (node (node (lf 1017911383462019235) (lf 1116985076229275688) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1695949) (lf 1071965574777389104) (lf 1695949) (lf 1695949)) (lf 16980549861) (lf 136349106659448)) (node (node (lf 4094009357) (lf 6420241643651337650206) (lf 4094009357) (lf 4094009357)) (lf 136354475966616) (lf 141304358985967) (lf 1134993976845107230))) (node (node (node (lf 7527046286980976582794) (lf 1026922978950807610) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 134152566751396) (lf 1135043461646352504) (lf 134152566751396) (lf 134152566751396)) (lf 1099008066820260004) (lf 3162411)) (node (node (lf 51129237069837) (lf 131956697751652) (lf 51129237069837) (lf 51129237069837)) (node (lf 95509714830349899919622172) (lf 792718200033984526) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 140203907735787) (lf 3309935)) (node (node (lf 125906229469349) (lf 1008911879311720512) (lf 125906229469349) (lf 125906229469349)) (node (lf 14832738445) (lf 1153051255569743932) (lf 14832738445) (lf 14832738445)) (lf 13872528070710259515448) (lf 1008889888743620632)) (node (node (lf 96768634421388) (lf 9150422822457658785832) (lf 96768634421388) (lf 96768634421388)) (lf 9224371956933029675162) (lf 70927023611969) (lf 1008913530189774888)))) (node (node (node (node (lf 1597575) (lf 1026915282369413164) (lf 1597575) (lf 1597575)) (node (lf 130854635823270) (lf 8412526040109193527340) (lf 130854635823270) (lf 130854635823270)) (lf 9298167940976811278492) (lf 141304224686273)) (node (node (lf 5704687641) (lf 1116998270033264704) (lf 5704687641) (lf 5704687641)) (node (lf 3825639449) (lf 14764925020) (lf 3825639449) (lf 3825639449)) (lf 827433) (lf 3178813)) (node (node (lf 6375596059) (lf 1135043454868357240) (lf 6375596059) (lf 6375596059)) (node (lf 1581121) (lf 96767358402586) (lf 1581121) (lf 1581121)) (lf 140753663525040) (lf 3539327)) (node (node (lf 1384489) (lf 9150296715071022415900) (lf 1384489) (lf 1384489)) (lf 14832804051) (lf 2072701) (lf 954870333855924252))) (node (node (node (lf 13355786375) (lf 1026916381881040942) (lf 13355786375) (lf 13355786375)) (node (lf 106114751766697) (lf 9150611976940543574062) (lf 106114751766697) (lf 106114751766697)) (lf 9371954918371161194654) (lf 3260685)) (node (node (lf 1253401) (lf 1117009265149542484) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 14899282014) (lf 16711622809) (lf 16711622809)) (lf 1639378441399517284) (lf 3195211)) (node (node (lf 6509797401) (lf 1116978479159509020) (lf 6509797401) (lf 6509797401)) (node (lf 1859779) (lf 990882084149493796) (lf 1859779) (lf 1859779)) (lf 8389599349) (lf 105562781081664)) (node (node (lf 1342130966160048162) (lf 8412580074508629049372) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 16711950551) (lf 9445872513900345131228) (lf 864777999202385950))) (node (node (node (lf 1155085) (lf 1035926879670681652) (lf 1155085) (lf 1155085)) (node (lf 1482931) (lf 8412724220483030745172) (lf 1482931) (lf 1482931)) (lf 15772459235) (lf 3293467)) (node (node (lf 8043618172539944263818) (lf 1035951072684589152) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723570860085) (lf 8117360102938608271372) (lf 68723570860085) (lf 68723570860085)) (lf 9298240007368016167116) (lf 3342687)) (node (node (lf 55528894308389) (lf 864785696119324716) (lf 55528894308389) (lf 55528894308389)) (node (lf 1679499) (lf 129754184122416) (lf 1679499) (lf 1679499)) (lf 16443547829) (lf 139647641542782)) (node (node (lf 26941055082509) (lf 1080959578684112926) (lf 26941055082509) (lf 26941055082509)) (lf 6376087635) (lf 140204578824415) (lf 878296496611885096))) (node (node (node (lf 1216014783430647814) (lf 1116999922454822970) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1564857) (lf 2023560) (lf 1564857) (lf 1564857)) (lf 1892455) (lf 3309867)) (node (node (lf 4093878285) (lf 1135032463510175844) (lf 4093878285) (lf 4093878285)) (node (lf 4362592303) (lf 999895880608120846) (lf 4362592303) (lf 4362592303)) (lf 140203907735727) (lf 3375481)) (node (node (lf 6641602578041397330052) (lf 1135012668878323776) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6375989263) (lf 15973531758) (lf 6375989263) (lf 6375989263)) (lf 1153058410315284664) (lf 131951597019160)) (node (node (lf 1062946280693858444) (lf 9298185926231953539112) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 68725987057693) (lf 70926620958785) (lf 1035935127954047016)))) (node (node (node (node (lf 1335443) (lf 131954482970668) (lf 1335443) (lf 1335443)) (node (lf 11215908654132681343016) (lf 8412580083304722071596) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 69825498701911) (lf 141303419248833)) (node (node (lf 1243039680132513810) (lf 1144019867797536832) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 8120705081) (lf 15839158380) (lf 8120705081) (lf 8120705081)) (lf 7315742819) (lf 3375425)) (node (node (lf 104464276209814) (lf 1144052853146370172) (lf 104464276209814) (lf 104464276209814)) (node (lf 8657575985) (lf 108861986406426) (lf 8657575985) (lf 8657575985)) (lf 2007267) (lf 85771571781660)) (node (node (lf 97318121824393) (lf 1080956280014962716) (lf 97318121824393) (lf 97318121824393)) (lf 12618104422856248672278) (lf 68726792364093) (lf 1026927927893983260))) (node (node (node (lf 92918464454791) (lf 1116999921649516590) (lf 92918464454791) (lf 92918464454791)) (node (lf 132504104607917) (lf 9298023803242437673012) (lf 132504104607917) (lf 132504104607917)) (lf 1843297) (lf 3211535)) (node (node (lf 101165338640520) (lf 1144030862913814612) (lf 101165338640520) (lf 101165338640520)) (node (lf 94905178124558541550665754) (lf 9395355660) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1639378441399468076) (lf 3359063)) (node (node (lf 1297089471254331416) (lf 774706006990356510) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 127008023044231) (lf 129753378816036) (lf 127008023044231) (lf 127008023044231)) (lf 8389566565) (lf 123154967126112)) (node (node (lf 1417261) (lf 1080989265364287516) (lf 1417261) (lf 1417261)) (lf 15101239449) (lf 1139548161054703836) (lf 1008893187278503966))) (node (node (node (lf 147337511141389) (lf 1116991672963498036) (lf 147337511141389) (lf 147337511141389)) (node (lf 1482805) (lf 9298276029010826690656) (lf 1482805) (lf 1482805)) (lf 1876069) (lf 3277089)) (node (node (lf 237595) (lf 1117015865977405536) (lf 237595) (lf 237595)) (node (lf 35738221977629) (lf 990868890009960460) (lf 35738221977629) (lf 35738221977629)) (lf 9298226494919463764140) (lf 3195245)) (node (node (lf 10773348927599370633253) (lf 864786795630952494) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 1695883) (lf 8707863098672456384560) (lf 1695883) (lf 1695883)) (lf 1040503) (lf 774702708119928856)) (node (node (lf 33538124849165) (lf 7084324435803647606824) (lf 33538124849165) (lf 33538124849165)) (lf 14832853203) (lf 9445881518900173848766) (lf 837761898996252712))) (node (node (node (lf 9731932296) (lf 954868683447631936) (lf 9731932296) (lf 9731932296)) (node (lf 1564851) (lf 2023438) (lf 1564851) (lf 1564851)) (lf 1108016365720846502) (lf 3309873)) (node (node (lf 6241361933) (lf 131956831969382) (lf 6241361933) (lf 6241361933)) (node (lf 8523341871) (lf 122052099407886) (lf 8523341871) (lf 8523341871)) (lf 9372026984762366017742) (lf 3539321)) (node (node (lf 8412526040113556504708) (lf 1135032460087623780) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16040845519) (lf 130856648556636) (lf 16040845519) (lf 16040845519)) (lf 8389615675) (lf 1134990678310223896)) (node (node (lf 26941189316623) (lf 9298275998224501112872) (lf 26941189316623) (lf 26941189316623)) (lf 12839492372788973043740) (lf 141304359002353) (lf 1116999921246863400))))))
set_option maxRecDepth 524288 in
private def p20070 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e8411f87888ebf1d7c11f87769193015402981071191232e02a8053020e095c13582a5119623362f585f7113e20344498585099616e243fc05506ae0d9c0298107082e006c00481bf10fe095c137826b02f60a9446585eb0bee227c4498585098616e2465c76f11961e6243fc05506ae0d9c0298107082e21fc464c84f0ede024c3cc487f837e006c004817700aa014c08385eb0bee233443f88cf119121fe2d6887e919f0cb402a8bdd00a6041c2dc88cf02a62cd43c8c2e905a61e42467c85b10ce14342b383090bb5233602a8053020e1d7409b8784919704d444348c98eca04dc3c9487f892a0cc43ce81370ee1218e42785f110c51eee3bd88e10be6221a3bdc5f10bee226a050c8af01410b260558123862a047a050c2c90f4a1eec050885f00aa048c43f88dd026e04b409c877b0f96225c05588b7860e047a43fc3bf01261dea091c7a506ce0d5c02a80530826111c09087cb025621fa090c121050e048a3ddc2c90142217c02a8053116e04243d280930ef60efc46e805500a611143dd48b78592028402a8053021222dc42f80990f49230e09f88bf8c6622ee381865c9167153c261846d0a5216da457c05500a6041a451c5530b751a9631786a490ff1d3c485889710af092404147bb81e2037c56440a185920284008800910fe1dec154885700961eec46e8497121623c42ab88a3122e17d42f3889712360924453c309065d1eee16480a110fe1dec42b80090022012c00e835f07720d0c5f08491092e242c48088f10ad211542ab87bb08d9215e16488569147124448589010986220e22a846c90ff002400880b7009a215e0298bf4909b0c0c16047f5854a09aa3f4c2a50ec31564228c25704d50b2622882c9014215841ce835f003a00441a1849110ae1d84360c5650a921ff413c85768ac315942a682ab0aed11462b280a108a215dc2a4854b0d820f0c2b047bb8a1a11f2360c56508a215dc2a4854b0a8e147405087bb0fd21b0445d88ab0bce22cc45f83090bb613c424588ae8d830284164856508a215dc2a485470a961fa43dd851d073a125c47a85e711f20c242ee8bf70d811eee3dd87e9892e23423ddc7bb0bea125c47a47bb90fe0ce4445477582762342228c2b7056209e413b82c9073a1594050835f003a00441a18451077a1dd424887bb111e1ff424b888a8f770d7c008801d068609e43f487bb0fea1ff446a85ef120d1ff622a84808feb125c47c85ef11a11fa647e848108aa125c47647bb84f21eec09d88d48f7713c424147758eca2f9c3b785ef0eee1e0c2c285db09e212443ba44518022002415b804d056211443dd46858e121a123ddc05317e11db613d827700aa047a228c09708a221fa3b4c58f0bb9114613d827700aa04bc08f87ba8593159422882c90aed114605085490a9a11443b0c49710a511462a4854b014211441dd85618ac2125c45546c1812e1dc22b0c097092e1dc2228c5490a8e14742b280a1118a233422888c30bea179c44188cb119e0c2424585db09e22322228c54b11460f0c04b876c85930ac415b82c907660ef4441876d0276230a164c451056e0ac41648769114621fc1db813b114d114615582b705621d84422884d076e04ec42742c98142124404b82b7056209dc2b287650eea1db41db876f17ce17bc3bb87830b0a13c42ed40a18ffa15945fc87ed01421f845f485470aee0adc09d875c81432fe43f687f90aca015400d8011056215dc28e85230a6a15242a3854b0a9a1fc440087e50fb6179c1298805061217742ed82c9083a13dc27887df0fea06542bf856108a20a4405083ab0fd20e04360839e97f3004400483c30e4e01345fc4bfd8a8e15da421c843104e06cc43e4bfb8b0a14ca5fcc05300fd2fde1b3835f00aa007400d8011001210d45e6811e97eb01fc3a74bf38aae09b25f8c07f0e352fbe02a805302112fb603f873697d709642b3858f0a6509b612b826c97d320043f085f50fd92f9e3b7877f0bea1d925f2c917123617a444b4be38bea245a5f0c0530105084e38886be8423084414282128c97027435786ed0c952f7e1f180d484d3095c13445c18b8214742de4bdd84b2162c16349eb853e0a644f54a7184b20b0223ac5510b7d11c62b4818d08b611fa198c4710a3e11d2196c33104ee0cb2537ca5114de17a45384bdb8aaa11b2306c60d061217725ecc2b3035d0c8e192832305212f5e1d4834297ab014c0f68371005601b25e9c6e10d5b1bd43564bd1855a06bc14283288747158c1d1434586660d125e7c91b11ba17bc44b41b183ce01b20d6c1ad04f206c25e6c0ab015210d41b380249797123424c87f49037206c24787d49793075c02d82210c661c0c33e4bc78e0219ba5e2c46109712f0e152832a8cef1bb4365462d8c5a19da5e0c6b10cd71b543354bbf87ca14ca338c7030ce12ef61018076974b2e943384bbb87d20daa5d0cba100b52ee625281fd036d2ede0cc8bb588ca056a5d9c04b00920acc0d546c18a361b04379c7090de52ec625184b88d17099413986830e221a2a5d7c1a300952eb633787010c612eae318863d8e0218f25d4c7010c9d2e9e3288ba58e0618fa5d1c6e50daa18e25d0c15b173f18d4334c6f50cd12e761fa85410b450e7e1c0839e9737163c1624b9982ca05c40124b97832212125caca6d091627f25c9c3af015e0f3a5c8c0610221) (ReplayFast.packedGroup 6 0x1e923c2c2ad0612091419445b7814216dc3bdc245065916de3c68bce8187015402980c3081a04322bbc285035511be46c85eb1225030e2a8805517ba028400d800908de030c2c285b90aee21d442f87a505aa242c26184cb11e216dc41045778ace15da061c0a101862f3c35fc5650aef0ad42bb40c381420ab406185bd8aca15da061c2ad06ce0d7c02a88dd10ea217c3d2891b05aa242c1228329060e1f2c21c842301862c92237c5510b7a028435f85bb0b82161423746bf814215442de82ad00aa2f7402986bf0b0a16b43bd886d11b2091419481f3060a20cc40a477b855a014c2f58913048a0ca40f9830510851afe2a885bd00aa2f7405085b90ef611be43c846f109e17ac433446f80aa2f7400d80090d7e17ac489887d048a130c26582d5119205fc23788f88d7f01545ee801b001221b416a86be8ef7028415685670612176c194822b0a1a08dc3d645bd8b7a213c2fb88448b7b1e342c285b900aa2f7400d80090b7a21b43cc888705961afe46c84c3099605fc468846f102916f602a8bdd003600242fb877b11261e4c0df87910986222c2dbc17f08df056446540ef904e1afa050c0a108de17dc2f587850b6e03bc2de87ab0fc220142478495120e23e422a87ed8a9e1f96261846c8fc30abc3efc30906551eae24c87f88b7b1eac3c6446f8f0a16dc050801b00121fb43ef88d90fc2123c24a88d511a211542a784c308de16f40bb47e18f0a1e0c3efc0a10b6e1fb43c2878d0b0a23642b3848f092a235459b88d08fab154c13647ab91261614447478d91fa23923c2c0a10b6e1eec589830901de0abc19545b7915e16da344c30f0fa918be31786888eef04ac39b45b781de206c3c280df00aa00741dc835f00220d0c02980f1158904de02a80530eb903be050813701de16dc2f28499100116de24c880481df16dc077877700a6215c38d475d81e2037c07a8ac881df16dc077875d0f121e0c1c780970f191e262058bee8f07095c152875f8aa609aa3aec81b0b6e03bc02a80530fca10243f4810d0f1118362b487fc8b6f04dc07780a10b6e014c00880090c1a01345f6460d80a6015408485ed0f0604d43d545b780aa111c20581210b6e17b43c1812f0fa516de02a81210f261d9409487b6826f03bc05085670ebe161409b85b7088e102c3ed860d0f8e1d743c981290ec916de05080ef0ebe04dc2db842f0fbe1f823c6c849012a1e323f0c1370b2e170c02988930e96020c11e8be88fbf1f1c3aec12f0eed16de2c285670bba0c3c18987f90eba153c2db84d10f5b21cc40e883a8ebb12544764137826e1f6c24c875d0fc204bc3d641378b0a165c2b383090c1a245c3ea8447093204dc46687de904f1c4437b475f8ace03bc050885b06121d7c3ea84470bbe209c2788bca904f21cc029874b104e020c11e881d8366207242dc0ef10b61dfc44d812f0fb61f3a42dc0a10be612643f0480d8ea617cc39b42298452233a3afc0530ebe203440e88570e552036184880d104e1d2c184880d104e245c396482780a6209c42b883a904f08c4197827904192036406805300220024026807d04921fe440dc4990141203618487d503661cca3edc055085e04823eac05504b22e6a3c4c7db01261e123afc3090f1206fc3bb875f0b7a1ea615283288f130c245e187890b7b014c11f85bd03e51e2602a8053021a216c04987a08b7b014c00d8009047e131c0be81ee81df0284029801b00121e2443180ef102a1ea42de87bb121e0c2411f81f303de0ca426382a502f916f640a87a90b0a236426585bc8f532c4c08788d881df218c3c480a10be217ac406813701de209c4648acc826f20043ea87f9021f132c2e040ef814217c43c480ef0efe0154029813702121ea2077c80d10c61e2402a8053003600242c2881b103a21342e085bb021e21cc26885530f4205f4476885b05aa055c077481b901a0c242b385850bb613c4431878901421704265881a901b02842fb85eb10c61e243dd880d1126227c26585850b79218e050886311fa22cc472c89f0bee2392459c0a110c61eec3c48bf10fda236424a88b311a12fd635186fb8dfa1bea5f8c0a10f7616142fb8893111f1f842b3848f092a223c4458b3789e2115423f82850bb5218e3c4886301412c4e56688e50bca2382566c5f10bd6247a48bc233119d243e46c85f1121d21e63cc85eb0f55218e0df805500a6006c004884d122e17c42f58be910c620043ef88050b82161426185bb021e05ec3f885530f0a1f6c16c815901dd218e0df89170be217ac5f4884d10c621e443e83091625218e0df89170be217ac5f4801b00122fbc566830916261ea416c8b3706520a940bb886302a603ba59bc2490ea503be02a805301dd2c4e2b385c10b0a130c2ed84f1091e12544744acd837e0154029801b00121eac48f82d90b82130c0bd88f902aa03be59b8b1301de2b325f4c36906ae244c48785c10b0a136c5f3c54f0b7520ce0d98832922f0cb446c82490e7d209e2f58913047e209a3c4c78906ae0d9c4578412920304c43db426f84ae09ba3c4c0a107321e2247ec5eb0bda221a467c4f7042123360d987d8909b015412c884c919701540298b1301ce2b32464c0531226232441347f584ae1fd23bdc8cd0ef5232626581f290ff131c0be478986ce0d5c02a8053020e105c43f88cb11922334196875f026e)) (q (ReplayFast.packedGroup 6 0x251a43cc0e301f62ca243ac2bb155521ce00a817a90db00540bb47db81c62b1a3e9c0e30fa51bd631387db0a09192637a864890cf0224065464f8c9e1c043544863830e083a161c2590585216e15b829090af113420b46638d3a198a427c36b108b12c4257853290770c640a0482796e60ddc5804815838e12ea406c58b0585201619b8532900307ec11147fd855e0c9a337c2ef0cde1c0434b47db83f20c5c11147d98dc60bbc34cc6ed0d311f4e15d82ee8c771a7431d47cf81da01723dfc3491075197e376865e8f7719f411147b78cde1c0433d47898e061b223bfc56b0ace10f23b7c56b0ace10ca3b4c2810a6211fa3abc46302b9195637686548ea70834284474f83322f223a3c25d04b60092399c197044919fe36a867e8e5b0064005837100e11b96078805889eb017c5d184b888771b54372443788760d6c21b44ef89ea13bc1b547238ace0c3c3b445dd8ace177238fc58b0b710ad615a81ae84d7095c154826a8dfb0154160c25905811af65f286bd1136179444f46bd8bda17cc48f45cd909e1eec5f188dc8a7320343a744838c76128c34e84498d7a0d32160c30d058104b6106819109fd04ae0958be10ea61124196812d089218041d58814825b2f840958753025a2f8422486190fb61c8a096cbe110b614e4241812d10ae111c39f453990b62f84224812b0a720eac3a98601065914e65f0812b0f121d4a241cbe10e3d1126095836700aa0d7c400844902421bf42198483113623843bf891f0bde1dbc40e4483889201541b3812110020d7c37e84330166047c18682f3050a15ac393841d06d2030c40e83a917c21d1c24184e30a0a142430787fd0e861d5c399874f0a72157c2c185cd053e15bc387c8270e1d120e02a844902420d9c400835f0dfa10cc1d480b3023e0a142b584830e591d1e5f087368e5b2f8402a844902420d9c400835f0dfa10cc1d487270eae1cb43a384e5169d1dde31f86df8e061b7a061c5e301851bf6029808300aa1124090812b0ea6112c061881c889320040958449103a1ddc3ec881d02560d9c1af87b710b610f4029808307721bf23dbc0c30f9d1dde224881d10020d9c1af843910b61efc3db85ef0fa51126400836706be112421c8814889301540298083102a1ddc22481088eff1dfc44d480190da04ac02a88010bfe182444d88e102661dfc16487ce900320740958be101861d4a3ecc0c311351dbe1dd86248ecb015418380b3023d1d6e3ad888710021dba3adc7d90eb61d923ecc13b12010eae1b3805506be10e421983ab116d1c6e184860b065d04ae095805301061cfc3ec88050e3604c4422876d10bf0c1c1934805902a20143ec812b00a6165c1b3835700aa217c1da84110211217e1b3835f17ee0c24219481580aa048442f480580a6020c095859706ce0d5c38f841710ad1f66095805301061cfc2cb836700aa0d7c39b85f5102a201409d87d90c4a048438d83bb086504ae029812b10c621d442d886710e6111c029808317de1c7a439c0530252020c38d486790ce0d9c43a885b06be21cc43c832f06120ee421e487990e6207415680a090eb219c42248738256014c439886290af01540298857158203e458c48738c3e21b602980830e950afe12a82be90cf0154090844b0256014c3ed886381061cda421c27b04ee047a3edc055108504ae0298863103a17a409587db01061d5a095c12b1089218e0958055108a112c090485781c2039456b47118e221c3a095c857062e01540298113010604aa42bc44710ae217e42d884580a6211242dc05510b62c6c08a8af690b7015408b811b15dd215e02a80530fb604842248083103a17a43ab484f8f76225a424c3db023a031a41dc089018d207602980830fb30154029881d0e3e04243ec87231076015422381208d571c0c355472780aa1c9a3ecc0550fb121160418722907701545f0883b0e6e210e183832f04f6047a41dcbe100aa048458e836706be205421980b3023e0c3439982bb169520ce0638821975218c240ec055163a014c0738ada903718ec34e86b28e4f0c44106828b023d08a639380551036028411487d9963a045457c472797c220543ed87228453206c02982290436020c3934229919e014c3ec8083043a086c39582290e59206e5f0875f062e20543ed86fd07720f0c1af8011003a0d0c396874f101a2d440fd8b02902b015400e801b001200441af8805024210c418a811f179a1cfc09d871a900b1c8c099873e8dfb1c8c097871a8d0f1bf434346938e221a4a3adc1330eb52006097813b0f7d1dfe470813b0efd1f1e188820c825704243bb40c38256030c050805500a61f1c223840b02421f843bd87778e3e1ddc39147e1848e020a3e3c0a102561f1c5f787e08ff301545ee47c7848e2f823d6c48d092623a23d0c7370e9e17b43ab413783121202095c0a101861eb44498055026e111c205812102561e8209bc05500a6042409b412b82561f1a3d6c7ad065904de09b87a08f970c143e547e1826e1c7a3e5c187045608323d6c2430e951eae2b28bfc8f330ea421a4793872e14ca3c8c39b07891d7e18984f7030e085a061c0a10186095c153875e81870284061878d8aca0ad45fe446f8626140a061c0c30142236448585f708de224c15687de8b6f0a1413b81ae818702842db878501860d9c1ab88af082604dc3cc87930bee) (ReplayFast.packedGroup 6 0x2e65588037150e2a2c0448115180e2d9c1bb851b07b6194c5d486550ca20d34324865b0c821b4405c8bd7179e2fbc1a1820303fe0804017839d0d2210a42168717088616042e44c0f840601e2589cab1006e0984013807b17ee06c4035806d00962da459a81bf08ce051c58986650cd6301c5d486b116ce23a428d8b65020a2c82606c4a3038e06da605c4a3036d302606c8be301a9301e01b856f866615ba5dec379177930161b7810500d5300e365868a980310fc2268701028110062cc844508012ffe22c834697fb105c20985510b0e14ca27cc3dd0752111c1a384f90865146e044851a97ef01ec0f5806c97bf19dc1a64bad831a116c0a74b5188ce2fb2130c26115f92b762238410959b02f405d82908f7f0dd43474701863e2db2362c4a317890276098809c8d171104566416982d2009228dc11707b6031a1d0c44d08210e0625281b684c32b741308b6501f2016431b86770cbe18c435c863d15622a1c5458b61066600dc2b78b6706ee046c22083d317de10a42158079027e05041fd8031005e0bfc14e83810d221b141d044a1802a05f224fc4a303a606ec5d6805c86e72e9403c426184c203c456e426195ba098402c8631175218f41b68b6106660dcc01680010ade2d9c1bb811b109201e4590805507c61c0421ac33317bd0dce1b6833316a22fbc3df8b6716420dec22383a900aa10d41b9811300e90e5632f864085ef18f45f7426195ba03c413040b9817204f414a809a84c32d841998add16d2146c016856f16ce000402c863106ee046c31e8079156200bc018800315ba016431a86ad08c20cec31b865f0c922a1c545839504c22cd41c880b7027a026c17b82950d150e460148049009a068c041426180b218d4356846106760e541c886370cbe18e4335843b03c6057404b8261027a2f1417b849f0942060228dcbf70a352fe601d829097ef18c431e8bef16ce2fc6199856f006e2ac25f7c37717dd1efe08a87bf00e92fbe08d8074874b0e941c64bab80ea2eac02c4bed893a12e25f4c20700f12f9622f846517ca2cd248dc4a900aa246a1b9c37306f20dac2548b6a97cb07ec1038b4715b62daa5f1c30d0d392e5e5cb863e97c30dc40f6802b00e12f7e25488d89037206c4744bd786fa0dec5b58b6704062f3a073c11d01cd2f3e1bb811d00f12f3625684ab0a652f2e0bb817b08d611425e4c1cb120312940a38900977700540234bb5892626825cdc6b70da12e5e25286b697270e9c1c64b5187ba0f8c5b38b2116470ddc5914b4f803e05ea5a5c633038a016a592c36d08d611a45924b3787d614ca459c5b50b5a23344598532964b233420b84130b5a1e4a56dc4a903d22b6a591c11d00e92c762d78532963716cc26b46e98c7218c4316863d0dd12c6600180769627065c5da4761854e1d82581c45508fd2be62fe85ba95ef0d3c1ae84da95df19a431a805e95b7143426d4ad78caa0d32566c3d307f51ace359863b00b1193e32780ea9593000c0394ac58056079c0344ac38ba610ca075c08901d6031a560c555073527ae1ff86cb11d1193e32788e8923f1184474491b86fe2eea48bc0370049244e1d48340920f241c0db490f8d8e0fea485c4b917a623a2483c6790891240610381b691fb0f4c22440ff81fe017a474c3930675239601481a3008d21162d88844912f128c347480d86fa0d0a38cc6310c7a07ec03c470983f606e2383c58f061e0b0a381c11d109213a60008074834f127410184e8833f067c0d382908e03081c5b546e980ee000c0db46db83f601da292c525112d1b662b58b928adf0dec5eb41b180a606c21cfc563073d15762ae856e8743158c1d045cb8abe172a2e3c55f0b8d17262af85c884cb094c132469d84b2203234dc69d0d3519e634e86788cdb1a7433646598d3a1962322c69d0c891ade38186b68ccf1c0c33346c38db21b0a36ac7090e0d1a56384869488a71b5422946cf8daa1c62347c7010d1d1aee38086e88d731c0436744538db6114a1a6c6b906991ade35b834c8d6b1aec1a6468f8d6a0d32139c68f04e5238602a8120826f15a409b47858c161e1246ec05517bd20ce15089ea81af015406b40d380aa034a06cc05501b1036e02a80da868f0ccc1a3434186660d02163c259058d17862b385e08bb7159c2ed40d580aa03521c6c335071901be029806e80e3014c038406980a601a22efc5670bbd024612e8090890315a424047698ad22e5a242c569090911f62b4847c88ff15a423f434386660d0a22ec33708b9053e12d814e80db014c036406b80a601aa1d7c56b075d149e29387688ddb183c3c640a18bc60282369c6ed0da5039e07380891066017a46cc37d06d523361f088cc8f330dec3cc48d588c21bca377c6d50ddd1bce25181d309e91a362e284e880a300cc028451b83a6016a028c0350521013e027800700a10ff62cf83fc830309cc28d86f30d1905e60c0800d02f123361ef85329197043449447db81ee1f6a45dc62d0cad1a9e131809e8d2309cc35386908ca31c0c32846c9828622ec36448c991922b0c0728ade9193038407c8b228c671c0c31948b7863e25ca459c33506d51b2e36586ed0d5d227e2c685dc9137167c25d488f860e223c09242c584b20c34162459d8b3a25da44bc52909621204284489384b20b12447c27b064d221e18c82228d031a74340487d80c2))) (q (q (ReplayFast.packedGroup 6 0x1f2c18287f1025a187411988f10422083429b82a109c60a2c2ae86f70e2217242e38301083a3152096c305025a08c43a1412d86d20d7c0968210825723e447682ff0af608a42f180550c3e187446888f10a6e04ac3f882a10aba1bdc38885cb083a108c20f87c1118a0c1c29ec0b3024d04ae114861d11e2178c122812b03fa304438a86fb0aba0a8c3b8823b03121eb211dc1af008a1d0a114c81d01860284426886f16de23e4626888b11da1d7c1148837047614f2626cb6f11f2207406180a106d20d5c3c284d718b52dbe40e80c311ea02842f488ed0ef6222a426c0c311ea1a2442688f90bd2222a5a2cc4d10dd207640e8aed80a62b460418742903b207440b8743048223b240ec1bf06d20d5c02a8aed09be207441b81b317ba21ba40ecaed06ae0da40df84db00a62d14568881d046a1d0a568c1c503822b425a2c1bf06d20d5c57684df09b6006c004817f02f615843fc88f110de06cc41b822f042213cc3d64aed80a631845a28c6315da073c5b74c63803600240df817b038e207447682470e8531860e581cd15d92d160298b4503a62b42393c7270f81317e185820c98bb102c464c05500a604343ce82cf11911f5615287d498b71f2c41b8053109a21bc29e823703e514f60d98816853314f414c4c59834605ea626c0551899315e2f4857b0b95315609387c08f6704743d940cb978e2ea40dc81b5069600140654c538aba168c36a86f886e70de41b9890098a32e7c0ae476580aa04841b3835f0eca18643008432989f0a2c10b45838b06172a509c50d14251d6e2c184230b950aae470875a854f0aac228426d8556153413641ef86d20d5c02982a702d607bc0fa826d0476155c2a984d6989b0c2c538473f8e821cfc01248a78562181c4534c4b8a921afa130c07904c2088a624c10500e1311e0a38bb8988b0eb423d829080e70c7c0fd80729803129460041a9851606a2621c1fb044130de154826892270dec4894873875230da378c0c5025e0bb233cc00710e5139e27386790de1310601b83448693195c31681ba818f0dbc0828c2e80e704540a0865d0cb6194431e807900e60d2400080c6987f0a9c1344c3d81f620ea61dc19d029605da35ac46b08d214ca1a6c4a303a20aec1a686b50caa18b4065800517c50ff607d844107a60ff20ffc3d30d7218f42208bef023600b40ff4ab183ba016a1cfc36d1561029e053839e85330a642ae4bf980722fe25b0c10516c130e602282b3017d30de1ee837b086530d6076870298671b641e24c3180c207ca46cc33311b124de0708058926719fc4004927926e24cc24a8926985f009c03544a1800e128250ec23d0659286e08a80c49433007c0be4a15859a258a4d3c0fd134b077c02f42e98a761572171c42f062a177a16cc2e305d20b6451d49a3934a0b544d182cb134d0b564d282cf05aa2852509c1e9174526964d28a1305be286a056c0ad144a28641658a1c815b02b450d82d7142902b616882e1142502a605680a900491c0e5d4863d06ee1c0a616c19904c6057a615c50b174530a60588024984f11e41a34c258ad2159c2844bf18af62fc42d186d50e25308e20f839e98430d941a9850b09ad307e317870c938b123c4e24c1d8ad2159c27f4849811203a45e78ba71091306e60d89fd092e29a260dc499092627ca274c0510099106e27480c6882b10541a9841a9593071c0fd82230cfa19ec338863d1592303260cc58b05892fde0138bf681d70f540754c178d960ffa5f1c4a30375237600983e3020a036446e8be3082d2fde1b88bf6982b01341dd834289c315840bb44d989b20d542704c13830e06aa2c4c3e901ad062e012874703160a422c3c5870b120daa608c2ff0b9130060fe81b888c7118c5464bf58b060afa5f8c57b0b912f9601b8343077201225a3c53b0bda2d1c2ae4bd78aa609aa162c0d105892e8e25484dc973716142ee4b6b87ba0dfc1b54b6983c6016a5b3c1e700e1178618a85e09563113455841b1805606c25b0c3e308252d1e5fa8320966b0e5c1cc8bcc81f303e402c4afd87c60362561c37f158501d608a80748cdb19b437344378ba610da558c5b308212a3625c8ba300b51b161ea86b68ccb088403c82618c7a19ea05cc26101722a3405c80dd04c21b145b48be1166a051c558802700d601ec5a38afd03f601c40df8b61176e1994603863d16ce2d961bb811b00f11b16558826101720374013806b00f62d1c57e81fb00e206fc5b086c50dba301c31e8bc716ce30340018bee8bf70ccc2fd4b2187d20492562c07b15892a361b78a8c962712a428242018aae0802546c0f516c92a2e5cd84289513117c2cb84de950f071c36248978cce2eda427c4550a651a4634886fe8e2f119c19d4661875a0d0a329c6df0cb916061458124840305cc13641ff88520e741a140b984c202e41b78b6507260dc45b48afd156207fc5b383770d160f4c44b86c683ff301c5b040b995fa2ac45b0803716262d1c0ff8b6706ee046c05c8b6507261a2c22083d30d8e18f435c80790852080c1ce880d16d502e61308ab1004e2c4c5a380b91642041403881bf07c60ccc0298a89151a08041c783970732160403c820316d617ee1be884e8b0318fc32186ab0cfe0cec24b846104422f945b442018826106421f844d1802165c5b68661063e19fc3678225093217ea0ffcbf116c1) (ReplayFast.packedGroup 6 0x2d3e356833a968f30dc0274a2b945627842478a2c888b11145bd40c9818a0324002834b03752c8659080d8968b0e5c1c64b3787ba1e620c5c18b031e0a4257fc27915fd2c660e780b895ff09dc10b46e9894a1ba2577c3090a092bb612b825b02ed23d612b88f49587112c561481b8b360c7417840ff903603fa56ecbd306752b461bb868e9117222c31c4a8b84c6254a4dfc015001a01224c6c55704d516662cc84b6836f19c40db498b8aca159c314498386fa18ac31385750baa2fe41a18c45068913ae2e184ea8dd30de410386e900b51e4e02d86390c6218b431e8b19181513ae23b84ea88a70e643c941498292114a487c2bb01950f5e24e8bc483030f5c0c04437889610da336cab10cda18e2483c495137d23e61d783c491eb0a94148464f87aa193a478c2bb180123b6198897a91c307f42528147120d105609684510aa6105246ec30506511b2622083fd01f61b22468c61f0659232623d83468b93038c15d85c889f30ccc27c481589462052462c5b108211dd618d8774915f175c2ca48ab863207f40e1822289f313e45b5488b887612fa443cbc7181921be0b6846112f5214e12b825b02f9213624a8984906f123c4c1481d84ae096c291853108da05f240bc1a5033a0a42402c0ab05211fe60ed88868f9f045c3e747f181e620ea389c1c30e2510c621886248fb3007c0bb47cf81c620ea3e0c43b0f591efe0ed889a8f5b071c5d8466d88762a1a25ec66d09791e7621e83b908711dd60ed859b0fb212ea34dc69b0dcd1a86350844d0b5616c43c982a08ee30dbc624476d863e110c0a0476587a6110407a8393121d1d7e08283e308311d6e0e180e30576300445d85c88e8710ec25e4429822e0f6c214472787b62b5c16747198dbe19f21a6c0e306991c4e18c80e30576088c065867a8e0b03d41c9868a8dfb0414376c3e301ad1a8e1e9844115151a861b781050d3f113434841d988ce076425c443386de10ca34ac6910b622332348c417082a0e644664175863a05020b4c17502d11a360058b4e8cd30d4c1b284dc8ccb15a41a34381828e0e0230dc36d09ae0d942084507869e141a302c3d3094a1efa2e4c3db022e03222e3c25d04b203622c1c1a5008d075e0eb8aef176d15ee1f68b368adb154c228435d869e0d7426f455f8a3a14a4239437586ea1a321b9c20706e50b661b788dc85ab0b6416a4463806e3052073c3db01cd078e0f1846289f30dec27c41e583ca1f3a2a0c311024914fe0148c3a85fb0bf42c1451b86fa309a1d2c3e50749141e1ae84dc8a03262c4bc85f3131911be228817888670f8c46c442f8aae11b2210c46f09fd0ece0148c588763206c07c43ab83b22d421b4c3dd15b90c060148bae85ff2b3402642f786f60daa174c6690ce50b9e19a8804859f037c28d42c983da137a157c05b05570bdc31842a3885e17720ffc37703fd0a861b78b60853b0f4c3df429382360ddc138c7190dc9094e0fd86648477141c1ae850084530dc403841ef8afe168a095c53f0255060e21080a6825b1564135412b896a15fc16d85a081470a8c174407d80fa23d411480a31116185c47640a380fa23d4051805517ba21bc165885317ae1dc43ba805500fa23d40518bdd10de0b3c62e879c81472bb4051888b043204ac34f871100aa01f447a8bdd10de0bd411488c9089a234409688f90bfe23b2096c2290bc6160c20e842311c21f02051c07d11ea08a430c860111a223e43fc886f05fa028c3b283ab0e261f0434a842317ea045457f412b80aa01f447a8bdd10de08a42f182f506420a6c14f87f111e21bb447640a380fa23d411485e30c3218043b288d111f21f0417e875a80fb08a403e80a31116182c47640a381462344095813b0ee104ae05188d100fa015409982c90f81028e03e868910de0bd416882290bc618140f7812b11e21a8c29b86fb0ab901f6051888b00fa20dc09682d1168904b603e88370146222c2cb82290306189c3128575025a0a6c14e87f10ee2061c117823a825b060c468807d106e028c445812d043204cc393418380fa20dc47c80a311160bec2bd82290bc6112c0f788e10f8204ac34f87110b92315c27184270422231410c83b1076e22ac5a388f0825708a40f785e300a609c203ec8f90146222c17d82290bc6014c095818300fa07bc12982718642086456842538452178c35186fb11da186c47885370ab907be14f829d11e20f0c3b8418385ca060c40b407d8452028c2cb862511a2222c47c857b0bc601f4138829d0ee20f041dd88ab118a2e7461182130e0901f6468812b0146222c09682190e86014c09d807d008a1dc20c1c2e103de214a096c2290146165c31288d111f2222c17d85e3025a22ac12983210266060a129c8f90146222c17d857b0452178c34f86a10e221b5462b8b9d0846060e16887c10dfa21ba096c36706be0ecc1e0812c8257028c1b3835f025614dc2a088f111560ecc1e083bd025b10cc155412b8fe204ac457879c8257028c445821b053604ac47888f905f615ec11485e305ce0c8435086d50b4623b41fb861b11a104ae47c80a311160bec2cb82290bc60154029856d0aba189437f844d0d4a0c84173810d0f39028e47c855f0452178c096883705fe04ac14982b1055e0a94156876d11e21dc442987f10f8214dc2ae82530306028c348412d91f215ec11485e300aa)) (q (ReplayFast.packedGroup 6 0xc1c12689b9025a04fc1aa836501ae036c5eb826b13f6002c1968557186e0e8408889310d1a2e44525413f94d20c1c1798a55106e09344dc812d06860d4c06b80db17ae09ac4fd832d0a6a147c2a68557186e178c09f811107e211341cf86210106144c27181f3127625645a486c7096a02e40e18ad88d8f25a44c082db17e104fe00580b7020a0dc403180670d1a1b24196834f0d8e02e4536813f132d1b26196834f062e02e43638a6d0d92076c4acc95d0926256249dc97f09262622364cb530d922d52363c61f17ca04dc532434394d20c1c52a8837049a04b418b834317ae09ac4fd851f0a9a155c61b80291276162408889310172162401480b7124a1b1c01b804b1722137c4dd813f0d922d542cf81db072628a209fc13f162226645af413f9612110409f4997971e2c3c4cb8b5c93772dec5a98997160904fe08d813e9333070c0fd8a07141e0fd45044997838607ec4e78a110846282249dc24d068627ec61b826b0aae00a42a6832d0c3e11340888c1b126305ac61c806c924b12044f8458987c610421a1c24d068623441548a69060e11442ab854d164220dc2c48925187224c42428423132e124c4c949319396124c4e1492592622494211893a8e1f11045a98b7d160a046c5644589937229a418380d706b6034c00982a908a2155c28f812d011e0f8c3c18589049a266433186cd065a308423f42fd8e1e0bf2366c0b916f61b345c14999855211442a6812d078912164de89bb092a26621a1ca55137229a418380d706b6034c00982a908a2155c2a6851f0f0620dc1268505065a18841dc8343090a29965338a64964303cc05c479386ee1e4a536c34f06a610e2534c2a9049a0c9a52ac24d05520c1419348f58552009461b8029017d063e182818f11e902461548090919300ec1be88c893fb052c0bd47db8fb602e2053c427014d253e2b285670c410cfe19f894e849b0aa412689f98a9a1142126c2a914aa093412484510aae306a4e2c9fd091a12644fc499d939227144cf424d855209342ab845092fb123424c899c929f0e342ca8532906f159c18488f4849b093411f8c3714aa19e41548301017d093641b8c3714aa09344a7817312f520de4be8a55046629a441b894c94d30c142b4819111e927f6536849113f9271e537811e9343268424889c692fb253c135855712f9253e4a78a5594aa30da533c489164129560d189fb855202fa4faca551219253e22f8c1b0492125c249894e81231144290809093e327c42448497092627ea4f8c9f1091a12444fa49f193e212645334a6594ca12345344b21892629b2537cb2101a5295624a87fa890f121c5ca8a6887f30fe41fb88a8947b137423649f386060b0a4dcc2a90606114428e82c28d9b167c08083931371198e1a283ae82d305a45f94215830e08520d4c2b3187201140d4413f8e0a03d43668663027d048e08d8a72807300e409148bb857617240a388bb17c524de297852907dd121e49b89f3090e27e249bc495091e2992070c0e10e0618c449b46c787d21e62345c6c70d15169e1cc83688b4b013c0258035159914662d285190b4d28ee1838124936b0bac16d8a3a859b0b3417282dd147926c64da8a6f1362295261dc08517a92d260e78b48936b170c4da49a38bda268a219c0550865069e1bc81a690370704623432188d20c82255c2b10955129e1f5881a8293129c0a44541815615025fec36517f922fe45f80589693074c0e28b488643053423c8320982707b426d4c0f884208325d2c4ff0842227a539c379181d294e143820c8bb713dc18985da9497002c009804a801b0054006804a936b29bc4d889b4842b0c4410a49b18bda26c24dac5e514a526c62f98a72934717942f58a4a91bb08ac15688dc8de31bc402f46b38d660cea117c22f1825238601d845890af16cc42b484f8406088a3c9c1dd03f61e4a17bc3e900aa0ccc17b41bd974a06f23dfc49d0f7d1a5e03c8ba701890bb61f283e706ca0dfc2e9850b1856136c27f85af109d032e15d80cb0d2e0bb222dc18d08b6120230ec1c111c112ae30e85bc85ab268c16a84ab13620b344d944ab85ba0b4c4da445d8bca25da190c4ab08b9087610e8320984f0db42d98c2a81630e2c058809096cf00ac5b341af850209d40d78c2384b6095c01581ed02ed3056254836d16d51ede5dc81fd0f6e0882608c6f90ab930364c780611281302e04b89229803096412b8bf592c6259c16b8976978f014c5e34bdd828e2eba3abc14704c61d5a5e3c027057d1ba60e786e8976f07a4576c1a315d9245e1b684348d27174c2258626857f096c12e8333122d04260828bb681831a4c15f80c102112ede1f185c6969f01840414b4580be18e421d83d688b3116423f4b358aae14ca56bcb8108822e1a46ac0f111a9206e1d3808f1689105615484148de32d3c31a469b8a221a6a30dc511089a16cc1b6861b166a135a34dc5b309b110ae08b82cf07b610aa32cc0f304c607842cd8658869319cc33a86490caa1a6437883488cb3206c34d84be81d72b5c075442988520b3a273c0ed134910a621486590dad0e0625284e707012ec6566804890cf20240ab8818869303cc131809a81d30f6c07482bb028e12940e4834910cd2ebe131815c81fb03f41318c5100bd2dbe45d80c495db00a45764b61980e2b82215c6510da210aa5a8c34b0855) (q (ReplayFast.packedGroup 6 0x219c0a9815510a9238e47389210bde238a473c5f50bd2239a4d0c9a1123217dc47149bb923a17a448c49b98ff60ab444a49a18be617d446f499b8efa17cc3b3499989e211f24cbc497093223ca4c0c337066623ac09b87f292ff159c2c282e688570a54215416786c60d643c282ad02ce1422242c489090925f624488ac92d721544b4c8ad012e1dca154c2a9105d25664ac880292cb0cdc011800f09c225762a48472907f06cc41f448f921a23fc24787fa927724ec48249598fc617cc3ff493b920617cc44849359232123c40148e5959a2392498c915121a17b444a4925922224342f9889491f324542f489108f3b0d841ac879c91eb0ccc5bc48d1863202e243dc8d110160bac43d48d185a60b5c41247538ad20a2414685670ea5226e1998ab2912701541f18916872b0e5441d4853806e0e4212ec25d011e1ad2260c27908a214fa203c403080d05a60b4802b0986100c2038029005601fa203c1111269100e0798852871b064430684fe867b15a4449417187ce1ad20b4c4c3099e0e340b88403138a00a455985690056130419e8b2502d203c453c433d801e00242068407067a0f123edc6b5074b114c1d24403871a16b42d9802908d215943d58275056e1ad422983c7074e2aca1c6c5ad0b66002c20184090fb615943d583b704ea0e3435a47db898605c4205802b001605a43ed840b08063022449c565138911fe14285d508fd21fe01b819309010aae15586e48893132c30785c085670acc224485f8a9211b2154c8410be620fa006c1a50052013c00682a902ed214e07880f515bd20de29b85f10ab920b6309852284cb307c13240d181a2224a19ec33d06d511d62068474846f0ab411b8328903b0ab411b83268d870a9419344ab8a9212aa2b1cbf9068d0e8e2a5852284e7158c13986c30745201604c80950ec51e96421885e832313fc0c885048c77116c240833700490e5e2d9836d0a2207a430d84dd0cd211ac5e68397073d0d76239835c8c6718ec3194449830e11223a7ca5b14ba17cc523471f88f23102387c4f10c491a3e24e868e868315ac2b483408d9b298453185f314991a2e2868ba284f709ec13b81248cc71c7c16a463b8c7628942f28a228c7717b42f48a2e8c6728cc51385f3146116e61e1804c8a9b16a42d782e6896f1abc33b86b1087604042cf83ff069612da038c36f00e102be0578662845307ac114453187a62b4223dc6050d1504b60d1812d001a013c4c68176868b077431d8bec843b0a6c10e403b807611ec1a24301806e0c02293c4a303a2226a077c53718a5029e29d80a701de1572291c2b10b79112618888048857150c1708264854f153415340b5816a30a21c0c49d06f2112212dca75044308846038a8e84432a6c141827f024a29f408d8221150a2edc0d18029103908860f185310a462a0c239846513b5085e2e2842a83c7078c10b8a85038602e210bc1e3042e088454181cb14f22fdc53a4221842e078c54f81cd1505085e0f181bf15da29d20f1ca7503c6083e2dc8a7883c729f453a8527041e096c5418bc90c5a18e40f18b69153d078e2938a7d040e0de41078a7504b62a0c1c0847704fe078c14082170a4609d428885bd0441096e2528bb703462a7c12d845f1519149e0f18aa084430884244848d141a131c51b4221941628e426384931469083e54281e31542083c0cb8a7d0406088433e8a75151e18cc5e3805b14f1096e0148852841f2a1410781e314ea096c289420f950a078c28981e31542078c293828104fe07f410789dd13d2131c24489e683c7078c53a46c98f5a1ddc36d41e383c616e65e38a8e8a5b1d64271c5ed0ea1078e53e8a8f03c629d453c828104fe086410681fb04b21d3c5418029057e01544168a81057602e20f1ca7509c62a1453c8a9f0946148c2878a9f0a5a2a940f18a8315da08fc12085b901720c74600463b8dce18ec55846c78f8218e22cac1fb0f5a1c6411044e38a1a2a1212dc25b04ae065c0cc8a83005221fc0bb4485891a23ca1b2c1fb14f90d0e4b282cb12d50cfe19b847285b70cd41a88417073509362ca82e6846709241974169939212644cf4167860a08cc19741639682072c57440918052024209fcb5703822cfa096c1a30085035e1b38361004902460ce89fc80cb009c1144043805219e4025404186a20d8c26f403d8552093401e8285064d00f615489f901ae00f40838091164229a41448837049a26e409682a90f0601040b3835706a20d4c1aa825700ca04fc2ab81690c1a115419f4041855206ac5ec8043008205bc0b1820109261e9c3d2802484031e7c03e802482cf035c01e8107164201941548557040209343c180d7007a041c590813f11062c0c615832c807b035c048824d137204b4029803d06de2f5c13589fb065a14842a68557186e00a42268369074224c41b0834311ea059c05c83650926125c4f189ef05b627fa1b2c365093228b453582db14850d964fb89ed05b627821a1c03711f100f65eb803c83e707c4038413f92fa2682032c065092e2ed2032c9c10932266a01ec2a9025a035c08580911642093418b8c3708a202fc0158be10a3e15342ab803d00ca01a461c8c1b124a234460384850e1e1b32032c02b02d601940258037124900f615480bf08a2155c2a6851f186e00ac029893100e201ac0b3803d11ea0ccc49240d794d2) (ReplayFast.packedGroup 6 0x1c82204c741015e0cd4204872e8e8b03643ae440988121da2397c1670e751ca60b380af0e7615442b4471f8aa225fa2b4c335081a0e6a247c337066a123c43385690a96153c5fd454b866e0ccc00e847c892b151c3a841678e9a02bc19b87ed071e152c30b875102ce12543a246178f1620e22a5c0af0847185c3a6441f883e108a0b3c72902ce1d3405782450c2e14520b3c729015e0cdc199854b026e185c0b3454b8e5200744e0854b055a02bc300832e8a970d8c19b835906660914115854a8e37245427288fe81570c1c05589c68d4309fc19340af815e226c007801700951a5618187fc884f20d430f882e883f107420f84270e7913ce27988028847108c392401d86c6003c00e801706b2008419981910c7613fa2fac337066a095c59a45e5901e0b8440445df8aca159c31145b983fa081c57a40af815e1d322a5c1370a0502be0578754884f0cd419980b3075d0ace2a1853710c102be2dc8337066604dc0f185c306c6003c00b835906661d2444d80490a9602bc15985090e5e13945bb40af8b860cd400b835906661c943ce80af0e7a109c5b9454b8aca152a2edc4851302124c48145b986260cdc19981370eb2180c3a4854b891a1d42218c185066a0ccc05983af089610c204ac313012a248227bc36306a20cdc25a854902da28f2279c7dd05c21f8a25ac33712b908061848200892f070c4784235846a233a164c3710591122617289b487470df438f422d888e2cda10ac22d04290d4e2a3882c80770df401d43138b2e010217cc98b13050bb61a9869485c70d4c17640fd83be03f2151c35517f90a6e08486a084e707546164255866e0ccc09b415990ee20fc4114041846605644868159030a025448a830900820cac24c89b882b308cc0c28095066e0ccc0ac8785026e2474246890882b308cc0ac899904aa1ffc24687f684ab266424c8491120505661198095123a1264403415582aa1fcc3ee81590fad08ce1198185056202543ef8914849b212c4544233830a0ac412a82730f16078c2b28185012a0d8c1b084b510d2152c119824c84e71f7c0c24255830a1e2c04a8255071e0ce425a878513321f2212ac185012a148c12f878b0562008c00783330a9612d438d8785047e05f43f381551671061604a80411142061444a878b133222342448890830b010444c88f5012a22844928999030906ce263816d0661025602088f50b8602544e581b30bca226447a85e5065a09243a84233854a0c0c195420186c60d841448303049906ce10081b3120a025449a42018082227447a80950b861dec4e541b3812a010444e88f50b86272c19b833309021d5414282790465025615388f5012a06cc1de88b513ba21720d9c9110bce236a04ac78b012a1e2c47a85e70366234c15383c30f1621541de8968836723d42f381b3067208041d188a884030ef419b8333092e1f9c09b8489116106ce2e1804111ea22241de889511021e2c19c888c808323d418b80410b8617a444489bb11f20ef43c580a5917a0ce447b40418082029448c88f5062e06cc24c89588367246447a8337066604dc0c2c48d1275029602080a50f162442052c041012b23dc19c88bd0a961afc473404191ea17d404a81b30082029447189e30bb6147435f85b8814b010404a81b3077a080415184f3096a0edc18984f70bb60b8c2ef851d0b1e10741e186bf05520be40c287e711621dac45280a510d5061619c87f311d61dcc4638871014b0a6c0c280a504aa09ca151c13504030f0c3c588b50ef2025c2b0885c808302540d988f5008208041de82a30f8623e43c584b48f870d8c1ac833305c61f0c360878b0a051f0e09a84f10f860ce43e4c7f3092223aa3e1c97d11610a8e62584b50546147435f44b591f60ce4460420191ea17d410088f513c616e44714041812a06cc47a85f50082238c4f184b50b7316e4469878b8f861e2a2dcc7ef1332122c46b44b591ea17d4100cc4b0d7e234c2a583391151010604a81b3066616e410081bf0f1601041de8561078625ac25a8b748f17312c4b245b983661f241e1812f0ef1080604a81b30046003c00b80210b721e2c3e1820106720ef43cb45b9812a06cc1de85b91896206441cc73b10630ce43a248198fc2091c03080410a2d1f0e263885e8b73003c00b85b911351ef640c8339102117ce41c833910610aa63e183390f7906ce47a85f30f4e06cc43b8707137506ce47a85f311ea0aa40d988f5062e24943a882350a2906ce18b81b312490aa64dd8317124a13dc0d9c2a90ea223bc0d9882291df09045a742a3862a0a8a425c33911a504d6477833911690256425856111ea17cc18b8135083222e404a899b04d6155c4e1c33911e5106619a8559073504d606e88f513420d841a88419077e04d43be484b81ba23d42fa884b138620141e18851013222a2425c5f3062e268443080930132266c1df88b8900b201442580930ed5270e1de89c29113238c450889d0bce22224f0c9e11129278e48885f511b526ee4dd85f30bda2482173c5670b0a078c173442f866e10ba42fc33710bd278648a85ef11b5277604b83c30ef1276e46985f711e5272e48689150bca24424e1c3610a960b6a4e0c36306b226f61828aee93330cdc199899891cf200c24b88f6903f207c47784b51221219e4fa88ee8ed315441cd44f3866e0ccc279876882ab))))) (q (q (q (ReplayFast.packedGroup 6 0x28c06885e300d60d84010806101b202ac312844b077e0ee40908167014e126404940ab866a0084199861f015603043ce8c32830704ec09c800f002e0ccc559898d009904e609d8333152204e42fa816f0abd04e6068813b0666028c0c1806b156601141a881b31856078c057833503520f2c1e7843f08960ebc143833316ee218c05c85b9027106a619a855507360cfc22681a50c4a080419341838146034409d833717b60cc41998137015e01ac1b1833506b22acc2898045033a14241e583cf0896294c1d74173885e008c00780ee8127024c05c416782ce1f9a053c8991102221445080a70f71059e3ff87eb100e1ebc053c833014d055e156881d02da15da068c0d11219028e057806b11ea028c498815704860cb20abc0af11ea028c498810f091e0252087c27504fe043a051c13b015e02542a780a282770cdc1998997090a176c4c0813709261ffa09cc841084e0b8441540af815e0344057890c81a30cdc1998499091a03443fd4133872623a407a8c028257097c17585e481df05dc19840d1826e23fa060c361027102be0f180af0c160c4c11f899904ae24142468918815f078c0608609030a1c7c12b8213015d030616f816701820b8416880d110c2091443b40d182ce0b7c06082e105a20b9413e81e3052a23d42ff83370666034411a882b043613cc09b82a881a3084c2b385f50b1e157c0b9880a8183059c0f182df052a23d42ff827d01de0acc060832f053e04ac3cd885101a20fe40998c1106c21a1436a842b0b42119c46981398aaa0b6a099c3f903c6159c19b83350af20bf2068c29901321be434286d501a104ae16f80ef018204ac09c878e8257078c16f829504fa059c07780c1065e0a7c0c186f90d0a0d8447a85ff085604ac1fb83f50f2e0bec16d412b82a2060c37c86d5056623d42ff81e30ace0cdc19a85a30a3215e42be84b30a6607641c783310ab5034621585a30a3215f40ec40c182ce03bc15981e305be0a5413e82190ace093413588df10c2030443b858f061e04cc06887cc818301ac17a857f04b223cc09d85a103de04ac23383f1104610ac03080c10d0504ee035870b0d0e10ac09d815102ae1df40d487fe84b3078c19b83350aaa14cc2af8151085618bc386825903dd09ae0b380ef0566078c16f8295053e1574126816701de0acc0f182df052a159c19b83350df21b5410985550a6615e42d1825987e20e6a0ecc71717a60762126c1e305be0a540b3824d1332096447a85ff04d50aa6246885884d70d441b0841106662d8a12cc3f504b2237a126c8b91332123445840ef82ce078c16f829504fa0b9c20f80ef049a0b1445c829f0a6e157437c86d5083209ac2c782a8858b270c29d829f0aba1be436a8419173a09ac2bc82a9858a04cc1544419843201ac2bf85a10966071c61887bc84d721ac19c887081df159c19b83350ab214cc20c857907e209ac14f80ee84d71564135441f85be0cbc1738212876f1e5c19c879e865f237c09c87a685cf0b7c2ab816705ce09ae13588df02761df2173c5670bea15e40f18295053e14dc2ae86f90daa1684259842e82cf078c16f829511ea17fc0b3891884fb09f416fc899133212344484235846a01aa13ec27d02760b7c3be8999120601ac1998ab3008a12443ff42df83c60a5447a82e705bd0bf629982fb8aaa084a0cac04d032a2b32173c3370666084c5ed85111699084e24c821285bf078c14a813311ea17fc4cc83c5086212343e24295934225fc38f854f13b60ce445485f7117109f646f899904b3123446b42578a9e25fa122c567066e0cd42c78beb0bea1564057423f932e084e4cc85da830723d42ff883702cf12344cc8904821f096c10c832e815f270c45c40938f4e0b7c430406b8e9a024c0358167021e1cec3a681e3015e15444bf82e7012614b447a4167877a185a087c38f00d6043c1e181671071043e035810f076e20c40b3c2e7012623d4271874d015e153c0b3410f871e1d3404986170795028e19b87e4812701ac05786150e9901ae04987390046003c00b80210e7e01ac057823f0bee1252035c06b015e043c206873b066e0cd447a85b10b56028c398829501720b2c39a825918322fac29987250eb215ac2b2873d014e1d42087c06b015e0d841a887210826154421188f501461cc416f80b8814702bc03585ab0b620cdc19a82570a6609f42b6406d8b0a151c57c406b815e003c1a8824500da01ac1b08023066a005c1ac802106661cfc3a684cb0892043c3a885e30bfe028c39882fd0532162c60c86f708ea1c9421c82130e76060c36c873c814709143a680af06a2003c035806d021e17fc3ac80930e7211243a885e30996008c01080170e7e154c5eb85690b7e1c7439d857905f6028a17ec023001e005c010873f0ea21d6439a841f0e620bf414c45ef904620a440887b110260a7c05342fb85f61bdc388841f0b95108e11f8740848b044412242e781261ce2122c0930046003c00b80210e721c8409c873e847f024c39c80af0bde1d340b3c2e70eb1024e05781670e761544394872101260d44007806b066e0cd4196823f048a14cc204c2750d41091613e8289064d024e0578423012508fe1b080210b1616ac3a24093843202bc12d872f0aa225fc3ac84090e9a091411f80af0e5e23d40078729004617ac3a883c109c21f5438e87310126) (ReplayFast.packedGroup 6 0x234410f42e3828e070444b867c835f2fdc59c8ae1039602e407b805f0c7219ac0d742df83f6046c13040e796662bd456a8b5501ce2c5a068c8e90d96034216dc39313d50b56306823a831f068c014818f11c90b1615c8708856712a41bf82e302690236028808d00490a7e5638b1508ca0a7a158c4d505530554451429f828e03f20d7c46517b905d6221817481cf077c073415980562f540298c23035e00fc0ac4297810a01ba14ac189065a27440308942851f2f041394117822e046c578427d904217220c2c1d9030909b65f78b7a80db01b4243426b865a1672132c55f04a909660b9810a84af16342b386b508d60f941c283890bba113c13b85bd0789095649b83ef0a4211ca10ec21d0db509366078502848f1b0c19382b102fa116c2434245955e0664556424383862d4a11fc2850c1a108211ec37109522f842858c2b0b52307426d86b507d6042a11cc4ad08a508d61d28532846712a428584fe832b0db42858194845f002c50c4201895a0802020c0410c75089e2d48622843b24cc321421b80f606c210ac1cd0ead084e18c81c30fa5032608a82bb01c60322052c37f014907661bf81d884030f9c09a418f802a00cc0c7817683df0fa456141d987ce12c409a41b58cfe22aa0d9c28f0512047c3bf41a98ca219c4064419589522c6a0c4c18916b6064e18e80b8831b16d42d3418b841a08ea0c4c3190e0106161bf8c1d03072efc09a400f801e062a05ac00f016902a600780a882e7003c48d4167801e30520acc00f0e8d0556007858682a7003c5b5413b801e13ba09cc00f173104d6007836a804b003c012412f83922402095cc3f168d04963ae88ca815f128c0e480ae821f116c28440ef83f60012066c69f05da16ac2298412800b0aec1ed811d179e18fc3288671000a033206cc3930f121aac35b83ff11d2126c54440d187260fea002c005036903062c982c6817719c440d40af897a2f72055c1c917b902962e9838c814701fc49440998e0e18a204ac1890c19024e1ed811d085a1b4436b86510c8a03340008b2280d717a42f689888083003c0c681930049008e426897a8043306c30689c4803b1c3c3154017854e05da007c02100d60074189800f012a061445382491221003e01085470046007400780170d7e013444d4023803a00841e080410046024c26884cb0269024e0358095030a08f44534023808200841b183510046151c2a484de808300740108041012606142a38022812700841e083130aca0cdc19a810f0a66217c2a380a480831474011c021056e16f400ec33300422a3c020856500d60d841a88337001e0cd400b8ab30ae215d42998579003a153404984b5013201341e083a11722008c0078bca8133008425a815109660ccc55985e300d60d4412a816d02de011427b8c2b0c0612ac5bb809901462484482889d0f0213940978841042a1f42051c06b014602ac43488590ec61394097882b042a1ed2055c5430856307c2d040a3908e1d9c2a1829704ca168204cc099113a04ac42340998132219416e882481330b942f24093866600845478565003a1534020806b06c60d4426f88ef09ad0076010856506662a3c19b83350ae214cc559804100d6008c007801716ea11b4049801d0c06173c2e8881f08fa01840418239044e065200ec337004215c42368575008201ac1b18023001e0d6400e80a30106144c030809904aa1424117845102fd026619980210046003c04c40a3866600840358023001e0904123809982f62ce41368154803b024c19b8021066615c42368b7515660104035800f002e00742a5881f16ee018438d8083047a08e41138627009a0efc2f9409386662acc19b80210ae2159454783350a66010430785fd0b5600742a58b770e360444035807b042220f2020c0210aca0cdc19a83330082151c049860f151e14cc2a685ab014611b409a409391ea024c0f1825b021e0c7c44a4093804201041a980410042151c4bf88f50126026402080ab0042151c049806b0046003c35f885f02fa02e4331824103e102ae01080410a8e024c2b28337066a02bc29983530156162c26582d5017102be47a836104b6043c2e38a81063e1e5407180b8815723d401080410a8e024c4bf8353013327841e183bd100a1e8a020c021046600842b28351066e0ccc2b88a8f0d3e028c0208ae108060edc22f83b116e1010604980210ae215941a8833706662a3c34f80a300822f8425a8b39076e026423288ac8083024c010856506a20cdc199804116ea2a3c2b8869f08da028c1db809908c222b204cc33901322152051c3350735024e1538021866e04ec05180d101261fb401040a790f202e2049c06b0482091c2888172804304e406880a30bc604ec0578351066e008c00780170666060c010889b098e30ac02680bb02ee11f42398b390a6a1554049862508960ee405385410bc60494179830d02b220cc2ae86ff0d4a02ac43d80b881571f744048847059a0872053c167014e17bc0a9849110b1024e0078017009a0d8419a83590666187c1e286d908720c1c3fe4021830604e4035800f002e020c042804d00421a5409c800f002e013405180af00d618941df809300c202ac43088b901321e9a055c13909321f743f380990f0d024e09c800f0276008c077402180d604ec0c180850272003c00b804d0106008c07780af0276)) (q (ReplayFast.packedGroup 6 0x12a41648087044e23341f0845302aa002409080c1054e05ac08380a7113e0a1c05f8189128624bc0948922814f041c035892716da038c05340c1800a001c0ab824f112612a41648087044e0304128c0a30171089e1138916849f0014114832108d6233448b823d80a608ce041822783121cda0abc00706da00141be84a90a1a2b6c60e822682ab15cc133855a8013001400384a904520db456d819506420df426d84df02ae078c45980090036014c040817b0b6e2e6c0aa4229851208a2070c32104ea0a94466891700120382114c37d09520a3460e8c250a1a0832113c00508d60db4190837d09520864509825b0b5a22cc46686b508a600645c9421f95ae110c22241f986fa00dc08e803b05fd05c61f2817082af15840ab817881270df401d83410125035e4de80d2814f03c4565409397f219841484007800a001c1b88be104b2001c0028bd501262f1c5f0837100a610d401581ed06420df4254823d0216113c0fc83ed08d6029c16480d70aa2151c076c045079d024e002800717aa021400280ed08d6001c5f0837106420df425482190a1a096c60e8093021503b60038371000a2f540028adb0109023e047825d0b9e03b2102c029064e1ff42c141f986fa00dc08e8055057e024a0ebc70701a506be00587d88127015404941ab935a26ac2f589a8833725cc4c285ed130d055e01d82b4800f001c0ab819b065a100c088821e81af132c26482a902f101b606b806c8337142c0ab84068303189c31585d510b5056e058802482af001c041415597a21cac3d0815480d71404035845d12e905565ad81c316d905261f388ae82831b344d18a5f0bd2292208ec56b0cc903b61138b1d0c45035e06b82d31429035e4b082dd12cd008e011894c81a70644106850481472fd41a182d105c2258200ec31506221412003c111000e0074051400786fa001a00ec403000a034c01b801d000a034c0d182a70a1a035a069c00503d2143407684d900fe034a076c56d0f060684073c07f04a1028e20180b906fa12a42868c1d0432096c00281e901ce11ac05184c1159a214c00240a3880602e41be80a281cf00140f4837d02f2068c05140e1803605da06bc99f120e272200ec98d0721001e00281e9000e00740d1807e81930ea421e40ad819202b42448a3f05a62902069c1e908d605bc3fa8250814700140f4807f0146001c49582eb05a624e434e892c803b1434105801c81930c5c16680ac803b2c4c184824a800f14341058b130612093a002c007000a2aca003c005003a001c0648245035a12a4219805302ce0dc421a80b915562adc5578aa9023a030443a89cd03f627943e383110a7a2322064c21904b60322003c0b9000a2ad45568007155e11941474007800a2ab42328ab514ea00740298371086a0f440f5868b000e165c06e82da8193014c1b8843506fa059c254850d03d61a2c60e8c27116611e45d240b38b260b0a053c4db17ce19a2003c05306fa12a42868c1d06e207ac21a866902aa136c2a785bb056608a4396800704aa153c1be8c1d0af6115428d84210d3a29bc05980d2803b00145568005003a2aca049c57b086901b64a989550596255a00ec005154e001400e8893155602e455480ed09ce18c40368703156d01b60b380110add00760028aa7000a007455a4059823603dc0ba4031919a1d2c48b402f80da08ca00ec465076100160d7801d112600140298917004e0df401b8c41101a02c45d680d6800b06bc00e800501e2224c06f8ac6800b06bc60381af003a224c0028b15159e2bcc0708b3c800b06bc00e8893000a02e45788b07157e09f44d24005835e007405c8893024211940028083005e016431c866b04e6039a017c0b9158e2b5408a819903aa0c644a2893d127e055c4a14005835e007405c889306fa00dc286880d073a001402c8b190c7218c43168ba901920a7a002cac715ca0ddc15d81c9012600142e182e4803b06bc0178bf700622c1459d8b5308ca00745948115180e029c254805306e2236409082650172264c17c8944803b02e40798031160a2cec0d78465005e2fdc5a9819906e205cc05c81d502922dec08d83190952014c46c83eb07da2a645e3802706fa00dc0a0876d027a10fc5c080b707460134620803b0a6606ac2b885af055a00720a4c65d0cb6199c31e815b000609b2018c1af180e00c40d784a9005e014c1b888d907a2009c5fb837d006e099405c80a702921194406803b07122ecc1f7815509be30840308189065a26da0a4cb1515e62ccc1798b3c806300bc5fb8371035e0df40b980b901f600c45798b33167a046c22082ec806300bc05c80fb06e205cc0d784a900a623641e88bf708ca0bf4232828f16a900be0d782fb160a2cec57180f1180e00bc08d8b7a805f2dec1bb846515262a5c1be8037095201645d586390c6218d40018031005e19ac31e86b90d5a310440681d700f20cec23b839d16a607e428681cb0a0a2e840ae85c303361514216820502920f640c042fb835e301c0d7837d060e2b3c5798b3d05f603e2183c0f508ca0ec42328ae507a60bf622080d085e7039408a837708820bcc3e742fb83fe18c217cc1d505eb01844e9428f851e23a2179c65d0cb6194431e841a85db20ec0ff865a85cf113417c42e583f22c4a171c0f31365087e0c4892e835f06bc59c8b01169a06640e081fb05c6) (ReplayFast.packedGroup 6 0xce00283570012001c04385d90ace02042eb86b5011a003423584c509a600a41bf84a9014e140c22d87f502ed005e28681e909b10046509832d001b0024006850b0d250036008850d000a12a400682c9010600241bf803309be1d4c00b816b000e2de40b98081033a069401480430d7e01ac2ec80511761010e28e82c704a100ce00884cd000a020400b819d034a001c254800d05921434004808316f200cc03585670bb22b340288390806700140408017033a004428684a9001a00a4004837f000e15942b0812902fe317c22d89bf0066142200bc005001a001c25482c900221434004804302e62de400b8b4c808712a4008850d000a003404082c9099a020c02140338bb22b3200bc0a102ce020c05c810d0eba0c6c4974011800a003426c81e90952135c1ab800906fe30741648081002217640148017034a058440b805101520e4200bc029002d004600284d903d2001c0a48b78801b00140048007001a1314263803316f2013c0088c4b02de1af43448128806700141bf80070952014c0194011801a13142868005010200a402780110106012a027c00500120dfc00384a9006704d45488170801b00142358469010200241bf8007095230741c6823f0bae1ad4019800d02da02341ab8ba2806712a4029837103090036004837f000e12a411f8c1d000a0204014800d002f020c2d2400d800a00241bf84a9183a001c1c6823f010200a40f48a1304960db410484fd159a0e4400a801700e50026003800509520024285800d03d20204014803309ae0d3c02789bd103a091a051c4a1045e05f4020814b0499013e00680090a1612a401984d701720d3c040800503d207b4041850b095202fc2ea86270c4614141e1830b009e05ac05140bf800a07a40f680830a1612a460e802903ae028c0b585a4806b0a14184830505a900ce002800d03d202040b681ed0066002423480050052142c0038a910106012c2d2887f06120c1411d40338012142c2ef800d000a05b4040802903d207b4041804b009e169401a8033030217541e18622801b0014004850b09b230ac1ab84a90a0e3074003823f010e173c35a8081011a0032056c53f0181023601481a502ca023440b400d800a020405680090a1612a42838c1d09b2001c615823f06e2020c014804b001a0142056c0050012142c2548507183a1364003823f010200a40d180ad064a029c281845b179502b600280070012142c26c8c2b010e1c1c04081a306e2309c12584fd017202b41538073880604444ce403d959a15d42744009800e2de4003800902aa001405f81ed01022d34029832d007a02e40ab831b0386063a01ec0070012055400280bf03da0204014877109520b245a6805306da2e8c235846917c20cb406e8127080a04ec01e863303862c7c0398afa824f0db45d18157028102fe004800716f20cb40048127017e001c0ca8b4d01720c6c4b88977034225bc2f885e712ea25e42b087230145068618d81a1092625d20d0c561077a0f0c4b18c0b12d90656263819196f22d3404188b6824f002419684a9000e00240aa836d000a137c5bc846b08d22e8c0408083024d063e51285f11445055e1b684a909be11ac2348ba30aca233409d803c824f049c0358567119a14e409d41418b9a05042b388cd02750556004800716f20cb40aa8081000a087c25482c908d607b41b88ba3089e014c0ab814104ae04ea0abc029189616f427082b7002a01320aac009000e02fc5bc80b9169a0c6c1358b70829312a426b89b1069e13fc0698191090209dc28f85bc825302b405c410f895205fc3e5810e81c3038405c41278052312c2de84e1017a2eea060c60d0181041e01484e9009a0a9443640e18386073c56940c189520d3c262824c817f002404140b5871600c2043c4a9069e13141c6403d88d600a43608561189616f413c8277017a013400a8177098e062a004c007000a12a428681e91426141c26c836d183a11ac11f838d0bba1c8c29580810052068c227821f0012021c053803d0a05029e00281e9041208c40c7403d88d2116c2408177051600f41d78ac10791021e3a78b788013002405c4081800e2aca018c0b5075d00262b085230159001e0038c070011001e00280090052001c449815700620a0c13f828104420afc54d8a8114fa0d94093820d0f6500c60188157001200dc003837d000a12a4196850b184e26f40f68083040900c60ab80070062014c04085b30465020600380810a160b9a040c03106ce014c0ab80070106089a018c4a9000a0df41908007112600240ab836d006e047445988d906da0f8401b811d07be1ad41648029010600dc08e8be5020e1a42004c00700120db40c68087000e00240b38005010200c41be8011023a00644498321095208d40a482c104590206029808103c61d2a018c37d000e00240b38011023a006400283210b6a00c2043c37d000e00240b38011023a00641b680050642086456d8a1304b611ac018c5ad0469002600380050012021c2048005000e0024043832106fa12a4053850b032a307401840a7800a001c004832d010f0db41be84a90a1a07a456d8c1d137a309c235832b03420382004ca7502ae001c00283210012142c0ca85b30bbe00c6042846b006100260ab800706da0014190837d095208a4004823d11650026002800702ae093c44982290642))) (q (q (ReplayFast.packedGroup 6 0x18e433f806c80e7069c2128a7280db0714621406580ca2a9a023c047160901ae3b8811702422752032c7931551016608d831913b101460ed80b8809f2bac3c98b0c808f0c6425181fb043a1fe400181b70cf9010e23088ec807f2e1c01f8043160e2e0c5aa80470171010e5c1846116aa2a6c57281dd068a010c5588b850b2e18e45b9843b0cfe11341be82e7178a0c5c24d82250dea126404186071309011e18c81db094607ec56482230e26044c33e8b2b0ce20b1437e404383ba222c55840418632076c29386e70d02200201fcb8316f62d5401ec461006b128c0e3890a806707f40e28b4b0f7500be082836d00ca0a5a011c0f302e9008607189908037016407b88be8033098c4d38b9f02bd005e0598a7100aa04d200ac36d10ad00461b6818c801b071c2ca4009805204b2003c1cd117500160028007001a142c54780090b66004400a83530c3200642548ab3005218042d7801701ae1f2c1af837f15ee08ec0b081370a5e00c43c84017800a001c00884a9001a142c0198a8f001200541a98016803300140038a8f001200342858011002a1804559803509a216bc193802104f2062a00ac007151e002400685b3002212a4002850b002a00cc0418406802f020c01140158022001c5478009001a16cc002801700a62f545f08019002a2a4461d803f027211a4285808f021500560038019000a00340088a8f0012159400a80b88033001400b8007001a142c547800902d213440088c3b0032006a010c4690982120200cc007095200342858a8f001217f41c6835b000a2f840b484d10b660064142860d04760c4418582a7035e036c08540198aca00f4153853e802b16a435a809502de0594254850b014a05a426886110bfa0e3411d835f030e0ad400a830b00da011401f8139016a0e1c1e34017800e00342858a8f0012134400880e10106256a008c00503d2001c5478009001a16bc28580170c020c940088af7162608ac2374011801a005c0038a8f001218041a9800503d2142c0b480110035005e006850b000a07a400b8af7000e2a3c00485b30102068c1d9845b005d005e0028007151e00240b481e9001a142c04081a30496082c1048a91007a0082006c01706da003400280410086059c00c837f000e2a3c00485ad000a12a423484c3183a1f6a021cadb0659006e010827902962f2a00bc00d000e2a3c004800500820dfc0278081005201ac00b819d008e132c46e87850a4a228c087401780d600a41bf8017099613240284017805212a44de80170f52010c00d817c80d70dfc25484c3071a175c5f3404f80820dfc0068007151e0014254850d03d226f460e80810052068c0538bc30a06116c0bb4041801a01041964047855a011c46e82370612013c11d404789522bdc4de83288083003400284a90a1a07a404081a300822bdc0bc89bd1785010600281a3005207a4286800d000e2a3c004803517362f0c0bb845b04762a440534011812a08ac11d400d802200341b8805302ce001412c8be0801b00440038a8f001200340b380c316f100360038a8f0012001400680110082020401480470996132402881730fc20384092405186fe12a40bc817b0aa61d4c00d814d0402060a023c081008200441bf8007151e002400284a9008e0674126804f826e147c29485ba808f00140038a8f00120034008837f00820204014801716f20284021c4a90562028a020c00d000e001428681e90102068c1d9817908b615842434011800a01045ea800d06e22b6c5f08007151e0024008878d0086103420580ed0109010e0038a8f00120014020800d16f20dc456d8b4d089e00443c6821f01720c6c522849314910106006800500820db456d8007151e002402184cb0321010e003800d000a01041b68adb002212a426d80e116f202e45a6831b0fc2255a020c007151e0024008800d0082010c2658b7901721e345a6831b149e124c52840438082001c547800900221e3400680e116f202e45a6831b1446124c50f4041800e0044006850d151e00243c68a65026e14bc28f839b089e30ca008c00500862f540088085000a00340038a8f00120104265817900862f5c33c802b0099010e002800d000e2a3c0048041099605e42b08011156600a40bd845b01c22de405c8a2b00860c6c5a640439442122c4ef40418952001400680330022001c54780091566020c01180290ac21eac25082b7008d00ce1b88c12802f00a42548af709b61a3433c8357012201041264011801a001c5478009000a12a428681e915b6092c57b868d0cf20d5c1b8820b173613fc0738029008100360028007151e002425484c3099e11a4235800d030a0dfc1c685d7183a1ad400c83a50b7500360038a8f001200140068081002205bc0b2878d098605a42688b790172030c00b8bd517c200fc0228139016a0f34205844e802f020c03687230335005604686b48023001c5478009098600340088081002a001c547800909860014268846b17361304306818a802b0a1401040118f561b0413c82771736062a006c007151e0024261800509a202040d1824b0416082426884c303462fdc0b48a8f067a2b341c8801502ee15840104009800e0014254800906fe0034008850b0ba626f41c6801701a500460028011000a00340198017065900ce0028081001a0024003808709a6176401987a90159) (ReplayFast.packedGroup 6 0xdf401b811d034600a410c825b00ae118c1d1804d03f200ec6208391075a0ee405b80d100ea23545c1407591aa2e2c07886e50236110c461401d803a01d455c84a301022adc1d4846111d21ac421d8599157a10dc0f781130c9e2aaa040c5310d52247a03acc07060201ec5738ae508c204ca00ec0c100aa00740608055180e2a9c02980810129015655a807b15c50076060801d15722a9c55b836f16ce128c1bb80b9020a074403a401d8432096c1be80c3005200dc0d18ae714f62b940fc846307460134251811b06ee0e4462083a707721c9c1da8ac700aa0d5405c80f303a2007412082490a1e13c45758633081e06aa00ec285050e29ec10c825b137a007406689d9063a2baa02ac3e300aa0df42fd8589021a153c2768c1a818303041808ab481830c040608aa6822f014c1b781528223166c2cf8b80821f0f6c1bb834c821b01541f1813482172c9c38980b8800f2e245c28b410172001c59741098cb202e2039c6bb00e5038608a80e082071ba405c4101974e01e205fc6750caa1722039c37900e5022e084808a814f113405f408182120202005c00b014d03be0bd876102fd03b6082837301da06fc15c877100162bf2076c379094a081c0a381bd00f1039e1b7826f0aa615643af407580ea2aaa072c11501c603543d2805c81c3046c59540db83b61fe438c83d681af2504447895e80eb038c03a40bb817618fa06acc0d139d01be1b6806e81a7301c5bb40ab88ca02aa068c50f019b0c8c23f8628809f07841c98101009d002603d81e7001101861c98060818701ec060c36f036102fe1cc88c4816b0a1c62740b3875a067c0fc40ab825e0ba405540a9833202a2056c5e30a26004a039c63d00e502a60a381c10f6d029e3b880b0814b0cb41714099825e0ba410a401786de04145b383e303d61cb406a8c0915fa0c3416180170a3a14a41ae4075857601d204ac36f007101d608a81a90c7e01d4001800116de06ea049c6050ec901be28885b30d36113426e8669129e104422b82388073111c1ee879909f200e4037409184b601c60408070811b07241b9408b86de014c0a981d9088e12bc22982a0810f09ec1344081820a0f8c253836f06f60ea422382f705b21dbc5ff82a280e30dbc029837b07520f740d9822d00de04d442183150ac6047c145845880df111c439400f95fe003a00bc2c30b22005a035c3a903dd01961d5877714e5018604483d501ca0344474864f0262192a02eca05135e01844af40598f7e080c028c6e70d021fe2027c59f08ce1c5c02786b106961d0a027cc170e2d011607d844102360e54091403f8d8e0172018c517000a1452010c77700f1007e1c986a68027004c5ab803f00262d6c00f8021169a2d4c557836f089a096c013803108c20f6c58b810505421dc4059838f037e2d6419d8bd317d900c657a846100622c5c57a8377069a02e2018c36f089a096c08282a101660e3c5ac833b093a2b443544021807e004c0108af502360ddc1e98031073a01145ac8aaf009b00dc406404595ea0e0432280438b7201e2018c11b06ee128c351402180262d3200fc01316b600fc01080b915aa2bd40e9801f055e2c5c5a68003005a2abc56a805b0c7219ac07b825b08c22d145ac84a7175e2ccc1c880bd01190086009803f01722d4c56a8af507a6040c0e983770906017a00fcc350c620792009c095007e004c584801f165a07ec42480b8803f0084584811b06ee041400f802700e207ec0df80b90632098200fc085003d0086584811b06ee2b9c1388b088027004c0108aa8803f3014015801e8043004c0428095007e0204010802b017230140ed80a4804300fc0098064803f0dbc08281f100dd004e04a803f00262c3408d802100a202e41968189003e062419680b9161a041407981fb135e02444c84021807e0254009804e803f048459882950041004e009801f0242045c57880430172038c028802700622652021c083128d007e00f844d05420e3c2308add150d007e0098083003e00a455f81dd00b618e433f80b906322c0401b87330095007e55f81dd15e602e40fb812b1515004e021809300a200a40098031006e2f1c05c805106de00a422680b30422007c0908117014e080c4eb401f80a20dbc1bb83e30542105c2d58c090116007c0898a3b0bc218a41e0804d032e094a00fc6ed003e0f04043804c80270144014801300630414090811710fa01aa009c0b90026048408b80f31329004e1b78c2f00a2014c22683e30542004c20b401f93e60262009c3e31812007c1cc80b9005211340098197008a00c4309837700b2044c1294013802600a40268415078208bc44189c48127010c0148083015200dc02580b903b621bc4ad408d806e11341d1837d0126203408e8c4108fe0eec314808d108a26f2054c79315c1010e19884610086014405680a8816700dc22683a306fa047406640ad820a048408b82f5128902a6013836f03e5029e0778b2e814b03bc55540a388c2028654381fb0d921b740018886812b02545be8095007e2c241bb811b03f601e431f87890e0900c61e78031079902060428245035a0cc40404095807e00f4582804786ee011c05c40918f8e0c442c0404783b6011a006c1990019023e31f8078811b18ac184862080630e0c0184087832e118400640438106010a039c0730d1d0206230894a80db)) (q (ReplayFast.packedGroup 6 0x7601e80f5072611ec55b400180020104259801f16aa046c01e83790b72129400e807880030104259803d0172011418c800b000201f41088bd5010a2f8406e81ed02b2080c00f8a9d03860e4c02e8a07065a223c3f485e301aa280408c8081064e0c0c1848a0314220af416b85cb141e1c5430986fb05322832040c277017a0694083407d807a011400f8b3c800302e401e80010c9a18b40974001863203ec01e826303aa0de409786750c5a1a6432182f1177a000404f83f30c39010603e80b90082149c5ab407d817201045ab80b90dc619dc1fe8b55007a12741bc8029005a2c5a020c07d0dba18f4020803a80fb00f43df8045003e2e0a02ccbdf07f900f605c800b00b22e1408d844100fa2d6461e865b0c7a00f203ec00b01022e2400d807d15d10206251800b00b202045c2405980b2002c045837716ee2e146038aba8117002c0478b590146022a047c00b00362ba40048aba8117002c00d8ae9003e2e245c2837117c207b41e980dd0172046c2208abb04362d6441d80d90cb901de00580d300db002c55d4059803e002c5a081cd0946119c485402d803e01840168c07017201645a6800901322ce2028c66f037100b602883e90059014600f86df0a4e02e200fc01f16ea007c6038ab880930124593401f80c20144036808b180e007c5a680770cfa22ac05c4077969a07b401382070016084433886ab0172070c1c988e91772281c22f814501dd007e0458c07003e2d3203ac63f0ce201d200fc08b180e01b41038379011e18fc03b80011672206c05c867301f6192400f408f8ce2206c59c408b80da0de40308085155e2f54556881b0c3a19c41e8802c80db002c108806116b207ec0438c0700d9021e0058b7680a30144005806100fb2fdc55d405180c22fdc1b8800b06f2081c252807d15562acc2b7891311c20bda016c4a5040e0de431f86eb00ee01e40168ab302260dec1d4834709d6014203ec1150d8a023a03ac12f017101b60428bd5048a06b44a4406b80362b82030c01b16c22a9a02bc01b03d204bc567405186f60322026c443042d00460088bcc8097081c5b2401b8206002c37286310c7a2aec00d8b77180e2e1401ec1fb16c9006e00581031576006c08d804a803702e4005810315762d6437286370cee01345bf865f0c6a192431c866b01e22a8c12d8b77006e301c5c2801b05562e340018001007a2d041cb80511712026c09e82cb093d01460788057016e0e445a0816308ca057404b86b2809b1c14025c0d3170901265558c07165500f60ef8465175d00ee0058b8904062ae45b28b830073301c5ba401988ca077c00c402583b6089200ec64511f9002e002800a801b30140708121065a0072005c00d00162aca006c00d001623545ba400d801600340128b7500162d3401e8b708063022406f8a1a80530f5408a80ea804b2dd45708025169a2a4404581fb0215009605c81d1169a0c645a6882705be2dca00ec18912850036005800d16ea118405c8b71072612dc474400d80162dd4005800d0432096c198846100fa00741bf83dd088e1dbc570836f022e076425780b908a60da42cb80af167100762308ae100f6031c09080e11289004e59e810f162900360618ae0801700340058013157203c455684670de50036009800b001a301c5c18b3f08ca0aac00180fd0171003646a800b8026002c5538ab9155a119c0068ab511d21abc33b839301ea0184382840115562adc0358abc801b128c1b78053001a2aac01c8ab706ee1c9a006c36f00a629d453b84a707c617ec05381091579002e1be80370662301c1d1804d007600740068ae71706014c013805100162df2006c331003a01341d18c07005200ec01b8027004a11841be803116a6003459d40258662118403e800b829e00940f8800a8053118403a401d809a0eb41ce837d188200ec1d18c07006e0474107801d15ce2e0c59f802700f60ddc23280b317ca01241da83bb01a22e2c221842914ae2cb41c980c716f90076230801d009a0e74603820f009600a4572404b809a0eb41be8c4100760e8c6038037023a009c03d80b317ca01241dd80d10172087c2e0811114b100a61bb8ae30946046c351401d88c201f401d804d0746301c01b814f003a2b9403d8028803b1184603801d00f62b3c0e6811b017207d413189d3010e285a014c027018e056a00ec37700760e8c0a7846100fa013401b84a3003a02c401280270e4e2b1a00ec461018e2b3c0e680b9025607d41318a168027004c00e8029157219b455740298052301c5ab8293170500a60148057010600dc0258197012a01b45584095806e015c1c880b7180e2d5407886e50556046c31a863700060004324865f093e026c09e82cb0171004e00e8013154e025455a8aaf007a2ae204ac02b157202e41b78053010a30145558039021e2ada009c37d0026301c018c031170601460ff87648063128c23088e90d621aa421d8531150e2d52009c37d18820e8c6038037023a00a40098ae716fa2d5c5c181fb017221240798319165a10cc6028771020a0a6c27d8a1d135d004e1d18c0706fa00dc08e846100ea004c0288b548027128c1bb8727002602845a9401382360ddc25180b901e6074404a8031002605d432984b8812b0a6c0508b1680eb2b5457283770141014605c81fb00a22a1a00ec01d00ea235455c4075980e) (q (ReplayFast.packedGroup 6 0xae415d869915e20bc4082825f045e2bf2002c001000e2bd40028b0b01720c640058033157d002e0008005000e084457a8b0b03fa02e418c800b160a03cc0068af1020a0f8c00a832d135d003600080f3000a2c2c0fe84a503860dc418c84970576032c3ad890f011219d40288263160e191c32a859715e6111c1b480c503da0e3c04e8a08801700040028b0b012600260068b06800f00040048abf001e0044584800500162bcc0038b00801f00040058af308ca002455f801116120014585800f0172077c4d286f10c7218c41c786cf17522c0401b856f160e0b3c57883e3073e00645868499063a171422185f880170004005800916322afa005c00100122afc007805f0c6e197c0088b0914fe29f4005845f01fe2c145808397006e15bc5868391160e02dc22181930285002e0008011161207a40d1800514fe29f41d9817908e2002c582861b0ac227c2005c0010012004458480051616002c5804011802611840084013800200240e98abe80230004251800f001213d455f400f800200240788abe801300040048af317ee2c2405c81e100f6098c079804f160a031c57880890576051c1a48be2801b301c580400b980e002c04980f915c9002e00084a50c620a7458340078002301c5828b071616072c302863100b5000e5548001800201dc003800b170a000600082030006036c05c4001800200440038b5480030004007836f0026086c05c8011001a001c0558b3c802700440038ab6802300440098001001e0dbc0068ab30436007459c40138002003c005809080230004007800b150a01c45a6400f80d6006c0038ae5180e2a9a006c00b00362ba40438001000e002c12d8071170900060008b710002001c5bd8c071569001e0008007002e00340138ab4801b001c000800300162dfc24e83770e4e2ca408d801700a60034008806300ce02e40e8800115322a540058b7f127e033c1038951016a0c4400740118002001c00b801316a6046c00d801f1676004402a8068803f0004003801700262d4c5628ab48027000c0008046802306fc005800106e62dfa006c0070002002c5bf811b017200340468b3a801b0004003800b16fe005c05c801116a6086c55a4007801a000c00b8377083a002c05c8013000e2d6418c81db05bd001e001800b0966030c03d80c7000d004e05c80f30236005c006802700060ddc20e849d0e4e0074008801f018601ec0638012803f000c24e80b900162c5c0828771037e08442dc803d131e18fc44786df0ce201740dc82d109750046001831900210076001809901710036001801706ee002c0068abb093a046c3938aab06de04145b38aad001603b455d400d802e1074001800b0966021400680170006002c0158abb155e2ab408d8064801b02b400640178006006c1bb811b017207440058ae9040e000c005801b15d200841eb401183b6000c42780730cf5000e001801b002e2b9c030801b15ca002c574801115aa02ec091401180362b84000801b15c629ec53c80b9003a0044572811b001602345744011894e0db400882f6803b02e400d800b15d22b1c00e8c07003d007600d800b15d229e40008ae315ca0074575806f017e015a00ec01b15ca002c57483790099005e0018001003a005c0118bf71569008e000801700162dfc55a8041002e00045a9800b01762dfa00bc029002e002c0a880b900460f8c01780e7037e00b45ac80150632098c052402d8172002c10885b9002a0cb40c480f300b9008e00b80b90016008c59780a9162d008e0718022805302e408280dd002e002c0118b2f0086023200bcbf700da01d400b401f825e19d455588750caa00c200bc0b9002e081c0468b65022a012200ecab900162e240008b7d0006009c01c8b830236007c03d8c05003a02e200fc00b1712000c0a8813f06e5000e00f800300362b9c0008b7d0172002c5c483790056081c0148771165a0aec08a8101006100a6005801f00062e2400d8ae70172079c5ab803b036a190a001c0b9001600b41088003003600a45748207008a006c5728ad50632046c06b404580060182016c003003600a45708301154d00a6005801b00062ba41038a7900022b8c04181e900de2bac03f8ae1180e00a457240038172002c000802d16fe2f5400d8055156a2d4c121831900062ee431686430083012c5bd8c0716e1000e005800116fe0de4001821c805b002c01680c3005607b410880b90ee22f8406e8041165e2c5c2dc8319038601743d289cf0087046c0244041805607b406180b90ee22f8406e80238112045400582110576031432a8641007a2d6418c81fb004500f61bc8042805b02e40f6802b0ee22f8406e8aab011204540058abb06f22aac43a82070d2d00a65b286410da6190c37783790b8a110c08d8b5106e9008e0e180e4803f007c000801b00162b3c5418b3b00e22ce200fcb3f00022cec59e800b1682006c567811b003e2ccc091863f0c82194432f82cf162a04141f180150172008c5a1401f80362b3c5fb8aac8003006c000806115ca0f4c01e8379172e006c000806115ca046c01e837917d100760748b2c8003000400e841d007a0de400f849d0052012200ec001007a0de4252802901262caa000c02d003a00045fb802d007a01040498b828083000405c802d001200f41bc8040805b00b401e4041809e2cf41e9849d00b1) (ReplayFast.packedGroup 3 0x18001001a00140078b04800b0004003800d0012020c57a80b90632001458487ad0dba1b843738ba90d5a1a04012819700160cec586838f1602113401b856f05422c1c2e48af0801300040088013001e2c140638af1059e0022007c001001d004e000800715ea02e40028b0903b62afc07b803e802300040038af5000a2c243e08656801f00145848007006a2bd2006c001000a1184584400b8002002c57984670cb1002e000800701e6166c57a81db063e002c22f84bf0dc21b8c356865f0d320cec177838f0572084c57881050dda0a84089843f0fe1002e000859b03b6128c40a87750dc6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20070 : (runProg 6 (evenMask 217) (s20070,get4 s20070 0) p20070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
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
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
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
  intro h8 h10 h16 h21 h34 h36 h38 h52 h56 h71 h74 h80 h85 h94 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u35 := (R u52 (R u36 (R u34 Z1821 34) 36) 52)
  have u40 := (R u52 (R u36 (R u34 Z1830 34) 36) 52)
  have u44 := (R u52 (R u36 (R u34 Z1832 34) 36) 52)
  have u4 := (R u52 (R u36 (R u34 Z1834 34) 36) 52)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s20070 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4306,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1156,Z5418,Z1156,Z1156⟩,(R Z2355 u38 38),Z3294⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z4520,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R u91 Z1384 91),(R (R Z6262 u40 40) u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2644 u116 116),Z3551⟩,⟨⟨(R u10 Z690 10),Z4698,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u27 Z1572 27),(R (R (R (R Z7137 u35 35) u40 40) u71 71) u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2854,Z3866⟩,⟨⟨Z935,(R Z4893 u8 8),Z935,Z935⟩,⟨(R u57 Z2067 57),(R (R Z7807 u40 40) u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z3116 57),Z4116⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4358,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5459,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2389,Z3311⟩,⟨⟨Z512,Z4552,Z512,Z512⟩,⟨(R u27 Z1403 27),(R (R Z6622 u40 40) u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u37 Z2708 37),Z3615⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z4732,(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨Z1628,(R (R (R Z7345 u40 40) u94 94) u104 104),Z1628,Z1628⟩,(R u121 Z2933 121),(R Z3980 u8 8)⟩,⟨⟨Z1026,Z5085,Z1026,Z1026⟩,(R (R Z2194 u35 35) u44 44),Z3180,(R Z4174 u56 56)⟩⟩,⟨⟨⟨Z175,Z4416,Z175,Z175⟩,⟨Z1243,Z5661,Z1243,Z1243⟩,(R u16 Z2439 16),Z3386⟩,⟨⟨Z618,Z4620,Z618,Z618⟩,⟨(R (R Z1494 u85 85) u94 94),Z6920,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,Z2784,Z3718⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z4770 u8 8),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R Z1812 u100 100),(R (R Z7544 u40 40) u104 104),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u57 Z2952 57),(R Z4024 u8 8)⟩,⟨⟨(R u21 Z1096 21),Z5180,(R u21 Z1096 21),(R u21 Z1096 21)⟩,(R u108 Z2265 108),(R Z3210 u94 94),Z4230⟩⟩,⟨⟨⟨Z287,Z4460,Z287,Z287⟩,⟨(R u10 Z1321 10),Z5851,(R u10 Z1321 10),(R u10 Z1321 10)⟩,(R u52 (R u34 Z2553 34) 52),Z3473⟩,⟨⟨(R u16 Z673 16),Z4666,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1513,(R (R (R Z7001 u35 35) u40 40) u104 104),Z1513,Z1513⟩,Z2805,Z3813⟩,⟨⟨Z910,(R Z4826 u8 8),Z910,Z910⟩,⟨(R u101 Z1898 101),(R (R (R (R Z7697 u35 35) u40 40) u94 94) u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 (R u27 Z3014 27) 57),Z4070⟩,⟨⟨Z1113,Z5321,Z1113,Z1113⟩,(R u101 Z2310 101),Z3263,Z4270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4320,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1181,Z5424,Z1181,Z1181⟩,Z2367,Z3298⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4528,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1389 91),(R (R (R Z6502 u40 40) u94 94) u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u52 (R u36 Z2650 36) 52),Z3570⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4708,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R u91 Z1586 91),(R (R (R Z7149 u40 40) u71 71) u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2858,Z3875⟩,⟨⟨(R u91 Z971 91),(R Z4901 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u121 Z2102 121),(R (R Z7815 u40 40) u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z3137 121),Z4130⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4368,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1231,Z5479,Z1231,Z1231⟩,Z2404,Z3315⟩,⟨⟨(R u91 Z541 91),Z4596,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1423 91),(R (R (R (R Z6740 u4 4) u40 40) u71 71) u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u101 Z2729 101),Z3632⟩,⟨⟨(R u16 Z778 16),(R Z4753 u8 8),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1654 u94 94),(R (R Z7371 u40 40) u104 104),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u121 Z2939 121),(R Z3988 u8 8)⟩,⟨⟨Z1036,Z5095,Z1036,Z1036⟩,(R u108 Z2201 108),Z3186,Z4182⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4434,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1247,Z5735,Z1247,Z1247⟩,Z2464,Z3415⟩,⟨⟨(R Z642 u5 5),Z4630,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1499 u85 85),Z6926,(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2793,Z3743⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4785 u8 8),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u37 Z1879 37),(R Z7640 u94 94),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2974 121),(R Z4032 u8 8)⟩,⟨⟨(R u21 Z1100 21),(R Z5187 u56 56),(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R u108 Z2272 108),Z3233,(R Z4240 u56 56)⟩⟩,⟨⟨⟨Z294,Z4468,Z294,Z294⟩,⟨(R (R Z1354 u74 74) u94 94),(R Z5857 u56 56),(R (R Z1354 u74 74) u94 94),(R (R Z1354 u74 74) u94 94)⟩,Z2574,Z3491⟩,⟨⟨(R u10 Z677 10),Z4674,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1517,(R (R Z7014 u40 40) u104 104),Z1517,Z1517⟩,(R Z2830 u56 56),Z3818⟩,⟨⟨Z918,(R Z4843 u8 8),Z918,Z918⟩,⟨(R u101 Z1903 101),(R (R (R Z7709 u40 40) u94 94) u104 104),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 (R u91 Z3040 91) 121),Z4086⟩,⟨⟨Z1134,Z5335,Z1134,Z1134⟩,(R u101 Z2317 101),Z3268,Z4282⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4336,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1197 u71 71) u85 85),Z5430,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,Z2376,Z3302⟩,⟨⟨(R Z455 u74 74),Z4536,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1393 91),(R (R (R Z6572 u35 35) u40 40) u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u52 (R u36 Z2657 36) 52),Z3579⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u94 94),(R Z4716 u56 56),(R (R (R Z723 u74 74) u80 80) u94 94),(R (R (R Z723 u74 74) u80 80) u94 94)⟩,⟨(R u91 Z1596 91),(R Z7164 u71 71),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2900,Z3881⟩,⟨⟨(R u91 Z980 91),Z5062,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u34 (R u10 Z2126 10) 34),(R u121 Z3149 121),Z4142⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4388,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1235,Z5507,Z1235,Z1235⟩,Z2427,Z3372⟩,⟨⟨(R u91 Z554 91),Z4604,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1427 91),(R (R (R (R Z6831 u4 4) u40 40) u94 94) u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u101 Z2740 101),Z3639⟩,⟨⟨(R u16 Z784 16),(R Z4761 u8 8),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R Z7376 u40 40) u104 104),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,(R u121 Z2943 121),(R Z4000 u8 8)⟩,⟨⟨(R Z1041 u116 116),Z5115,(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R u108 Z2250 108),Z3196,Z4196⟩⟩,⟨⟨⟨(R Z193 u100 100),Z4444,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1253,(R Z5747 u56 56),Z1253,Z1253⟩,(R u57 Z2490 57),Z3443⟩,⟨⟨Z647,Z4650,Z647,Z647⟩,⟨Z1504,Z6958,Z1504,Z1504⟩,Z2797,Z3752⟩,⟨⟨Z883,(R Z4799 u8 8),Z883,Z883⟩,⟨(R u101 Z1890 101),(R Z7659 u35 35),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2978 121),(R Z4040 u8 8)⟩,⟨⟨(R u21 Z1104 21),Z5211,(R u21 Z1104 21),(R u21 Z1104 21)⟩,Z2276,Z3241,Z4248⟩⟩,⟨⟨⟨Z298,Z4492,Z298,Z298⟩,⟨(R u27 Z1365 27),(R Z5870 u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R (R Z2590 u98 98) u116 116),Z3519⟩,⟨⟨(R u16 (R u10 Z682 10) 16),Z4682,(R u16 (R u10 Z682 10) 16),(R u16 (R u10 Z682 10) 16)⟩,⟨Z1526,(R (R (R Z7060 u40 40) u71 71) u104 104),Z1526,Z1526⟩,Z2837,Z3825⟩,⟨⟨Z925,(R Z4853 u8 8),Z925,Z925⟩,⟨(R u101 Z1941 101),(R (R (R Z7770 u35 35) u40 40) u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u108 Z3090 108),Z4098⟩,⟨⟨(R (R Z1143 u85 85) u94 94),Z5403,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,Z2329,Z3276,Z4290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4348,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1201,Z5441,Z1201,Z1201⟩,Z2380,Z3306⟩,⟨⟨(R u10 Z478 10),Z4544,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u27 Z1398 27),(R (R Z6608 u40 40) u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u52 (R u36 Z2667 36) 52),Z3602⟩,⟨⟨(R u16 Z732 16),Z4724,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u16 Z1620 16),Z7337,(R u16 Z1620 16),(R u16 Z1620 16)⟩,(R u57 Z2915 57),Z3891⟩,⟨⟨(R u52 Z1002 52),Z5081,(R u52 Z1002 52),(R u52 Z1002 52)⟩,(R u108 Z2155 108),Z3172,Z4162⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4400,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1239,Z5578,Z1239,Z1239⟩,Z2432,Z3378⟩,⟨⟨(R u16 (R u10 Z577 10) 16),Z4612,(R u16 (R u10 Z577 10) 16),(R u16 (R u10 Z577 10) 16)⟩,⟨Z1447,(R (R (R Z6860 u4 4) u40 40) u104 104),Z1447,Z1447⟩,(R (R Z2776 u38 38) u56 56),Z3666⟩,⟨⟨(R u16 Z793 16),(R Z4766 u8 8),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u36 (R u34 Z1726 34) 36),(R (R (R Z7531 u35 35) u40 40) u104 104),(R u36 (R u34 Z1726 34) 36),(R u36 (R u34 Z1726 34) 36)⟩,(R u57 Z2948 57),(R Z4008 u8 8)⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z5163,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R u108 Z2256 108),(R Z3206 u94 94),Z4212⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z4452,(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5841,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u121 Z2525 121),Z3449⟩,⟨⟨Z669,(R Z4658 u56 56),Z669,Z669⟩,⟨Z1508,Z6979,Z1508,Z1508⟩,Z2801,Z3763⟩,⟨⟨Z901,(R Z4807 u8 8),Z901,Z901⟩,⟨(R u101 Z1894 101),(R (R Z7665 u40 40) u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2982 121),(R Z4048 u8 8)⟩,⟨⟨Z1108,(R Z5264 u56 56),Z1108,Z1108⟩,(R u37 Z2290 37),Z3257,Z4258⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z4506,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1380 91),(R (R Z6070 u40 40) u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2632,Z3525⟩,⟨⟨(R u16 Z686 16),Z4690,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u27 Z1559 27),(R Z7117 u71 71),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2843,Z3859⟩,⟨⟨Z931,(R Z4858 u8 8),Z931,Z931⟩,⟨(R u37 Z1974 37),(R (R (R Z7775 u35 35) u40 40) u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z3105,(R Z4108 u56 56)⟩,⟨⟨Z1148,(R Z5408 u56 56),Z1148,Z1148⟩,Z2348,(R Z3289 u56 56),(R Z4298 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4308,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1158,Z5419,Z1158,Z1158⟩,Z2358,Z3295⟩,⟨⟨(R (R (R Z403 u71 71) u80 80) u104 104),Z4522,(R (R (R Z403 u71 71) u80 80) u104 104),(R (R (R Z403 u71 71) u80 80) u104 104)⟩,⟨(R u91 Z1385 91),(R (R Z6370 u40 40) u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R Z2645 u116 116),Z3563⟩,⟨⟨Z691,Z4700,Z691,Z691⟩,⟨(R u91 Z1580 91),(R (R Z7144 u35 35) u71 71),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2855,Z3868⟩,⟨⟨(R u27 Z941 27),(R (R Z4894 u8 8) u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u121 Z2093 121),(R (R Z7809 u40 40) u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z3118 57),Z4118⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4360,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5461,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2392,Z3312⟩,⟨⟨(R u27 Z518 27),Z4590,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1404 27),(R (R Z6624 u40 40) u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u37 (R u21 Z2710 21) 37),Z3616⟩,⟨⟨(R (R Z774 u71 71) u80 80),(R Z4740 u8 8),(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨Z1641,(R Z7347 u94 94),Z1641,Z1641⟩,(R u121 Z2934 121),(R Z3982 u8 8)⟩,⟨⟨Z1027,Z5089,Z1027,Z1027⟩,(R (R Z2195 u35 35) u44 44),Z3181,(R Z4176 u56 56)⟩⟩,⟨⟨⟨Z181,Z4418,Z181,Z181⟩,⟨Z1244,Z5695,Z1244,Z1244⟩,(R u16 Z2445 16),Z3388⟩,⟨⟨Z621,Z4622,Z621,Z621⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z6921 u94 94),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,Z2790,Z3722⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z4773 u8 8),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R Z1813 u100 100),(R (R Z7545 u40 40) u104 104),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u57 Z2953 57),(R Z4026 u8 8)⟩,⟨⟨(R u21 Z1097 21),Z5182,(R u21 Z1097 21),(R u21 Z1097 21)⟩,(R u108 Z2268 108),Z3211,Z4232⟩⟩,⟨⟨⟨Z288,Z4462,Z288,Z288⟩,⟨(R u10 Z1324 10),Z5852,(R u10 Z1324 10),(R u10 Z1324 10)⟩,(R u52 Z2554 52),Z3475⟩,⟨⟨(R u16 Z674 16),Z4668,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1514,(R (R Z7010 u40 40) u104 104),Z1514,Z1514⟩,Z2806,Z3814⟩,⟨⟨Z911,(R Z4827 u8 8),Z911,Z911⟩,⟨(R u101 Z1899 101),(R (R Z7699 u35 35) u94 94),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 (R u27 Z3015 27) 57),Z4072⟩,⟨⟨Z1114,Z5324,Z1114,Z1114⟩,(R u101 Z2311 101),Z3264,Z4272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4324,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1183,Z5426,Z1183,Z1183⟩,Z2371,Z3299⟩,⟨⟨(R u65 Z443 65),Z4530,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1390 91),(R (R (R Z6503 u40 40) u94 94) u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u52 Z2651 52),Z3572⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u94 94),(R Z4710 u56 56),(R (R (R Z720 u74 74) u80 80) u94 94),(R (R (R Z720 u74 74) u80 80) u94 94)⟩,⟨(R u91 Z1590 91),(R (R (R Z7150 u40 40) u71 71) u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2887,Z3876⟩,⟨⟨(R u91 Z973 91),(R Z4902 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u121 Z2106 121),(R (R Z7816 u40 40) u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z3138 121),Z4132⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4372,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1232,Z5494,Z1232,Z1232⟩,Z2406,Z3316⟩,⟨⟨(R u91 Z544 91),Z4598,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1424 91),(R (R (R Z6771 u4 4) u40 40) u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u101 Z2732 101),Z3633⟩,⟨⟨(R u16 Z780 16),(R Z4755 u8 8),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z7372 u40 40) u104 104),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,(R u121 Z2940 121),(R Z3990 u8 8)⟩,⟨⟨(R Z1037 u116 116),Z5099,(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R u108 Z2203 108),Z3187,Z4186⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4436,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1249,Z5736,Z1249,Z1249⟩,(R u108 Z2467 108),Z3417⟩,⟨⟨(R Z643 u5 5),(R Z4634 u56 56),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1501,Z6931,Z1501,Z1501⟩,Z2794,Z3746⟩,⟨⟨(R u65 Z859 65),(R Z4793 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1885 37),(R Z7642 u94 94),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2975 121),(R (R Z4034 u8 8) u56 56)⟩,⟨⟨(R u21 Z1101 21),Z5191,(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R u108 (R Z2273 u100 100) 108),Z3234,Z4242⟩⟩,⟨⟨⟨Z295,Z4480,Z295,Z295⟩,⟨(R (R Z1356 u74 74) u94 94),Z5860,(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,Z2585,Z3495⟩,⟨⟨(R u10 Z678 10),Z4676,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1518,(R (R Z7015 u40 40) u104 104),Z1518,Z1518⟩,Z2832,Z3820⟩,⟨⟨Z920,(R Z4847 u8 8),Z920,Z920⟩,⟨(R u101 Z1904 101),(R (R (R Z7710 u40 40) u94 94) u104 104),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u121 (R u91 Z3041 91) 121),Z4088⟩,⟨⟨Z1137,Z5341,Z1137,Z1137⟩,(R u101 Z2320 101),Z3270,Z4284⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4340,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1198 u71 71) u85 85),Z5431,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,Z2377,Z3303⟩,⟨⟨(R u10 Z471 10),(R Z4538 u56 56),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1394,(R (R Z6605 u40 40) u104 104),Z1394,Z1394⟩,(R u52 (R u36 Z2661 36) 52),Z3589⟩,⟨⟨Z724,(R Z4718 u56 56),Z724,Z724⟩,⟨(R u91 Z1597 91),(R Z7309 u94 94),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R (R Z2908 u104 104) u116 116),Z3882⟩,⟨⟨(R u91 Z982 91),Z5067,(R u91 Z982 91),(R u91 Z982 91)⟩,(R u34 (R u10 Z2135 10) 34),(R u121 Z3150 121),Z4146⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4394,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1236,Z5508,Z1236,Z1236⟩,Z2429,Z3373⟩,⟨⟨(R u91 Z557 91),(R Z4606 u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1428 91),(R (R (R (R Z6848 u4 4) u35 35) u40 40) u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2753,Z3641⟩,⟨⟨(R u16 Z787 16),(R Z4762 u8 8),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7504 u40 40) u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u121 Z2945 121),(R Z4002 u8 8)⟩,⟨⟨(R u21 Z1044 21),Z5116,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u108 Z2252 108),Z3198,Z4198⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4446,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5748 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R Z2511 u33 33),Z3445⟩,⟨⟨Z665,Z4652,Z665,Z665⟩,⟨Z1505,(R Z6973 u35 35),Z1505,Z1505⟩,Z2798,Z3754⟩,⟨⟨Z894,(R Z4800 u8 8),Z894,Z894⟩,⟨(R u101 Z1891 101),(R (R Z7661 u40 40) u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2979 121),(R Z4042 u8 8)⟩,⟨⟨(R u21 Z1105 21),Z5216,(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u37 Z2278 37),Z3245,Z4250⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),(R Z4498 u56 56),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u27 Z1377 27),(R Z5871 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R (R Z2591 u98 98) u116 116),Z3521⟩,⟨⟨(R u16 (R u10 Z683 10) 16),Z4684,(R u16 (R u10 Z683 10) 16),(R u16 (R u10 Z683 10) 16)⟩,⟨Z1553,(R (R (R Z7087 u40 40) u71 71) u104 104),Z1553,Z1553⟩,Z2839,Z3835⟩,⟨⟨Z927,(R (R Z4855 u8 8) u56 56),Z927,Z927⟩,⟨Z1958,(R (R (R Z7771 u35 35) u40 40) u104 104),Z1958,Z1958⟩,(R u108 Z3094 108),Z4100⟩,⟨⟨(R (R Z1145 u85 85) u94 94),(R Z5404 u56 56),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,Z2335,Z3277,Z4292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4350,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1206,Z5443,Z1206,Z1206⟩,Z2381,Z3307⟩,⟨⟨(R u10 (R Z480 u2 2) 10),Z4546,(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨(R u27 Z1399 27),(R (R Z6610 u40 40) u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2700,Z3604⟩,⟨⟨(R u16 Z733 16),Z4726,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1621,Z7338,Z1621,Z1621⟩,(R u57 Z2929 57),(R Z3974 u8 8)⟩,⟨⟨(R u52 Z1004 52),Z5082,(R u52 Z1004 52),(R u52 Z1004 52)⟩,(R (R Z2168 u74 74) u98 98),Z3173,Z4164⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4406 u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1240,Z5587,Z1240,Z1240⟩,Z2433,Z3380⟩,⟨⟨(R u108 Z600 108),Z4614,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u21 Z1455 21),(R (R (R Z6861 u4 4) u40 40) u104 104),(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R (R Z2777 u38 38) u56 56),Z3668⟩,⟨⟨(R u16 Z796 16),(R Z4767 u8 8),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R Z7540 u40 40) u104 104),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38)⟩,(R u57 Z2949 57),(R Z4016 u8 8)⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z5172,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R u108 Z2259 108),(R Z3207 u94 94),Z4218⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R Z4454 u56 56),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5847 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u121 Z2529 121),Z3469⟩,⟨⟨Z670,(R Z4660 u56 56),Z670,Z670⟩,⟨Z1509,Z6981,Z1509,Z1509⟩,Z2802,Z3773⟩,⟨⟨(R Z906 u2 2),(R (R Z4809 u8 8) u56 56),(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R u101 Z1895 101),(R (R Z7666 u40 40) u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2998,Z4054⟩,⟨⟨Z1110,(R Z5299 u56 56),Z1110,Z1110⟩,(R u37 Z2291 37),Z3259,Z4262⟩⟩,⟨⟨⟨Z391,Z4508,Z391,Z391⟩,⟨(R u91 Z1381 91),(R (R Z6072 u40 40) u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2639,Z3545⟩,⟨⟨(R u16 Z687 16),Z4692,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u27 Z1560 27),(R (R (R Z7119 u35 35) u71 71) u94 94),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2845,Z3860⟩,⟨⟨Z932,(R (R Z4890 u8 8) u56 56),Z932,Z932⟩,⟨(R u101 Z1995 101),(R (R Z7803 u40 40) u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z3106 57),Z4110⟩,⟨⟨(R u21 Z1151 21),Z5409,(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R Z2351 u38 38),(R Z3290 u56 56),(R Z4300 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4310,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 Z1162 21),Z5420,(R u21 Z1162 21),(R u21 Z1162 21)⟩,Z2359,Z3296⟩,⟨⟨(R (R (R Z404 u71 71) u80 80) u104 104),Z4524,(R (R (R Z404 u71 71) u80 80) u104 104),(R (R (R Z404 u71 71) u80 80) u104 104)⟩,⟨(R u91 Z1387 91),(R (R Z6462 u40 40) u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2646,Z3564⟩,⟨⟨Z706,Z4704,Z706,Z706⟩,⟨(R u91 Z1584 91),(R (R (R Z7146 u40 40) u71 71) u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2856,Z3873⟩,⟨⟨(R u27 Z945 27),(R (R Z4898 u8 8) u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u121 Z2096 121),(R (R Z7810 u40 40) u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z3132 121),Z4126⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4364,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5462,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,Z2398,Z3313⟩,⟨⟨(R u27 Z522 27),Z4592,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1421 91),(R (R Z6626 u40 40) u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u37 (R u21 Z2716 21) 37),Z3619⟩,⟨⟨(R (R Z775 u71 71) u80 80),(R Z4751 u8 8),(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨Z1650,(R Z7348 u94 94),Z1650,Z1650⟩,(R u121 Z2935 121),(R Z3984 u8 8)⟩,⟨⟨Z1029,Z5090,Z1029,Z1029⟩,(R u108 Z2197 108),Z3182,Z4178⟩⟩,⟨⟨⟨Z184,Z4426,Z184,Z184⟩,⟨Z1245,Z5732,Z1245,Z1245⟩,(R u16 Z2451 16),Z3390⟩,⟨⟨(R Z639 u5 5),Z4626,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1496 u94 94),(R Z6923 u35 35),(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2791,Z3724⟩,⟨⟨Z830,(R Z4778 u8 8),Z830,Z830⟩,⟨(R Z1814 u100 100),Z7565,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u57 Z2956 57),(R Z4028 u8 8)⟩,⟨⟨(R u21 Z1098 21),(R Z5183 u56 56),(R u21 Z1098 21),(R u21 Z1098 21)⟩,(R u108 (R Z2270 u100 100) 108),Z3219,Z4236⟩⟩,⟨⟨⟨Z289,Z4464,Z289,Z289⟩,⟨Z1329,(R Z5853 u56 56),Z1329,Z1329⟩,(R u52 (R u34 Z2557 34) 52),Z3488⟩,⟨⟨(R u16 Z675 16),Z4670,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1515,(R (R Z7011 u40 40) u104 104),Z1515,Z1515⟩,Z2824,Z3816⟩,⟨⟨Z913,(R Z4836 u8 8),Z913,Z913⟩,⟨(R u101 Z1901 101),(R (R (R Z7706 u40 40) u94 94) u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 (R u91 Z3029 91) 121),Z4078⟩,⟨⟨Z1115,Z5328,Z1115,Z1115⟩,(R u101 Z2313 101),Z3265,Z4278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4326,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1195 u71 71) u85 85),Z5428,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,Z2374,Z3300⟩,⟨⟨(R u65 Z447 65),Z4532,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1391 91),(R (R (R Z6504 u40 40) u94 94) u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u52 (R u36 Z2655 36) 52),Z3574⟩,⟨⟨(R (R Z721 u80 80) u94 94),(R Z4712 u56 56),(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R u91 Z1591 91),(R (R (R Z7151 u40 40) u71 71) u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2889,Z3879⟩,⟨⟨(R u91 Z977 91),(R Z4903 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2112,(R (R Z7817 u40 40) u104 104),Z2112,Z2112⟩,(R u121 Z3143 121),Z4138⟩⟩,⟨⟨⟨Z88,Z4374,Z88,Z88⟩,⟨Z1233,Z5496,Z1233,Z1233⟩,Z2408,Z3326⟩,⟨⟨(R u91 Z546 91),Z4600,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1425 91),(R (R (R Z6798 u4 4) u40 40) u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u101 Z2734 101),Z3635⟩,⟨⟨(R u16 Z781 16),(R Z4756 u8 8),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z7374 u40 40) u104 104),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,(R u121 Z2941 121),(R Z3994 u8 8)⟩,⟨⟨(R Z1038 u116 116),Z5101,(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R u108 Z2205 108),Z3192,Z4190⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4438,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1250,Z5737,Z1250,Z1250⟩,(R u108 Z2473 108),Z3418⟩,⟨⟨(R Z644 u5 5),Z4642,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1502,(R Z6948 u94 94),Z1502,Z1502⟩,Z2795,Z3749⟩,⟨⟨(R u65 Z866 65),(R (R Z4795 u8 8) u56 56),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R (R Z7652 u35 35) u40 40) u104 104),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,(R u121 Z2976 121),(R (R Z4036 u8 8) u56 56)⟩,⟨⟨(R u21 Z1102 21),Z5196,(R u21 Z1102 21),(R u21 Z1102 21)⟩,(R u108 (R Z2274 u100 100) 108),Z3237,Z4244⟩⟩,⟨⟨⟨Z296,Z4486,Z296,Z296⟩,⟨(R Z1357 u74 74),(R Z5863 u56 56),(R Z1357 u74 74),(R Z1357 u74 74)⟩,(R (R Z2588 u98 98) u116 116),Z3496⟩,⟨⟨Z679,(R Z4678 u56 56),Z679,Z679⟩,⟨Z1521,Z7035,Z1521,Z1521⟩,Z2833,Z3823⟩,⟨⟨Z922,(R Z4850 u8 8),Z922,Z922⟩,⟨(R u101 Z1939 101),(R (R (R Z7711 u40 40) u94 94) u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z3052,Z4090⟩,⟨⟨Z1140,Z5357,Z1140,Z1140⟩,(R u101 Z2322 101),Z3271,Z4286⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4342,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1199 u71 71),Z5432,(R Z1199 u71 71),(R Z1199 u71 71)⟩,Z2378,Z3304⟩,⟨⟨(R u10 Z472 10),(R Z4540 u56 56),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u27 Z1395 27),(R (R Z6606 u40 40) u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u52 Z2662 52),Z3591⟩,⟨⟨(R u16 Z726 16),(R Z4720 u56 56),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u91 Z1598 91),(R (R Z7312 u40 40) u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R (R Z2910 u104 104) u116 116),Z3883⟩,⟨⟨Z985,(R Z5069 u56 56),Z985,Z985⟩,(R u34 (R u10 Z2137 10) 34),Z3155,Z4148⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4396,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1237,Z5572,Z1237,Z1237⟩,Z2430,Z3375⟩,⟨⟨(R u91 Z558 91),(R Z4608 u56 56),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1429 91),(R (R (R Z6857 u4 4) u40 40) u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2771,Z3661⟩,⟨⟨(R u16 Z789 16),(R (R Z4764 u8 8) u56 56),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R (R Z7514 u40 40) u94 94) u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2946,(R Z4004 u8 8)⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z5127,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,(R u108 Z2253 108),Z3201,Z4204⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4448,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5749 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u121 Z2516 121),Z3446⟩,⟨⟨Z666,Z4654,Z666,Z666⟩,⟨Z1506,(R (R Z6974 u40 40) u104 104),Z1506,Z1506⟩,Z2799,Z3756⟩,⟨⟨Z896,(R Z4801 u8 8),Z896,Z896⟩,⟨(R u101 Z1892 101),(R (R Z7662 u40 40) u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2980 121),(R Z4044 u8 8)⟩,⟨⟨Z1106,(R Z5218 u56 56),Z1106,Z1106⟩,(R u37 Z2285 37),Z3246,Z4254⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z4502,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1378 91),(R (R (R Z5998 u4 4) u40 40) u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R (R Z2593 u98 98) u116 116),Z3522⟩,⟨⟨(R u16 (R u10 Z684 10) 16),Z4686,(R u16 (R u10 Z684 10) 16),(R u16 (R u10 Z684 10) 16)⟩,⟨(R u27 Z1554 27),(R (R (R Z7110 u40 40) u71 71) u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2840,Z3854⟩,⟨⟨Z929,(R Z4856 u8 8),Z929,Z929⟩,⟨(R u37 Z1972 37),(R (R (R Z7773 u35 35) u40 40) u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u108 Z3097 108),Z4102⟩,⟨⟨(R (R Z1146 u85 85) u94 94),Z5405,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,Z2341,Z3280,Z4294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4354 u56 56),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1212,Z5452,Z1212,Z1212⟩,Z2382,Z3308⟩,⟨⟨(R u10 (R Z481 u2 2) 10),Z4548,(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨(R u27 Z1400 27),(R (R Z6612 u40 40) u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u37 Z2703 37),Z3613⟩,⟨⟨Z739,Z4728,Z739,Z739⟩,⟨(R u16 Z1622 16),Z7342,(R u16 Z1622 16),(R u16 Z1622 16)⟩,(R u121 Z2931 121),(R Z3976 u8 8)⟩,⟨⟨Z1018,Z5083,Z1018,Z1018⟩,Z2170,Z3174,Z4166⟩⟩,⟨⟨⟨Z172,(R Z4408 u56 56),Z172,Z172⟩,⟨Z1241,Z5596,Z1241,Z1241⟩,Z2434,Z3382⟩,⟨⟨(R u108 Z611 108),Z4616,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u21 Z1456 21),(R (R (R Z6862 u4 4) u40 40) u104 104),(R u21 Z1456 21),(R u21 Z1456 21)⟩,(R Z2778 u38 38),Z3670⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R Z4768 u8 8),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1808,(R (R Z7541 u40 40) u104 104),Z1808,Z1808⟩,(R u57 Z2950 57),(R Z4020 u8 8)⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z5175,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,(R u108 Z2261 108),(R Z3208 u94 94),Z4220⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z4456 u56 56),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5848 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2537,Z3470⟩,⟨⟨Z671,Z4662,Z671,Z671⟩,⟨Z1511,(R (R (R Z6984 u40 40) u94 94) u104 104),Z1511,Z1511⟩,Z2803,Z3810⟩,⟨⟨(R Z908 u2 2),(R Z4810 u8 8),(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R u101 Z1896 101),Z7675,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 (R u27 Z3003 27) 57),Z4058⟩,⟨⟨Z1111,Z5313,Z1111,Z1111⟩,(R u101 Z2304 101),Z3260,Z4264⟩⟩,⟨⟨⟨(R (R Z400 u71 71) u80 80),Z4510,(R (R Z400 u71 71) u80 80),(R (R Z400 u71 71) u80 80)⟩,⟨(R u91 Z1382 91),(R (R (R Z6138 u40 40) u71 71) u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R Z2641 u116 116),Z3546⟩,⟨⟨(R u10 Z688 10),(R Z4694 u56 56),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u27 Z1566 27),(R (R (R (R Z7120 u40 40) u71 71) u94 94) u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2850,Z3861⟩,⟨⟨Z933,(R Z4891 u8 8),Z933,Z933⟩,⟨(R u101 Z1996 101),(R (R Z7805 u40 40) u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 Z3110 57),Z4112⟩,⟨⟨(R u21 Z1152 21),(R Z5412 u56 56),(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R Z2353 u38 38),Z3291,Z4302⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4312,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1164 21),Z5422,(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2365,Z3297⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4526,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u91 Z1388 91),(R (R (R Z6501 u40 40) u94 94) u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u52 Z2649 52),Z3566⟩,⟨⟨(R (R (R Z718 u74 74) u80 80) u94 94),Z4706,(R (R (R Z718 u74 74) u80 80) u94 94),(R (R (R Z718 u74 74) u80 80) u94 94)⟩,⟨(R u91 Z1585 91),(R (R (R Z7147 u40 40) u71 71) u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2857,Z3874⟩,⟨⟨(R u91 Z967 91),(R (R Z4900 u8 8) u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u121 Z2100 121),(R (R Z7811 u40 40) u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z3136 121),Z4128⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4366,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1230,Z5463,Z1230,Z1230⟩,Z2401,Z3314⟩,⟨⟨(R u27 Z531 27),Z4594,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1422 91),(R (R (R Z6723 u4 4) u40 40) u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u37 (R u21 Z2719 21) 37),Z3620⟩,⟨⟨(R Z776 u71 71),(R Z4752 u8 8),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R (R Z7362 u35 35) u40 40) u104 104),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,(R u121 Z2938 121),(R Z3986 u8 8)⟩,⟨⟨Z1032,Z5091,Z1032,Z1032⟩,(R u108 Z2198 108),Z3184,Z4180⟩⟩,⟨⟨⟨Z188,Z4428,Z188,Z188⟩,⟨Z1246,(R Z5734 u56 56),Z1246,Z1246⟩,(R u108 Z2462 108),Z3412⟩,⟨⟨(R Z640 u5 5),Z4628,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R (R Z1498 u85 85) u94 94),(R (R Z6924 u40 40) u104 104),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,Z2792,Z3742⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z4780 u8 8) u56 56),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1817,(R (R (R Z7635 u40 40) u94 94) u104 104),Z1817,Z1817⟩,(R u121 Z2973 121),(R Z4030 u8 8)⟩,⟨⟨(R u21 Z1099 21),Z5184,(R u21 Z1099 21),(R u21 Z1099 21)⟩,(R u108 (R Z2271 u100 100) 108),Z3232,(R Z4238 u56 56)⟩⟩,⟨⟨⟨Z293,Z4466,Z293,Z293⟩,⟨Z1348,Z5854,Z1348,Z1348⟩,(R u34 Z2560 34),Z3489⟩,⟨⟨(R u10 Z676 10),Z4672,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1516,(R (R Z7013 u40 40) u104 104),Z1516,Z1516⟩,(R Z2829 u56 56),Z3817⟩,⟨⟨Z914,(R Z4838 u8 8),Z914,Z914⟩,⟨(R u101 Z1902 101),(R (R (R Z7707 u40 40) u94 94) u104 104),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 (R u91 Z3038 91) 121),Z4080⟩,⟨⟨Z1133,Z5334,Z1133,Z1133⟩,(R u101 Z2316 101),Z3267,Z4280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4328,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1196 u85 85),Z5429,(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2375,Z3301⟩,⟨⟨(R u65 Z450 65),Z4534,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1392 91),(R (R (R Z6570 u35 35) u40 40) u104 104),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u52 Z2656 52),Z3578⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R Z4714 u56 56),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R u91 Z1592 91),(R Z7160 u71 71),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2894,Z3880⟩,⟨⟨(R u91 Z979 91),Z5059,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2117,Z7834,Z2117,Z2117⟩,(R u121 Z3144 121),Z4140⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4380,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1234,Z5506,Z1234,Z1234⟩,Z2418,Z3339⟩,⟨⟨(R u91 Z548 91),Z4602,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1426 91),(R (R (R Z6821 u4 4) u40 40) u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u101 Z2738 101),Z3637⟩,⟨⟨(R u16 Z783 16),(R Z4757 u8 8),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1657 u80 80),(R (R Z7375 u40 40) u104 104),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u121 Z2942 121),(R Z3996 u8 8)⟩,⟨⟨(R Z1040 u116 116),Z5104,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z2222,Z3195,Z4192⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4442,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1251,(R Z5739 u56 56),Z1251,Z1251⟩,(R (R Z2485 u80 80) u104 104),Z3441⟩,⟨⟨Z645,Z4646,Z645,Z645⟩,⟨Z1503,(R (R Z6951 u40 40) u104 104),Z1503,Z1503⟩,Z2796,Z3750⟩,⟨⟨(R Z878 u85 85),(R Z4796 u8 8),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 Z1889 101),(R Z7658 u35 35),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2977 121),(R Z4038 u8 8)⟩,⟨⟨(R u21 Z1103 21),Z5208,(R u21 Z1103 21),(R u21 Z1103 21)⟩,(R u108 (R Z2275 u100 100) 108),Z3239,Z4246⟩⟩,⟨⟨⟨Z297,Z4490,Z297,Z297⟩,⟨(R (R Z1358 u74 74) u94 94),(R Z5869 u56 56),(R (R Z1358 u74 74) u94 94),(R (R Z1358 u74 74) u94 94)⟩,(R Z2589 u116 116),Z3517⟩,⟨⟨Z680,(R Z4680 u56 56),Z680,Z680⟩,⟨Z1524,(R Z7056 u71 71),Z1524,Z1524⟩,Z2834,Z3824⟩,⟨⟨Z924,(R Z4852 u8 8),Z924,Z924⟩,⟨(R u101 Z1940 101),(R Z7731 u94 94),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R Z3075 u44 44),Z4094⟩,⟨⟨(R (R Z1142 u85 85) u94 94),Z5360,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,Z2325,Z3274,Z4288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4346,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1200 u71 71) u85 85),Z5437,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,Z2379,Z3305⟩,⟨⟨(R u10 Z475 10),Z4542,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u27 Z1397 27),(R (R Z6607 u40 40) u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u52 (R u36 Z2663 36) 52),Z3598⟩,⟨⟨(R u16 Z728 16),Z4722,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1606,(R (R Z7335 u40 40) u104 104),Z1606,Z1606⟩,(R (R Z2911 u104 104) u116 116),Z3886⟩,⟨⟨Z989,Z5070,Z989,Z989⟩,(R u108 Z2144 108),Z3158,Z4156⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4398,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1238,Z5574,Z1238,Z1238⟩,Z2431,Z3376⟩,⟨⟨Z565,Z4610,Z565,Z565⟩,⟨(R u91 Z1430 91),(R (R (R Z6858 u4 4) u40 40) u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R (R Z2774 u38 38) u56 56),Z3663⟩,⟨⟨(R u16 Z790 16),(R Z4765 u8 8),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z7516 u94 94),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u57 Z2947 57),(R Z4006 u8 8)⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z5142,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R u108 Z2255 108),Z3205,Z4210⟩⟩,⟨⟨⟨Z247,Z4450,Z247,Z247⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5796,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u121 Z2519 121),Z3447⟩,⟨⟨Z668,Z4656,Z668,Z668⟩,⟨Z1507,Z6976,Z1507,Z1507⟩,Z2800,Z3757⟩,⟨⟨Z898,(R Z4802 u8 8),Z898,Z898⟩,⟨(R u101 Z1893 101),(R (R Z7664 u40 40) u104 104),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z2981 121),(R Z4046 u8 8)⟩,⟨⟨Z1107,(R Z5231 u56 56),Z1107,Z1107⟩,(R u37 Z2287 37),Z3251,Z4256⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z4504,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1379 91),(R (R (R Z6000 u4 4) u40 40) u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2594,Z3524⟩,⟨⟨(R u16 Z685 16),Z4688,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u27 Z1558 27),(R Z7113 u71 71),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2841,Z3858⟩,⟨⟨Z930,(R Z4857 u8 8),Z930,Z930⟩,⟨(R u37 Z1973 37),(R (R (R Z7774 u35 35) u40 40) u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R Z3100 u116 116),(R Z4106 u56 56)⟩,⟨⟨(R Z1147 u94 94),Z5406,(R Z1147 u94 94),(R Z1147 u94 94)⟩,Z2345,Z3283,Z4296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4356 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1222 u8 8),Z5458,(R Z1222 u8 8),(R Z1222 u8 8)⟩,Z2388,Z3310⟩,⟨⟨(R u10 (R Z484 u2 2) 10),Z4550,(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨(R u27 Z1401 27),(R (R Z6618 u40 40) u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u37 Z2706 37),Z3614⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z4730,(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨(R u16 Z1626 16),(R (R Z7344 u35 35) u94 94),(R u16 Z1626 16),(R u16 Z1626 16)⟩,(R u121 Z2932 121),(R Z3978 u8 8)⟩,⟨⟨Z1021,(R Z5084 u56 56),Z1021,Z1021⟩,(R Z2193 u44 44),Z3178,Z4168⟩⟩,⟨⟨⟨Z173,Z4412,Z173,Z173⟩,⟨Z1242,Z5606,Z1242,Z1242⟩,Z2435,Z3384⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4618,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1470,(R (R (R Z6893 u40 40) u71 71) u104 104),Z1470,Z1470⟩,(R (R Z2779 u38 38) u56 56),Z3716⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z4769 u8 8),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1811,(R (R Z7543 u40 40) u104 104),Z1811,Z1811⟩,(R u57 Z2951 57),(R Z4022 u8 8)⟩,⟨⟨Z1095,(R Z5179 u56 56),Z1095,Z1095⟩,(R u108 Z2262 108),(R Z3209 u94 94),Z4226⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),Z4458,(R (R (R Z272 u2 2) u5 5) u38 38),(R (R (R Z272 u2 2) u5 5) u38 38)⟩,⟨Z1307,Z5850,Z1307,Z1307⟩,Z2541,Z3472⟩,⟨⟨(R u16 (R u10 Z672 10) 16),Z4664,(R u16 (R u10 Z672 10) 16),(R u16 (R u10 Z672 10) 16)⟩,⟨Z1512,(R Z6986 u94 94),Z1512,Z1512⟩,Z2804,Z3811⟩,⟨⟨(R Z909 u2 2),(R Z4815 u8 8),(R Z909 u2 2),(R Z909 u2 2)⟩,⟨(R u101 Z1897 101),Z7679,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u57 (R u27 Z3012 27) 57),Z4062⟩,⟨⟨Z1112,Z5316,Z1112,Z1112⟩,(R u101 Z2307 101),Z3262,Z4266⟩⟩,⟨⟨⟨(R (R (R Z401 u71 71) u80 80) u104 104),Z4518,(R (R (R Z401 u71 71) u80 80) u104 104),(R (R (R Z401 u71 71) u80 80) u104 104)⟩,⟨(R u91 Z1383 91),(R (R (R Z6140 u40 40) u71 71) u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R Z2642 u116 116),Z3550⟩,⟨⟨(R u10 Z689 10),(R Z4696 u56 56),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u27 Z1571 27),(R (R Z7123 u71 71) u94 94),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2853,Z3864⟩,⟨⟨Z934,(R Z4892 u8 8),Z934,Z934⟩,⟨(R u101 Z1998 101),(R (R Z7806 u40 40) u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 Z3112 57),Z4114⟩,⟨⟨Z1154,Z5415,Z1154,Z1154⟩,(R Z2354 u38 38),Z3292,Z4304⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20070 ok20070)
