import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s22364 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 131954482987054) (lf 90119) (lf 90119)) (node (lf 11745419427) (lf 120954265763920) (lf 11745419427) (lf 11745419427)) (node (lf 14430150867) (lf 96762392526896) (lf 14430150867) (lf 14430150867)) (lf 8523833403)) (node (node (lf 113261375897743) (lf 16107421726) (lf 113261375897743) (lf 113261375897743)) (node (lf 16040468655) (lf 8190993956846249820172) (lf 16040468655) (lf 16040468655)) (lf 123709890928797) (lf 141304224555201)) (node (node (lf 101715631349909) (lf 7895990175650529263644) (lf 101715631349909) (lf 101715631349909)) (node (lf 1368215) (lf 738668408912248846) (lf 1368215) (lf 1368215)) (lf 7852564517) (lf 3424565)) (node (node (lf 122608365592719) (lf 1080969475228434476) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362477601) (lf 11006148634) (lf 4362477601) (lf 4362477601)) (lf 9372026984762365821102) (lf 3482023))) (node (node (node (lf 9463472261) (lf 1035935129564659776) (lf 9463472261) (lf 9463472261)) (node (lf 101716705222821) (lf 16577691740) (lf 101716705222821) (lf 101716705222821)) (node (lf 16443416725) (lf 655430) (lf 16443416725) (lf 16443416725)) (lf 141304224768221)) (node (node (lf 10182981046451145187346) (lf 16107700288) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 11215908654132681343016) (lf 1152998479010938892) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 69825364451359) (lf 3195149)) (node (node (lf 18143888236565) (lf 1080966175619760156) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622837) (lf 1152999578522927118) (lf 16711622837) (lf 16711622837)) (lf 7315742819) (lf 3195205)) (node (node (lf 10625756967207516225560) (lf 74774777298952) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1728707) (lf 14764703770) (lf 1728707) (lf 1728707)) (lf 2007267) (lf 3383707))) (node (node (node (lf 10134610055) (lf 1117015865977405536) (lf 10134610055) (lf 10134610055)) (node (lf 1417261) (lf 9127018504) (lf 1417261) (lf 1417261)) (node (lf 16711950489) (lf 1071986461069115462) (lf 16711950489) (lf 16711950489)) (lf 141304358985967)) (node (node (lf 7822230220957885309060) (lf 6641530511643681980440) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1080969475564880040) (lf 8707655913298387664908) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 53332690051105) (lf 3424537)) (node (node (lf 1946329101) (lf 9371909845535072895004) (lf 1946329101) (lf 1946329101)) (node (lf 8389091373) (lf 720657309608706068) (lf 8389091373) (lf 8389091373)) (lf 1639378441399517284) (lf 3490133)) (node (node (lf 1368227) (lf 135799216144398) (lf 1368227) (lf 1368227)) (node (lf 1679555) (lf 1062937480238071840) (lf 1679555) (lf 1679555)) (lf 8389566549) (lf 15033983072))) (node (node (node (lf 147337511018506) (lf 16107372568) (lf 147337511018506) (lf 147337511018506)) (node (lf 15906218125) (lf 1071931485487415304) (lf 15906218125) (lf 15906218125)) (node (lf 16846135515) (lf 1153051255569743952) (lf 16846135515) (lf 16846135515)) (lf 70927023808577)) (node (node (lf 1253401) (lf 6862945485923151052828) (lf 1253401) (lf 1253401)) (node (lf 1098979476296319140) (lf 8781641047976964751372) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 141302345490593) (lf 3178789)) (node (node (lf 52229017165851) (lf 8412471989217083588638) (lf 52229017165851) (lf 52229017165851)) (node (lf 4228243487) (lf 1071938082557181972) (lf 4228243487) (lf 4228243487)) (lf 9298240007367613317292) (lf 3514795)) (node (node (lf 95119098552453) (lf 12013928496) (lf 95119098552453) (lf 95119098552453)) (node (lf 6376005711) (lf 990882084149575716) (lf 6376005711) (lf 6376005711)) (lf 974935) (lf 1026927927893983260)))) (node (node (node (node (lf 1161947396767301638) (lf 954870335466537012) (lf 1161947396767301638) (lf 1161947396767301638)) (node (lf 1384489) (lf 974928) (lf 1384489) (lf 1384489)) (node (lf 1744981) (lf 990888681219424304) (lf 1744981) (lf 1744981)) (lf 16980598971)) (node (node (lf 5570207763) (lf 105564659515436) (lf 5570207763) (lf 5570207763)) (node (lf 11745419407) (lf 6493920523659648335884) (lf 11745419407) (lf 11745419407)) (lf 139103053717661) (lf 9482770506747171569856)) (node (node (lf 101715631349897) (lf 9150368772665060474908) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543157) (lf 792711604440793102) (lf 4362543157) (lf 4362543157)) (lf 129757741858980) (lf 3473719)) (node (node (lf 999903581619609742) (lf 9371954901322555981888) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 106115691323553) (lf 5369282586) (lf 106115691323553) (lf 106115691323553)) (lf 132507192107185) (lf 3252619))) (node (node (node (lf 11074117765) (lf 1144021520621748288) (lf 11074117765) (lf 11074117765)) (node (lf 828759099802173604) (lf 15972810803) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 12618104422856248672278) (lf 999920069864292422) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 141304224653533)) (node (node (lf 99516339626131) (lf 16107880534) (lf 99516339626131) (lf 99516339626131)) (node (lf 97318524526761) (lf 87970325725196) (lf 97318524526761) (lf 97318524526761)) (lf 140202833862815) (lf 3326221)) (node (node (lf 15944730714125) (lf 7822284264148849655836) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416524441) (lf 1062927584633421838) (lf 12416524441) (lf 12416524441)) (lf 16040960235) (lf 3342661)) (node (node (lf 123708011454621) (lf 98415686139916) (lf 123708011454621) (lf 123708011454621)) (node (lf 6912925767) (lf 792721500716531744) (lf 6912925767) (lf 6912925767)) (lf 2023651) (lf 3277185))) (node (node (node (lf 1188972293469052934) (lf 131956697751652) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 3288702989) (lf 738665110377365512) (lf 3288702989) (lf 3288702989)) (node (lf 136353804877976) (lf 14764703824) (lf 136353804877976) (lf 136353804877976)) (lf 140204578824415)) (node (node (lf 2080563219) (lf 1144046256949018648) (lf 2080563219) (lf 2080563219)) (node (lf 417827) (lf 9395814412) (lf 417827) (lf 417827)) (lf 70925010313297) (lf 3162395)) (node (node (lf 88521223348365) (lf 9298167905236374257692) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362444829) (lf 738671707447132180) (lf 4362444829) (lf 4362444829)) (lf 1639378441399468076) (lf 3178845)) (node (node (lf 29140078370853) (lf 12013142042) (lf 29140078370853) (lf 29140078370853)) (node (lf 1794255) (lf 120957017227296) (lf 1794255) (lf 1794255)) (lf 16712114405) (lf 1966275))) (node (node (node (lf 112160656171140) (lf 105563585773596) (lf 112160656171140) (lf 112160656171140)) (node (lf 130303739076749) (lf 9127460872) (lf 130303739076749) (lf 130303739076749)) (node (lf 68725987057749) (lf 130856648556636) (lf 68725987057749) (lf 68725987057749)) (lf 70926889394241)) (node (node (lf 31338296188949) (lf 6862963500321660567580) (lf 31338296188949) (lf 31338296188949)) (node (lf 93696104730989123072213014) (lf 130851279847436) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 17248821409) (lf 3326245)) (node (node (lf 17044242358287) (lf 6862999530218191224862) (lf 17044242358287) (lf 17044242358287)) (node (lf 12953575583) (lf 9932767252) (lf 12953575583) (lf 12953575583)) (lf 13503584176538450182222) (lf 3457383)) (node (node (lf 125905692565637) (lf 1466438) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449731143) (lf 1071946878650204196) (lf 7449731143) (lf 7449731143)) (lf 2023639) (lf 878296496611885096)))) (node (node (node (node (lf 1597573) (lf 1135014320561684532) (lf 1597573) (lf 1597573)) (node (lf 26940786647049) (lf 129750358917200) (lf 26940786647049) (lf 26940786647049)) (node (lf 6241820693) (lf 1071953475720052784) (lf 6241820693) (lf 6241820693)) (lf 16846119099)) (node (node (lf 14161207443) (lf 116559910174766) (lf 14161207443) (lf 14161207443)) (node (lf 16040452239) (lf 81373255860236) (lf 16040452239) (lf 16040452239)) (lf 9298167940976811278492) (lf 3162371)) (node (node (lf 6789122479188201341064) (lf 7084360458003596869660) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362543145) (lf 96766553096206) (lf 4362543145) (lf 4362543145)) (lf 1892455) (lf 3178813)) (node (node (lf 35736342749209) (lf 1117024664016584800) (lf 35736342749209) (lf 35736342749209)) (node (lf 141300197695649) (lf 130849266253850) (lf 141300197695649) (lf 141300197695649)) (lf 132507124990128) (lf 3449251))) (node (node (node (lf 1006706695) (lf 1035944475614822484) (lf 1006706695) (lf 1006706695)) (node (lf 11745468579) (lf 8781289765007005958152) (lf 11745468579) (lf 11745468579)) (node (lf 1108007568553951382) (lf 1153042459476590662) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1153060609606975708)) (node (node (lf 99516071190661) (lf 138553766936676) (lf 99516071190661) (lf 99516071190661)) (node (lf 132504104607919) (lf 8117306059743079727116) (lf 132504104607919) (lf 132504104607919)) (lf 8265145767599913156766) (lf 3293455)) (node (node (lf 51129237069837) (lf 9298023790048298139676) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228341787) (lf 120955809267726) (lf 4228341787) (lf 4228341787)) (lf 16040943843) (lf 3260747)) (node (node (lf 1008911880453079196) (lf 76973800554508) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 5436399625) (lf 999887084515278880) (lf 5436399625) (lf 5436399625)) (lf 2056371) (lf 13087522846))) (node (node (node (lf 756688309476966532) (lf 1117019164512288870) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7315234853) (lf 792708306576998408) (lf 7315234853) (lf 7315234853)) (node (lf 6376104027) (lf 14898937936) (lf 6376104027) (lf 6376104027)) (lf 9445881521099733975230)) (node (node (lf 10268893319) (lf 6862900449926877265948) (lf 10268893319) (lf 10268893319)) (node (lf 1466515) (lf 990868890010124300) (lf 1466515) (lf 1466515)) (lf 12986944728738600452128) (lf 3326235)) (node (node (lf 87971467526284) (lf 9298185919634883772444) (lf 87971467526284) (lf 87971467526284)) (node (lf 11658630516849915559964) (lf 792714902975676436) (lf 11658630516849915559964) (lf 11658630516849915559964)) (lf 139104396091565) (lf 3342685)) (node (node (lf 10773132750418941878306) (lf 98417028759584) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1925339) (lf 129753110380576) (lf 1925339) (lf 1925339)) (lf 16980549845) (lf 878287699444989976))) (node (node (node (lf 1171471) (lf 16107405340) (lf 1171471) (lf 1171471)) (node (lf 61026184060967) (lf 120955406614536) (lf 61026184060967) (lf 61026184060967)) (lf 12839492374438441861148) (lf 141304359002353)) (node (node (lf 10330428900450345598984) (lf 8264916049926136627228) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1515671) (lf 81373390077966) (lf 1515671) (lf 1515671)) (lf 15504023779) (lf 3522857)) (node (node (lf 52228882882575) (lf 1080987066475216926) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114325179) (lf 120956211920916) (lf 17114325179) (lf 17114325179)) (lf 140203907735783) (lf 3260781)) (node (node (lf 8412526037914533249156) (lf 129754385449030) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7449731087) (lf 11006509092) (lf 7449731087) (lf 7449731087)) (lf 1693423836756623416) (lf 1026927928699289640)))) (node (node (node (node (lf 1335443) (lf 954870336271843392) (lf 1335443) (lf 1335443)) (node (lf 10920724719606218145800) (lf 135805658841168) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14295916693) (lf 130853695766576) (lf 14295916693) (lf 14295916693)) (lf 70926889492573)) (node (node (lf 46731190542357) (lf 16107651130) (lf 46731190542357) (lf 46731190542357)) (node (lf 1450033) (lf 76971182866444) (lf 1450033) (lf 1450033)) (lf 69825498701911) (lf 3383707)) (node (node (lf 85232590957989897477251082) (lf 7084387479601361141788) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8120639513) (lf 999877188910628878) (lf 8120639513) (lf 8120639513)) (lf 135255434215590) (lf 3326269)) (node (node (lf 53330676293657) (lf 1144052859924365436) (lf 53330676293657) (lf 53330676293657)) (node (lf 1153027620231119008) (lf 655386) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 974965) (lf 3187075))) (node (node (node (lf 4764852231) (lf 1026938375871692886) (lf 4764852231) (lf 4764852231)) (node (lf 128654538801314) (lf 8781316786604770230280) (lf 128654538801314) (lf 128654538801314)) (node (lf 16711868569) (lf 1153043558988234822) (lf 16711868569) (lf 16711868569)) (lf 2089087)) (node (node (lf 7822122132367603810436) (lf 138555109113976) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132504104607913) (lf 792710504929165324) (lf 132504104607913) (lf 132504104607913)) (lf 9371950412022486253726) (lf 3227925)) (node (node (lf 51129505521685) (lf 1080980469271134236) (lf 51129505521685) (lf 51129505521685)) (node (lf 4362559541) (lf 81369229377556) (lf 4362559541) (lf 4362559541)) (lf 2056427) (lf 3211601)) (node (node (lf 2617548835) (lf 78073312100366) (lf 2617548835) (lf 2617548835)) (node (lf 647179) (lf 1153009474127577120) (lf 647179) (lf 647179)) (lf 8389599349) (lf 13087752250))) (node (node (node (lf 122891) (lf 139654084452478) (lf 122891) (lf 122891)) (node (lf 11879686285) (lf 990866690986786824) (lf 11879686285) (lf 11879686285)) (node (lf 6107586587) (lf 15838576720) (lf 6107586587) (lf 6107586587)) (lf 70927023841401)) (node (node (lf 10671546503) (lf 8412426952121298173980) (lf 10671546503) (lf 10671546503)) (node (lf 101716973625493) (lf 1071933684510752780) (lf 101716973625493) (lf 101716973625493)) (lf 141302345490653) (lf 3244321)) (node (node (lf 990879889489035404) (lf 1144046257217454108) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1564735) (lf 81369229738004) (lf 1564735) (lf 1564735)) (lf 9298240007368016167084) (lf 3318163)) (node (node (lf 95119098552483) (lf 16577200160) (lf 95119098552483) (lf 95119098552483)) (node (lf 15906480269) (lf 8191147092427720228900) (lf 15906480269) (lf 15906480269)) (lf 16443416757) (lf 131954482806808))) (node (node (node (lf 81605370723245044522893318) (lf 94568603549726) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11142328850567594819598) (lf 6051171644292049518604) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 139103053766869) (lf 141304224751857)) (node (node (lf 88520954929289) (lf 9297933718055750565916) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466519) (lf 9529671694) (lf 1466519) (lf 1466519)) (lf 1876069) (lf 3244337)) (node (node (lf 105014166282383) (lf 1080989266169593896) (lf 105014166282383) (lf 105014166282383)) (node (lf 1581121) (lf 990879885126008858) (lf 1581121) (lf 1581121)) (lf 140203773452463) (lf 3211631)) (node (node (lf 6912548903) (lf 140749501890630) (lf 6912548903) (lf 6912548903)) (node (lf 130856783569038) (lf 8191345250811324891172) (lf 130856783569038) (lf 130856783569038)) (lf 2056315) (lf 878300894926897196))))) (node (node (node (node (node (lf 155655) (lf 1116999921649516590) (lf 155655) (lf 155655)) (node (lf 15503515811) (lf 122057803939920) (lf 15503515811) (lf 15503515811)) (node (lf 14295916691) (lf 999895880608301104) (lf 14295916691) (lf 14295916691)) (lf 17114833147)) (node (node (lf 927837191354310790) (lf 116559507521576) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 97318524477583) (lf 78074720927756) (lf 97318524477583) (lf 97318524477583)) (lf 123709890863261) (lf 141303956250817)) (node (node (lf 10805780629) (lf 8264925057125391384604) (lf 10805780629) (lf 10805780629)) (node (lf 2023591) (lf 738668409583337486) (lf 2023591) (lf 2023591)) (lf 130307497681061) (lf 3359031)) (node (node (lf 855771900802154638) (lf 1080969475765305396) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8657575985) (lf 1071946878649925658) (lf 8657575985) (lf 8657575985)) (lf 9372026984762097385646) (lf 3359091))) (node (node (node (lf 10000343173) (lf 131954483134528) (lf 10000343173) (lf 10000343173)) (node (lf 97318121808009) (lf 14899634270) (lf 97318121808009) (lf 97318121808009)) (node (lf 134705007206549) (lf 129749620490310) (lf 134705007206549) (lf 134705007206549)) (lf 139105067180253)) (node (node (lf 10182981059645553156114) (lf 136352327729216) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1369121227842879528) (lf 720652910891106316) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 69825364418591) (lf 3244301)) (node (node (lf 18143888236557) (lf 9150422815860589019164) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526441) (lf 990869989521752078) (lf 12953526441) (lf 12953526441)) (lf 8255283307) (lf 3227973)) (node (node (lf 10625756967207516209176) (lf 12013600776) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1859779) (lf 1153042459476590618) (lf 1859779) (lf 1859779)) (lf 2007251) (lf 3441023))) (node (node (node (lf 11208351879) (lf 1135030264486920288) (lf 11208351879) (lf 11208351879)) (node (lf 3288703013) (lf 720650711867850760) (lf 3288703013) (lf 3288703013)) (node (lf 136354475983060) (lf 1153051255569743942) (lf 136354475983060) (lf 136354475983060)) (lf 141304358985951)) (node (node (lf 2080579607) (lf 7084252369413516525592) (lf 2080579607) (lf 2080579607)) (node (lf 1080969475564863656) (lf 76971183226892) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 70925010329681) (lf 3473689)) (node (node (lf 51129237020685) (lf 8412724189696705167388) (lf 51129237020685) (lf 51129237020685)) (node (lf 8389091357) (lf 8117288049742616723476) (lf 8389091357) (lf 8389091357)) (lf 1639370194860933164) (lf 3359063)) (node (node (lf 1859747) (lf 12013649934) (lf 1859747) (lf 1859747)) (node (lf 1794253) (lf 1071944679627030560) (lf 1794253) (lf 1794253)) (lf 7852564565) (lf 15302418532))) (node (node (node (lf 1206988891270258698) (lf 86871887822876) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 97318390243469) (lf 1152996279988043784) (lf 97318390243469) (lf 97318390243469)) (node (lf 14967070931) (lf 1153052355081388112) (lf 14967070931) (lf 14967070931)) (lf 70927023611969)) (node (node (lf 18143619768341) (lf 8264898035527627112476) (lf 18143619768341) (lf 18143619768341)) (node (lf 1098979476296319124) (lf 9445723834631716569100) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 17248821469) (lf 3195173)) (node (node (lf 18144022421519) (lf 6641602572536254922782) (lf 18144022421519) (lf 18144022421519)) (node (lf 8523341855) (lf 1153002877057810452) (lf 8523341855) (lf 8523341855)) (lf 1957999) (lf 3539297)) (node (node (lf 125905692598437) (lf 5369282611) (lf 125905692598437) (lf 125905692598437)) (node (lf 7449747535) (lf 999889283538534436) (lf 7449747535) (lf 7449747535)) (lf 2040055) (lf 1116999920441557020)))) (node (node (node (node (lf 1106053) (lf 1008913530995081268) (lf 1106053) (lf 1106053)) (node (lf 26940786663461) (lf 2023504) (lf 26940786663461) (lf 26940786663461)) (node (lf 6241820755) (lf 999895880608383024) (lf 6241820755) (lf 6241820755)) (lf 17114816747)) (node (node (lf 1812127763) (lf 125355869110316) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 666609715362562060) (lf 16040452263) (lf 16040452263)) (lf 9298167940976811344076) (lf 9482770506746634698944)) (node (node (lf 10805780617) (lf 9297942725255005323292) (lf 10805780617) (lf 10805780617)) (node (lf 3825639465) (lf 792711605111881742) (lf 3825639465) (lf 3825639465)) (lf 134155788370084) (lf 3506487)) (node (node (lf 8191210140627843072142) (lf 1117024661869101120) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 141300197744817) (lf 122052099489818) (lf 141300197744817) (lf 141300197744817)) (lf 141303419363505) (lf 3375481))) (node (node (node (lf 11074183301) (lf 963886881576763476) (lf 11074183301) (lf 11074183301)) (node (lf 792726454291169416) (lf 630578719991365640) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12618104419007622332438) (lf 14764703814) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 139104664527069)) (node (node (lf 117110136283283) (lf 16107962464) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751783085) (lf 8781370831999322030092) (lf 106114751783085) (lf 106114751783085)) (lf 140202699612319) (lf 3162383)) (node (node (lf 1946378261) (lf 7896071240443822080028) (lf 1946378261) (lf 1946378261)) (node (lf 16711622825) (lf 1071934784022380558) (lf 16711622825) (lf 16711622825)) (lf 15906726115) (lf 3162439)) (node (node (lf 123708011454617) (lf 806232303625043980) (lf 123708011454617) (lf 123708011454617)) (node (lf 12027736550504854511622) (lf 96767761055776) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 2023635) (lf 3309953))) (node (node (node (lf 756688309476966532) (lf 1135032463510175844) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7315267629) (lf 738665111048454152) (lf 7315267629) (lf 7315267629)) (node (lf 136354475983000) (lf 1062970465587003472) (lf 136354475983000) (lf 136354475983000)) (lf 140203773386943)) (node (node (lf 5838725143) (lf 6346391615862070296604) (lf 5838725143) (lf 5838725143)) (node (lf 1482931) (lf 1062926485121712140) (lf 1482931) (lf 1482931)) (lf 53332555735073) (lf 3195163)) (node (node (lf 121506840682645) (lf 9371954881531346681884) (lf 121506840682645) (lf 121506840682645)) (node (lf 8389140525) (lf 738671708118220820) (lf 8389140525) (lf 8389140525)) (lf 139104396091621) (lf 3195229)) (node (node (lf 55528357437477) (lf 16576544794) (lf 55528357437477) (lf 55528357437477)) (node (lf 1925327) (lf 9445723845626832846880) (lf 1925327) (lf 1925327)) (lf 16712114389) (lf 16644595832))) (node (node (node (lf 112161729912964) (lf 116558702215196) (lf 112161729912964) (lf 112161729912964)) (node (lf 1062946280693858444) (lf 1062924286098538504) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53332555767837) (lf 140752253354076) (lf 53332555767837) (lf 53332555767837)) (lf 70926620958785)) (node (node (lf 84626873552489231146975240) (lf 7084324429206577840156) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1515699) (lf 666610811921399822) (lf 1515699) (lf 1515699)) (lf 1153045214564941984) (lf 3375401)) (node (node (lf 52228882915351) (lf 7084360459103108497438) (lf 52228882915351) (lf 52228882915351)) (node (lf 17114341567) (lf 1062930883168305172) (lf 17114341567) (lf 17114341567)) (lf 13503516619794991923246) (lf 3178861)) (node (node (lf 6641602578041397330052) (lf 974918) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5302181903) (lf 1153011673150832676) (lf 5302181903) (lf 5302181903)) (lf 1693423836756623476) (lf 878300894658461736)))) (node (node (node (node (lf 1204359) (lf 1144021519816441908) (lf 1204359) (lf 1204359)) (node (lf 31339370061833) (lf 130849266335795) (lf 31339370061833) (lf 31339370061833)) (node (lf 7852433429) (lf 8707854091473201627184) (lf 7852433429) (lf 7852433429)) (lf 9372081034554964132026)) (node (node (lf 1220629) (lf 125356003328046) (lf 1220629) (lf 1220629)) (node (lf 131403384938639) (lf 720652908340920332) (lf 131403384938639) (lf 131403384938639)) (lf 9298154428528259072156) (lf 3195139)) (node (node (lf 32437673615379) (lf 7822230220953321111580) (lf 32437673615379) (lf 32437673615379)) (node (lf 8120705081) (lf 8781442890692871716878) (lf 8120705081) (lf 8120705081)) (lf 61029808136231) (lf 3195197)) (node (node (lf 53328528793625) (lf 1144046261780856928) (lf 53328528793625) (lf 53328528793625)) (node (lf 141300197630113) (lf 140746078863386) (lf 141300197630113) (lf 141300197630113)) (lf 1153054011731837104) (lf 3473785))) (node (node (node (lf 4764803079) (lf 131955624009812) (lf 4764803079) (lf 4764803079)) (node (lf 12550791341) (lf 666607516339306504) (lf 12550791341) (lf 12550791341)) (node (lf 16711868629) (lf 14898937926) (lf 16711868629) (lf 16711868629)) (lf 1153060609606910172)) (node (node (lf 117110136316053) (lf 16644964472) (lf 117110136316053) (lf 117110136316053)) (node (lf 106114751766697) (lf 8191093036038052151308) (lf 106114751766697) (lf 106114751766697)) (lf 9371954918371161194654) (lf 3326223)) (node (node (lf 6241361947) (lf 9371810766343270563868) (lf 6241361947) (lf 6241361947)) (node (lf 8254873627) (lf 122055320911886) (lf 8254873627) (lf 8254873627)) (lf 16846282987) (lf 3293515)) (node (node (lf 1008911880453079192) (lf 135799081926668) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 663561) (lf 10737991712) (lf 663561) (lf 663561)) (lf 1859763) (lf 13087637548))) (node (node (node (lf 92369178402950) (lf 1135033563021803622) (lf 92369178402950) (lf 92369178402950)) (node (lf 59926403915789) (lf 96766150443016) (lf 59926403915789) (lf 59926403915789)) (node (lf 6241869851) (lf 1062971565098647632) (lf 6241869851) (lf 6241869851)) (lf 9445881518900173848766)) (node (node (lf 14429659287) (lf 7084261378811794538524) (lf 14429659287) (lf 14429659287)) (node (lf 1482805) (lf 999876089399083020) (lf 1482805) (lf 1482805)) (lf 12987084341976450695200) (lf 3440927)) (node (node (lf 120957017759892) (lf 9371972895929856196636) (lf 120957017759892) (lf 120957017759892)) (node (lf 11658900736126495326236) (lf 792714903646765076) (lf 11658900736126495326236) (lf 11658900736126495326236)) (lf 132507057627309) (lf 3162463)) (node (node (lf 10773348923201055662114) (lf 87968916832288) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1053962173398220994) (lf 130852622024736) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 16980549813) (lf 878300893584719896))) (node (node (node (lf 9961593097067773902854) (lf 136349911810076) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 34637904994319) (lf 122054918258696) (lf 34637904994319) (lf 34637904994319)) (lf 12839492372788973043740) (lf 141304359002305)) (node (node (lf 10330428900450345582600) (lf 8412490002516081475612) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 2023609) (lf 8781316789903305113614) (lf 2023609) (lf 2023609)) (lf 15772459235) (lf 3440943)) (node (node (lf 86441664369572614550765582) (lf 9298167906335885885470) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819226783) (lf 122055723565076) (lf 12819226783) (lf 12819226783)) (lf 132507192058031) (lf 3309933)) (node (node (lf 8412526040113556504708) (lf 129750358917190) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16040845519) (lf 1062939679261327396) (lf 16040845519) (lf 16040845519)) (lf 17249018101) (lf 131954482937896)))) (node (node (node (node (lf 1597587) (lf 963877535526600768) (lf 1597587) (lf 1597587)) (node (lf 97318121824421) (lf 140746078945331) (lf 97318121824421) (lf 97318121824421)) (node (lf 121510330785941) (lf 140749300564016) (lf 121510330785941) (lf 121510330785941)) (lf 8658067565)) (node (node (lf 46732801155093) (lf 116561118134336) (lf 46732801155093) (lf 46732801155093)) (node (lf 26941189365801) (lf 990868890009681932) (lf 26941189365801) (lf 26941189365801)) (lf 53332690001951) (lf 3211529)) (node (node (lf 85232590957988797898440714) (lf 7822257242551085383708) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953526453) (lf 9530032142) (lf 12953526453) (lf 12953526453)) (lf 1108016365720846502) (lf 3350935)) (node (node (lf 10625612834976808796184) (lf 98415418064904) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1153027620231053472) (lf 129749620490266) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 111830139851395718072385586) (lf 3219847))) (node (node (node (lf 9597689991) (lf 131955758227542) (lf 9597689991) (lf 9597689991)) (node (lf 128655344124076) (lf 74771488522248) (lf 128655344124076) (lf 128655344124076)) (node (lf 16711950549) (lf 15838576710) (lf 16711950549) (lf 16711950549)) (lf 70927023726687)) (node (node (lf 7822230220957885309074) (lf 139654620758136) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 864788446912544936) (lf 792710505600253964) (lf 864788446912544936) (lf 864788446912544936)) (lf 1843297) (lf 3326229)) (node (node (lf 2214830093) (lf 9150539909450900865052) (lf 2214830093) (lf 2214830093)) (node (lf 8389140539) (lf 999880487445151764) (lf 8389140539) (lf 8389140539)) (lf 1941613) (lf 3260753)) (node (node (lf 6644080675) (lf 78070694699022) (lf 6644080675) (lf 6644080675)) (node (lf 876635) (lf 990879885126402080) (lf 876635) (lf 876635)) (lf 8121131109) (lf 13087801408))) (node (node (node (lf 221195) (lf 1144050657881211000) (lf 221195) (lf 221195)) (node (lf 15906250925) (lf 999873890375745544) (lf 15906250925) (lf 15906250925)) (node (lf 8255135771) (lf 15972810832) (lf 8255135771) (lf 8255135771)) (lf 70927023841377)) (node (node (lf 14429708439) (lf 9150296715071022415900) (lf 14429708439) (lf 14429708439)) (node (lf 134702591025317) (lf 1152998479011381260) (lf 134702591025317) (lf 134702591025317)) (lf 123710025212065) (lf 3277089)) (node (node (lf 1302559) (lf 9298275991627431346204) (lf 1302559) (lf 1302559)) (node (lf 8523358271) (lf 999880487445512212) (lf 8523358271) (lf 8523358271)) (lf 8855504637150434525356) (lf 3342687)) (node (node (lf 125905424130211) (lf 98417297113124) (lf 125905424130211) (lf 125905424130211)) (node (lf 129757137707148) (lf 8707655926492527198244) (lf 129757137707148) (lf 129757137707148)) (lf 991351) (lf 878300893853155356))) (node (node (node (lf 95668115988614) (lf 98966650126366) (lf 95668115988614) (lf 95668115988614)) (node (lf 11879702695) (lf 6493893502061884063756) (lf 11879702695) (lf 11879702695)) (lf 121510733455517) (lf 141304224751809)) (node (node (lf 10805780631) (lf 9371720694350722990108) (lf 10805780631) (lf 10805780631)) (node (lf 1564839) (lf 720654010402734094) (lf 1564839) (lf 1564839)) (lf 7315693667) (lf 3309873)) (node (node (lf 122606352326799) (lf 1080959579623637036) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362592305) (lf 10737680410) (lf 4362592305) (lf 4362592305)) (lf 9372026984762366017742) (lf 3285391)) (node (node (lf 6912598055) (lf 140754065293382) (lf 6912598055) (lf 6912598055)) (node (lf 6510223439) (lf 122056797306916) (lf 6510223439) (lf 6510223439)) (lf 8523849851) (lf 878307491996762156))))) (node (node (node (node (node (lf 286727) (lf 1135014320159031342) (lf 286727) (lf 286727)) (node (lf 11745419399) (lf 655411) (lf 11745419399) (lf 11745419399)) (node (lf 14430134419) (lf 11811733552) (lf 14430134419) (lf 14430134419)) (lf 16980599019)) (node (node (lf 1204243) (lf 125355600674856) (lf 1204243) (lf 1204243)) (node (lf 105015240155279) (lf 8781289767206029213708) (lf 105015240155279) (lf 105015240155279)) (lf 139103322218653) (lf 141303419248833)) (node (node (lf 101715094446217) (lf 8412499009715336232988) (lf 101715094446217) (lf 101715094446217)) (node (lf 2023575) (lf 8117306060842591354894) (lf 2023575) (lf 2023575)) (lf 134706081079461) (lf 3408183)) (node (node (lf 999887088878010510) (lf 1080969476167958586) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 8657575969) (lf 96762392346650) (lf 8657575969) (lf 8657575969)) (lf 9372022478413690945710) (lf 3391859))) (node (node (node (lf 11074084997) (lf 1116999922857476160) (lf 11074084997) (lf 11074084997)) (node (lf 101716168319113) (lf 16577708126) (lf 101716168319113) (lf 101716168319113)) (node (lf 1098999269653364884) (lf 130849266335814) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 141304224719085)) (node (node (lf 10182981059645553180693) (lf 138551351017536) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 1369129474381430828) (lf 720652911562194956) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 105785658228184424664121374) (lf 3260685)) (node (node (lf 2214830107) (lf 9297996768450533867548) (lf 2214830107) (lf 2214830107)) (node (lf 12953526425) (lf 999877188910710798) (lf 12953526425) (lf 12953526425)) (lf 7449960547) (lf 3260741)) (node (node (lf 106113677910169) (lf 16577003528) (lf 106113677910169) (lf 106113677910169)) (node (lf 827477) (lf 14898937882) (lf 827477) (lf 827477)) (lf 2007219) (lf 3506559))) (node (node (node (lf 1122313) (lf 1144037463741677664) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 720650712538939400) (lf 26941055082509) (lf 26941055082509)) (node (lf 123159665344664) (lf 1153052355081388102) (lf 123159665344664) (lf 123159665344664)) (lf 141304358887647)) (node (node (lf 1677910023) (lf 1080949682676662296) (lf 1677910023) (lf 1677910023)) (node (lf 434227) (lf 990868890010042380) (lf 434227) (lf 434227)) (lf 53332689952801) (lf 3490073)) (node (node (lf 6241361941) (lf 1080987066340999196) (lf 6241361941) (lf 6241361941)) (node (lf 4362510365) (lf 87970862596116) (lf 4362510365) (lf 4362510365)) (lf 1639378441399517228) (lf 3424599)) (node (node (lf 1351717) (lf 12013699092) (lf 1351717) (lf 1351717)) (node (lf 1925325) (lf 1153009474127659040) (lf 1925325) (lf 1925325)) (lf 7852433461) (lf 15436636262))) (node (node (node (lf 1206988891270258698) (lf 94568469331996) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 130304007577765) (lf 990866690986868744) (lf 130304007577765) (lf 130304007577765)) (node (lf 16846151899) (lf 8781650099156684619868) (lf 16846151899) (lf 16846151899)) (lf 70926889590881)) (node (node (lf 18143619768329) (lf 8412471988117571960860) (lf 18143619768329) (lf 18143619768329)) (node (lf 1098977826827436180) (lf 122055186694156) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 15101304993) (lf 3227941)) (node (node (lf 34636831121423) (lf 7084324430306089467934) (lf 34636831121423) (lf 34636831121423)) (node (lf 12953575611) (lf 990873288056635412) (lf 12953575611) (lf 12953575611)) (lf 69826438324271) (lf 3408231)) (node (node (lf 125906229469349) (lf 16576544838) (lf 125906229469349) (lf 125906229469349)) (node (lf 5436465167) (lf 11006427172) (lf 5436465167) (lf 5436465167)) (lf 2089207) (lf 1144021518205829148)))) (node (node (node (node (lf 1204357) (lf 1026927929504596020) (lf 1204357) (lf 1204357)) (node (lf 26940786663433) (lf 129749620490291) (lf 26940786663433) (lf 26940786663433)) (node (lf 5704933397) (lf 11811815472) (lf 5704933397) (lf 5704933397)) (lf 17114816731)) (node (node (lf 10134659219) (lf 16107536428) (lf 10134659219) (lf 10134659219)) (node (lf 12819226767) (lf 666609716033650700) (lf 12819226767) (lf 12819226767)) (lf 8265136760400524181660) (lf 9482770504547611443392)) (node (node (lf 12416458905) (lf 9371729701549977747484) (lf 12416458905) (lf 12416458905)) (node (lf 3825639449) (lf 8117360104038119899150) (lf 3825639449) (lf 3825639449)) (lf 1099008066820260004) (lf 3359035)) (node (node (lf 999903581552427150) (lf 1135039060378615872) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 141300197744801) (lf 573466) (lf 141300197744801) (lf 141300197744801)) (lf 141303419347121) (lf 3408249))) (node (node (node (lf 738671712145571973) (lf 1008922877850550356) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 828759099802173576) (lf 639585915622244360) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14967038163) (lf 1062970465587003462) (lf 14967038163) (lf 14967038163)) (lf 9445872513900345131228)) (node (node (lf 99516339658901) (lf 138553498501216) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751783081) (lf 738667309400621068) (lf 106114751783081) (lf 106114751783081)) (lf 140202699579551) (lf 3211535)) (node (node (lf 51129237069845) (lf 1080969474154692636) (lf 51129237069845) (lf 51129237069845)) (node (lf 16711622809) (lf 1152999578523009038) (lf 16711622809) (lf 16711622809)) (lf 16846266603) (lf 3162443)) (node (node (lf 1008894837821505688) (lf 98415686500364) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 663623) (lf 87966299504672) (lf 663623) (lf 663623)) (lf 2056419) (lf 13087473688))) (node (node (node (lf 83572078723204) (lf 1144039662764933220) (lf 83572078723204) (lf 83572078723204)) (node (lf 59926672416781) (lf 90169080578056) (lf 59926672416781) (lf 59926672416781)) (node (lf 136354475966616) (lf 1071977664975962192) (lf 136354475966616) (lf 136354475966616)) (lf 9445881521099734106334)) (node (node (lf 10268893331) (lf 6420178592157042720796) (lf 10268893331) (lf 10268893331)) (node (lf 1532083) (lf 1071933684510670860) (lf 1532083) (lf 1532083)) (lf 70925010313249) (lf 3244315)) (node (node (lf 121506840682637) (lf 1080989265364287516) (lf 121506840682637) (lf 121506840682637)) (node (lf 8389140509) (lf 8191093040436098662420) (lf 8389140509) (lf 8389140509)) (lf 132507057823949) (lf 3277149)) (node (node (lf 55528894308389) (lf 1466394) (lf 55528894308389) (lf 55528894308389)) (node (lf 1794243) (lf 122056528871456) (lf 1794243) (lf 1794243)) (lf 16712114357) (lf 16913031292))) (node (node (node (lf 112161730035853) (lf 123155772080156) (lf 112161730035853) (lf 112161730035853)) (node (lf 1433647) (lf 1071931485487497224) (lf 1433647) (lf 1433647)) (node (lf 12839366271999406669852) (lf 130856782774366) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 14167680482238421270592)) (node (node (lf 10330320810210796666888) (lf 7822194192156302082076) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1564857) (lf 666610814874189838) (lf 1564857) (lf 1564857)) (lf 6913040483) (lf 3457321)) (node (node (lf 34636696870927) (lf 9297969747952281223198) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819325103) (lf 1071938082557263892) (lf 12819325103) (lf 12819325103)) (lf 13503584176538449985582) (lf 3195245)) (node (node (lf 8412526040113757855906) (lf 2023494) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7449862223) (lf 990882084149657636) (lf 7449862223) (lf 7449862223)) (lf 13872528070710259515448) (lf 878307491728326696)))) (node (node (node (node (lf 1335431) (lf 878307492936286266) (lf 1335431) (lf 1335431)) (node (lf 10920724719606218145828) (lf 130853897093200) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 12544308438262509879316) (lf 122057602613296) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2072701)) (node (node (lf 46732801122323) (lf 16107552814) (lf 46732801122323) (lf 46732801122323)) (node (lf 131404458745999) (lf 792710503452590092) (lf 131404458745999) (lf 131404458745999)) (lf 9298167940976408625308) (lf 3227907)) (node (node (lf 85231410240267290920763402) (lf 8264952078723155656732) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3825541145) (lf 78070694854670) (lf 3825541145) (lf 3825541145)) (lf 13208400242012121219110) (lf 3277117)) (node (node (lf 53330676293663) (lf 1135043461646352504) (lf 53330676293663) (lf 53330676293663)) (node (lf 869299194036617376) (lf 120952453726234) (lf 869299194036617376) (lf 869299194036617376)) (lf 140753663541424) (lf 3506553))) (node (node (node (lf 1543626759) (lf 1135023667417153620) (lf 1543626759) (lf 1543626759)) (node (lf 12550774947) (lf 666607517010395144) (lf 12550774947) (lf 12550774947)) (node (lf 16711950551) (lf 1062971565098647622) (lf 16711950551) (lf 16711950551)) (lf 1139548161054703836)) (node (node (lf 117110136348821) (lf 16913399932) (lf 117110136348821) (lf 117110136348821)) (node (lf 132503030833321) (lf 8707601870102859120652) (lf 132503030833321) (lf 132503030833321)) (lf 9371954918371161129118) (lf 3178773)) (node (node (lf 18143888187405) (lf 8265096193911231774748) (lf 18143888187405) (lf 18143888187405)) (node (lf 11585104751532957909018) (lf 8781650056275731136526) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1958123) (lf 3342667)) (node (node (lf 1008911880453062808) (lf 16577036300) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 745551) (lf 1062937480237989920) (lf 745551) (lf 745551)) (lf 9224480056518695862450) (lf 13087653934))) (node (node (node (lf 92369178402948) (lf 136355549569144) (lf 92369178402948) (lf 92369178402948)) (node (lf 7315234829) (lf 8781442887394336833544) (lf 7315234829) (lf 7315234829)) (node (lf 8255168603) (lf 1071978764487606352) (lf 8255168603) (lf 8255168603)) (lf 9408965512754617893054)) (node (node (lf 10671546515) (lf 7895918118056491204636) (lf 10671546515) (lf 10671546515)) (node (lf 3557072917) (lf 9395896332) (lf 3557072917) (lf 3557072917)) (lf 12987084341976450596896) (lf 3178785)) (node (node (lf 120957017759884) (lf 1117024659453181980) (lf 120957017759884) (lf 120957017759884)) (node (lf 11658900732827557789724) (lf 8191147083631627206676) (lf 11658900732827557789724) (lf 11658900732827557789724)) (lf 130307497500845) (lf 3211615)) (node (node (lf 10773348927599370608674) (lf 1112511164489383968) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 15906611405) (lf 792723699068698660) (lf 15906611405) (lf 15906611405)) (lf 16443547861) (lf 954870333587488792))) (node (node (node (lf 9961593105863866925062) (lf 138548935098396) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 61027123601455) (lf 129751499767816) (lf 61027123601455) (lf 61027123601455)) (lf 12839492374438441811996) (lf 141304358969537)) (node (node (lf 88520954929301) (lf 1080958479038251036) (lf 88520954929301) (lf 88520954929301)) (node (lf 1564851) (lf 78070023405582) (lf 1564851) (lf 1564851)) (lf 15504007331) (lf 3178801)) (node (node (lf 88521357582479) (lf 9371954882630858309662) (lf 88521357582479) (lf 88521357582479)) (node (lf 17114325167) (lf 87965628104730) (lf 17114325167) (lf 17114325167)) (lf 140203907735727) (lf 3342701)) (node (node (lf 8412526040113757855876) (lf 130853897093190) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14966972559) (lf 1071946878650286116) (lf 14966972559) (lf 14966972559)) (lf 17249018041) (lf 1116999921246863400)))) (node (node (node (node (lf 1597603) (lf 1008913531800387648) (lf 1597603) (lf 1597603)) (node (lf 92919941079177) (lf 140749501890640) (lf 92919941079177) (lf 92919941079177)) (node (lf 16443482325) (lf 120952453726278) (lf 16443482325) (lf 16443482325)) (lf 8658067549)) (node (node (lf 46732801187861) (lf 123158187999296) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737416622125) (lf 9395453964) (lf 35737416622125) (lf 35737416622125)) (lf 69825498701855) (lf 3227913)) (node (node (lf 85232590957989897410068490) (lf 8264979100320919928860) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416622761) (lf 1062927584633339918) (lf 12416622761) (lf 12416622761)) (lf 1925227) (lf 3547567)) (node (node (lf 10625756950164884652056) (lf 135798813409288) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9445602264933327044768) (lf 130849266335770) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 2023669) (lf 3416479))) (node (node (node (lf 10134560903) (lf 1026943873429831776) (lf 10134560903) (lf 10134560903)) (node (lf 128655344107682) (lf 74772159610888) (lf 128655344107682) (lf 128655344107682)) (node (lf 15101239449) (lf 15972810822) (lf 15101239449) (lf 15101239449)) (lf 115457138711704186634616894)) (node (node (lf 7822230218758660702340) (lf 139654889193596) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1080961229026328744) (lf 8191147079233580695564) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 53332690051153) (lf 3375385)) (node (node (lf 51129505521677) (lf 9298113862040845713436) (lf 51129505521677) (lf 51129505521677)) (node (lf 3959857197) (lf 9932324884) (lf 3959857197) (lf 3959857197)) (lf 68726792478821) (lf 3293521)) (node (node (lf 11208532131) (lf 98415820800014) (lf 11208532131) (lf 11208532131)) (node (lf 1486246157188972554) (lf 999887084515360800) (lf 1486246157188972554) (lf 1486246157188972554)) (lf 8121131093) (lf 14228676692))) (node (node (node (lf 1155085) (lf 1144052856904466556) (lf 1155085) (lf 1155085)) (node (lf 11611185293) (lf 9127378952) (lf 11611185293) (lf 11611185293)) (node (lf 14967087323) (lf 17180917840) (lf 14967087323) (lf 14967087323)) (lf 70927023841345)) (node (node (lf 14429642887) (lf 9297870667660967264284) (lf 14429642887) (lf 14429642887)) (node (lf 134702322458773) (lf 120955675049996) (lf 134702322458773) (lf 134702322458773)) (lf 17248821471) (lf 3293473)) (node (node (lf 18144022454295) (lf 9372062967922403770396) (lf 18144022454295) (lf 18144022454295)) (node (lf 4228341807) (lf 9932685332) (lf 4228341807) (lf 4228341807)) (lf 9298240007368015970476) (lf 3440993)) (node (node (lf 125906229436579) (lf 98417297195044) (lf 125906229436579) (lf 125906229436579)) (node (lf 1695823) (lf 8781442902787499622436) (lf 1695823) (lf 1695823)) (lf 1040503) (lf 878307490923020316))) (node (node (node (lf 113260302033030) (lf 102265185058846) (lf 113260302033030) (lf 113260302033030)) (node (lf 12819243183) (lf 639588117598289932) (lf 12819243183) (lf 12819243183)) (lf 139103053766813) (lf 141304224686305)) (node (node (lf 10268893321) (lf 6862972507520915324956) (lf 10268893321) (lf 10268893321)) (node (lf 1564823) (lf 720654011073822734) (lf 1564823) (lf 1564823)) (lf 6778806309) (lf 3326257)) (node (node (lf 122608365609119) (lf 7084360466799689891884) (lf 122608365609119) (lf 122608365609119)) (node (lf 70922862583857) (lf 90164651393050) (lf 70922862583857) (lf 70922862583857)) (lf 9372026984762366017710) (lf 3309935)) (node (node (lf 11745435815) (lf 120952453726259) (lf 11745435815) (lf 11745435815)) (node (lf 184724396580942) (lf 8781650068370359042084) (lf 184724396580942) (lf 184724396580942)) (lf 8389615675) (lf 1026927928967725100))))) (node (node (node (node (node (lf 286739) (lf 878307492533633076) (lf 286739) (lf 286739)) (node (lf 15503581351) (lf 1466448) (lf 15503581351) (lf 15503581351)) (node (lf 8043744303020015894674) (lf 1071953475719970864) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16980599003)) (node (node (lf 1812111379) (lf 16107503656) (lf 1812111379) (lf 1812111379)) (node (lf 131403519221903) (lf 666609712409772044) (lf 131403519221903) (lf 131403519221903)) (lf 121510330736797) (lf 9482770506747171700960)) (node (node (lf 10268876937) (lf 1080959578549895196) (lf 10268876937) (lf 10268876937)) (node (lf 9076653869361316282518) (lf 8781388847497343172622) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 134156258156770) (lf 3424567)) (node (node (lf 999903581619609750) (lf 1080987068756918336) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 70922862469153) (lf 999895880608120858) (lf 70922862469153) (lf 70922862469153)) (lf 141303419363565) (lf 3506547))) (node (node (node (lf 10000375941) (lf 1135014321366990912) (lf 10000375941) (lf 10000375941)) (node (lf 101716705222793) (lf 16577822828) (lf 101716705222793) (lf 101716705222793)) (node (lf 1761367) (lf 140746078945350) (lf 1761367) (lf 1761367)) (lf 141304224719069)) (node (node (lf 99516071190675) (lf 139650862661696) (lf 99516071190675) (lf 99516071190675)) (node (lf 1369129474381414440) (lf 8117288045344570212364) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 140202833862871) (lf 3293453)) (node (node (lf 51129505521691) (lf 9371783744745506291740) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711688377) (lf 9530114062) (lf 16711688377) (lf 16711688377)) (lf 8255299691) (lf 3293509)) (node (node (lf 106113677893785) (lf 806222408020246540) (lf 106113677893785) (lf 106113677893785)) (node (lf 21744091220) (lf 738678305187987488) (lf 21744091220) (lf 21744091220)) (lf 2056439) (lf 3211649))) (node (node (node (lf 2751668233) (lf 1035953271707844708) (lf 2751668233) (lf 2751668233)) (node (lf 59926672416805) (lf 8781370829800298774536) (lf 59926672416805) (lf 59926672416805)) (node (lf 1117015867253227672) (lf 999920069864292432) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 141304358756543)) (node (node (lf 5838675991) (lf 1080989265095852056) (lf 5838675991) (lf 5838675991)) (node (lf 483379) (lf 999876089399001100) (lf 483379) (lf 483379)) (lf 70925010329633) (lf 3522841)) (node (node (lf 6241361933) (lf 9150593952646429409308) (lf 6241361933) (lf 6241361933)) (node (lf 8389140533) (lf 8707583860102396117012) (lf 8389140533) (lf 8389140533)) (lf 13429788191944845590572) (lf 3490135)) (node (node (lf 29139809902627) (lf 12013060122) (lf 29139809902627) (lf 29139809902627)) (node (lf 1695939) (lf 8191345248612301635616) (lf 1695939) (lf 1695939)) (lf 16980582645) (lf 1966091))) (node (node (node (lf 94568470126724) (lf 102265050841116) (lf 94568470126724) (lf 94568470126724)) (node (lf 130304007577741) (lf 999873890375827464) (lf 130304007577741) (lf 130304007577741)) (node (lf 1810525) (lf 9445732885811436437596) (lf 1810525) (lf 1810525)) (lf 70926889590849)) (node (node (lf 18143619751945) (lf 6641602571436743295004) (lf 18143619751945) (lf 18143619751945)) (node (lf 466967) (lf 8781650055176219508748) (lf 466967) (lf 466967)) (lf 141302345474209) (lf 3309861)) (node (node (lf 52229017165839) (lf 1080958479172468766) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953575599) (lf 999880487445594132) (lf 12953575599) (lf 12953575599)) (lf 69826438291503) (lf 3424615)) (node (node (lf 125906229502117) (lf 573491) (lf 125906229502117) (lf 125906229502117)) (node (lf 6375989319) (lf 1062939679261245476) (lf 6375989319) (lf 6375989319)) (lf 2023655) (lf 878307491057238046)))) (node (node (node (node (lf 1335429) (lf 131954483036212) (lf 1335429) (lf 1335429)) (node (lf 31339370061861) (lf 129754385449040) (lf 31339370061861) (lf 31339370061861)) (node (lf 7852499029) (lf 1062946276331094064) (lf 7852499029) (lf 7852499029)) (lf 17114816699)) (node (node (lf 14161191059) (lf 138550008840236) (lf 14161191059) (lf 14161191059)) (node (lf 16040583343) (lf 8117234002149041668108) (lf 16040583343) (lf 16040583343)) (lf 9298167940976811344028) (lf 9482761497348356702400)) (node (node (lf 12416393353) (lf 6862999529118679597084) (lf 12416393353) (lf 12416393353)) (node (lf 8120639541) (lf 8191147080333092323342) (lf 8120639541) (lf 8120639541)) (lf 134156258156708) (lf 3440955)) (node (node (lf 1318945) (lf 1144046259633373248) (lf 1318945) (lf 1318945)) (node (lf 106115288670369) (lf 129749620408346) (lf 106115288670369) (lf 106115288670369)) (lf 140753663541484) (lf 3424633))) (node (node (node (lf 1105927) (lf 1026937276360065108) (lf 1105927) (lf 1105927)) (node (lf 828759099802157192) (lf 639585919246123016) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14967038103) (lf 1071977664975962182) (lf 14967038103) (lf 14967038103)) (lf 1153060609606975724)) (node (node (lf 117108525703317) (lf 16107995236) (lf 117108525703317) (lf 117108525703317)) (node (lf 132503030849705) (lf 738667310071709708) (lf 132503030849705) (lf 132503030849705)) (lf 9371954918371161194702) (lf 3260687)) (node (node (lf 1946378253) (lf 9150449837458353291292) (lf 1946378253) (lf 1946378253)) (node (lf 1531963) (lf 8191345238716696985614) (lf 1531963) (lf 1531963)) (lf 1941739) (lf 3195211)) (node (node (lf 8265006124671624773784) (lf 98415686582284) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 581641) (lf 990879885126320160) (lf 581641) (lf 581641)) (lf 2056403) (lf 13087506460))) (node (node (node (lf 92368171745412) (lf 131956831969382) (lf 92368171745412) (lf 92368171745412)) (node (lf 3020201997) (lf 792708305905909768) (lf 3020201997) (lf 3020201997)) (node (lf 1794139) (lf 1153042459476590672) (lf 1794139) (lf 1794139)) (lf 9445881521099734106302)) (node (node (lf 10671562903) (lf 6641539521041959993372) (lf 10671562903) (lf 10671562903)) (node (lf 1466531) (lf 1152998479011299340) (lf 1466531) (lf 1466531)) (lf 70925010214945) (lf 3277083)) (node (node (lf 121506572181645) (lf 9150611967044938924060) (lf 121506572181645) (lf 121506572181645)) (node (lf 8388976669) (lf 8781388850795878055956) (lf 8388976669) (lf 8388976669)) (lf 132507057823917) (lf 3293533)) (node (node (lf 55528894341157) (lf 98417028677664) (lf 55528894341157) (lf 55528894341157)) (node (lf 1925315) (lf 9445732852826087604256) (lf 1925315) (lf 1925315)) (lf 16980549861) (lf 17047249022))) (node (node (node (lf 918828892453707908) (lf 125354795368476) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 26941189316623) (lf 1152996279988125704) (lf 26941189316623) (lf 26941189316623)) (node (lf 105181121531399715726983196) (lf 140752387571806) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 14167680482238152835136)) (node (node (lf 10330428896601853558792) (lf 7895981168451274506268) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1515687) (lf 666610815545278478) (lf 1515687) (lf 1515687)) (lf 7181492323) (lf 3506473)) (node (node (lf 52228882915343) (lf 8265006123018195828766) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325087) (lf 1153002877057892372) (lf 12819325087) (lf 12819325087)) (lf 13503584176538181550126) (lf 3244397)) (node (node (lf 8412490009117514285188) (lf 129749620408371) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6375989263) (lf 999889283538616356) (lf 6375989263) (lf 6375989263)) (lf 1693419988264583224) (lf 954870334661230632)))) (node (node (node (node (lf 1597575) (lf 1144021520219095098) (lf 1597575) (lf 1597575)) (node (lf 10920724715757726105608) (lf 130849870561360) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14832804051) (lf 8781650074967428808752) (lf 14832804051) (lf 14832804051)) (lf 8389615709)) (node (node (lf 29139004497941) (lf 16107601972) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781505959783715618958) (lf 76970511777804) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1826911) (lf 3514795)) (node (node (lf 85232590831888008332066826) (lf 9297969746852769595420) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120639529) (lf 990869989521670158) (lf 8120639529) (lf 8120639529)) (lf 13208400238163494748198) (lf 3309885)) (node (node (lf 53330676293661) (lf 1144050660901109880) (lf 53330676293661) (lf 53330676293661)) (node (lf 1153027620231119024) (lf 122052099571738) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 140753663525040) (lf 3539321))) (node (node (node (lf 2617368583) (lf 1144030866671910996) (lf 2617368583) (lf 2617368583)) (node (lf 102266259734690) (lf 81372987424776) (lf 102266259734690) (lf 102266259734690)) (node (lf 15101255833) (lf 1071978764487606342) (lf 15101255833) (lf 15101255833)) (lf 1153060609204256988)) (node (node (lf 6641530511650192507012) (lf 17047617662) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 132504104607917) (lf 8781388846397831544844) (lf 132504104607917) (lf 132504104607917)) (lf 9371954918370892693662) (lf 3195157)) (node (node (lf 2214830101) (lf 8412670146501176623132) (lf 2214830101) (lf 2214830101)) (node (lf 137451705688242) (lf 81368558288916) (lf 137451705688242) (lf 137451705688242)) (lf 1925347) (lf 3178833)) (node (node (lf 1335331) (lf 78070023610382) (lf 1335331) (lf 1335331)) (node (lf 876623) (lf 1071944679626948640) (lf 876623) (lf 876623)) (lf 2007157) (lf 13087703092))) (node (node (node (lf 106507) (lf 138554572824700) (lf 106507) (lf 106507)) (node (lf 11879686309) (lf 74772159971336) (lf 11879686309) (lf 11879686309)) (node (lf 6376087579) (lf 1153043558988234832) (lf 6376087579) (lf 6376087579)) (lf 2105473)) (node (node (lf 14429642899) (lf 8264852999531353325596) (lf 14429642899) (lf 14429642899)) (node (lf 93091568007182266614972436) (lf 1062926485121794060) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 15101321437) (lf 3211553)) (node (node (lf 120956816359564) (lf 1135039057962696732) (lf 120956816359564) (lf 120956816359564)) (node (lf 11658900736126092673052) (lf 96766955749396) (lf 11658900736126092673052) (lf 11658900736126092673052)) (lf 9298240007368016167116) (lf 3277151)) (node (node (lf 10773348927599370633253) (lf 12013797408) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 14832738445) (lf 792723699739787300) (lf 14832738445) (lf 14832738445)) (lf 16443547829) (lf 1026927927625547800))) (node (node (node (lf 9961593105864873598986) (lf 139648446742556) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 61026184060943) (lf 140746616209416) (lf 61026184060943) (lf 61026184060943)) (lf 123709890978005) (lf 141304358904001)) (node (node (lf 84122774184073) (lf 9150359765465805717532) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466535) (lf 78070694494222) (lf 1466535) (lf 1466535)) (lf 8634112179769926238370) (lf 3211569)) (node (node (lf 122606352326807) (lf 1144046257351671838) (lf 122606352326807) (lf 122606352326807)) (node (lf 17114325151) (lf 87966299193370) (lf 17114325151) (lf 17114325151)) (lf 132507191861423) (lf 3162479)) (node (node (lf 3154452519) (lf 135805658841158) (lf 3154452519) (lf 3154452519)) (node (lf 16040714383) (lf 1153011673150914596) (lf 16040714383) (lf 16040714383)) (lf 1153058410315284664) (lf 1135014319756378152)))) (node (node (node (node (lf 873787397950718084) (lf 1026927930309902400) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 97318121824393) (lf 140746079264848) (lf 97318121824393) (lf 97318121824393)) (node (lf 14832803989) (lf 122052099571782) (lf 14832803989) (lf 14832803989)) (lf 8389501021)) (node (node (lf 10182836931263069331474) (lf 125357211287616) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 35737416622121) (lf 1071933684510310412) (lf 35737416622121) (lf 35737416622121)) (lf 52232909938719) (lf 3178765)) (node (node (lf 1286173) (lf 8412553052910864777244) (lf 1286173) (lf 1286173)) (node (lf 12416622745) (lf 1071934784022298638) (lf 12416622745) (lf 12416622745)) (lf 7449976939) (lf 3178821)) (node (node (lf 10625756967207516225564) (lf 98415418146824) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1153027619828400288) (lf 140746078945306) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 2056437) (lf 3359103))) (node (node (node (lf 11208302727) (lf 131956429316192) (lf 11208302727) (lf 11208302727)) (node (lf 128655344124066) (lf 999873890375385096) (lf 128655344124066) (lf 128655344124066)) (node (lf 16711852185) (lf 17180917830) (lf 16711852185) (lf 16711852185)) (lf 115457101795695841518534718)) (node (node (lf 7822230220957683957892) (lf 6346382606463792283672) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1080969475564880044) (lf 96766418878476) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 70925010329693) (lf 3408153)) (node (node (lf 6241394717) (lf 8265105201110486532124) (lf 6241394717) (lf 6241394717)) (node (lf 8389091381) (lf 720657308937617428) (lf 8389091381) (lf 8389091381)) (lf 68726792429613) (lf 3342673)) (node (node (lf 1351843) (lf 78073312182286) (lf 1351843) (lf 1351843)) (node (lf 1695949) (lf 10738073632) (lf 1695949) (lf 1695949)) (lf 8121131061) (lf 14362894422))) (node (node (node (lf 147336437276682) (lf 94568200896536) (lf 147336437276682) (lf 147336437276682)) (node (lf 15906218149) (lf 1062924286098456584) (lf 15906218149) (lf 15906218149)) (node (lf 14832853203) (lf 1071986461069115472) (lf 14832853203) (lf 14832853203)) (lf 70927023808609)) (node (node (lf 7895918115861830975622) (lf 9371657643955939688476) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 828761849185206420) (lf 8707854071681992327180) (lf 828761849185206420) (lf 828761849185206420)) (lf 15101321377) (lf 3326241)) (node (node (lf 18144022454287) (lf 9372080982320913285148) (lf 18144022454287) (lf 18144022454287)) (node (lf 8523341883) (lf 1062930883168223252) (lf 8523341883) (lf 8523341883)) (lf 9298226494919463764140) (lf 3490145)) (node (node (lf 99517413531813) (lf 98418102501424) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436465223) (lf 90165322760228) (lf 5436465223) (lf 5436465223)) (lf 974951) (lf 954870333855924252))) (node (node (node (lf 113261375774854) (lf 125354929586206) (lf 113261375774854) (lf 113261375774854)) (node (lf 11879702671) (lf 639588118269378572) (lf 11879702671) (lf 11879702671)) (lf 139103322218709) (lf 141304224686273)) (node (node (lf 88520954912905) (lf 7822203199355556839452) (lf 88520954912905) (lf 88520954912905)) (node (lf 2023615) (lf 87970459942926) (lf 2023615) (lf 2023615)) (lf 7315693605) (lf 3391797)) (node (node (lf 122606218043535) (lf 8412526040109193527340) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362543153) (lf 90165322481690) (lf 4362543153) (lf 4362543153)) (lf 8855513644349823500462) (lf 3342703)) (node (node (lf 15503532199) (lf 120958292295760) (lf 15503532199) (lf 15503532199)) (node (lf 5839167571) (lf 130852890460196) (lf 5839167571) (lf 5839167571)) (lf 8523833435) (lf 878307492130979886))))))
set_option maxRecDepth 524288 in
private def p22364 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6cc0d8876b0eda1dbc070811f02921e643cd878916c22e4436486f70d72021c04f82a50672046a6aecc3b1a4a2b22616c3dd115a30b46ae8d4d186a34945634d5d988634945674c2d9882349456648ad9a8e002c03e474f87ca0f8c5f3889d07c20f741db83b51a9e1d3c4568a5f1ab615146b28a588e9f0f846198bb31aba0edc1f283e317ce0e043a78d6d0a891d3e61684cb0e9d35b61da87710ef61d346158d59899635623a7c3e507c62f9c3a78c2c9ad70f8c1db83b5188230bc2a28d65899604fc3b88c9d08e135765d9838107ca0f8c5f3889d1aba0f741db83d708ba35946228c430a8a1db43cd86f7054a09b46b4c083002e359e29a83d29acb0f7422e8d3b07020edc6ab86450c8e31044fa85450eda1dc43cd877b0dee1c5415282a704da0824108808317d2002c00a804300820c1c6b182d305b20d5c09b8b609ac709740f54d6189ba12d26afc45d096935761ee8d33070235043cd86f71a91356e52d8a6114c6353622e86451a9934ce1f083e307ba0ee41db8bb917622edc6998645175e355e22e8d4d89b212d25f3cbe704962c725f3c2410486092c5f38c411a7b0a4429a8632915b2bec6a78a42913b0edc44e85450cae0f841f183e507ba355c6a68b1f16320e0c69e88ad15f534f61f283e116321dc43bd874d0eda1e6c3d383dd076a133c33686391a7a356458b4d3d88ba34f2456c4df1ab62c5c28788ac9ab70f5c0a6845d096a123424886490ba218ba6acc13f08e122b626488ac9aaf0edc44e85450ee61d6435383e50772353453e8063025e2bd26a6c3b7113a15143b6879b0dee0f746a64d55883e02e26a6c08104da0e0c152489d87c60f941ee8c41163a0e0c6aa889d00fa002c6a38c2d09921d3a44ec3831a9a195c14c839b176a133c44e4d5587ba2b2c6a0879b0dee0a941368083002a018435387590e2e354c0978b8e9aa70d4c1978d518a6a08fa6a7c03b00f935361c183e1186a12ec3a784d71859352e09d80628e9f1d3c0998b8e8e9f0f9458e83dd076a11c43a787590df63526152826d0101350e1db8d431869351e1eb814d00d135161db8bb51a87092c2a24d418d421db41db854500c22b2a69fcd0d0e7934f626b84b49a4b0edc6924d3b8bd2179425c4d3987860efc69bc5e90bca12ba69ac28700fd34ce5da8d21154534c60bd8b749a5f048c685808719dd1b3e3bd86ce8da706fc13541738b161602064c1190236032436981729a5b06fc11f4d2b8c8a12d2694c1bf03dd349e3b987590d4e017a692cd1500c1348e1f08c329a43187c12a81471a3f151468ecc8100c5346e25b874e9a330e341c883069a2f0b44167801e9a2b32042a24d138c3e11ca688c68f0aea1a22687c29100fd34363ac86fa99370f5464d4d0b80ae04d402f4d0982ea05e41834d0780ca32042a144b78eb21dca259c4b7079212ca51bc5e506e228da328c5e50ca1341616580ad063e0b8a681c2f105da0632680c4db09211cd639a83bc999f1aa438d873e8d3b1e2434e479f999e1e7a67fc6ad19fb1e6c3b64cfb883e05421cec36b0cee0e7267cc2f105da060a3d0c7a10f3d17de2f1832b0bed33de22b816f022d33d60d4839a99e7021c08b4cf199d60182390c79b0e4133be08b8ced990a1a7a675c6a90e361ca2674c301030531c62ef8c7099cf041c026470d8f421c32672cc0d19c70eb460241ff83fe1462670c2fd0221337e2f185f699bb042c0264cdb882e16d266cc103016d335e1ba857e995302cc2464743999e1d0a316c62d03dd1b4e1748ca90da533560a28a9a99a71794301864c8d2f1a5c0774cd185960c6c2e982e29987179c6614ccf8f421e2a10cc3170bb608623cac31b072d1e4e2a8850e8f1f1e443c7478d8b9e18c234bc6970f290b9616582e48f03180c3174219843217bc376c6ed0f021e4a37fc2cb06360b8a0c4c6ff0f1906160c282fd031133363508ccb8f361b5a316c5cf0a96141c2d6862c9993174c31846c18f221b023b4c7810ed1331e2f185c919860bbc2fb47838bc6173419085f68d331a643c1859a998b32f435e4cc389e2146237fc79d0dfd28de30786508e071a6438182e88d8b011c51b45b18b620c1a361c315043203c437687810d851a5e34b86c499830b342f2860f0b690b8616582e0997f041c0284cbd8f421d0a65dc52f0c6518de2728103029606d2319c1bf04710b7e16582de8a1f18dc2cf86328a13174431a439f8a121684287439b873e0bb41cd49959316265432e8996997317542834cb7865208b265ac149004e01a2659c26907b200a40354cb18ede1c8e3c48722995f0bec1cb4cad87ae009c0a7806899571bcc654c7910e0d31ee131806a845f0b4406a8c7a845708ac177822e994f09140308ca58546328e350879b0ded3286140857e993f1a9464ec77b0e99326e29783d2993314a41e94c9784c2156a64ac7270dcf1d643734c9388c616d2648c27700e931fe63f8060991f187c2a3406180ae018203ac05900e91cae3cc872a991b088c0274c8b807201d2644c69f0d571e643554c8781f20c1a642c7990d91320e365879b0d5932063b987590d4d31fe0e98c7d8d461b963c486e48ebf1d843af442987fe10a263dc5e703fe0c1a63cc3710c1e0cda63bc3f7010531d62f285790a37081c28d4c738862034c2264c7189da14520ecc1d903c2007a2f5c5db0bd5) (q (ReplayFast.packedGroup 6 0xecc6ad49e5878a07c41698351065e08fa08ec11d1a45120e18d8394823b3084241874f07ba0f941f18b3f13ca2c745da8acb18820e044f786a10f361b5c08e8c2d099e056c0cf49e587ca2cfc1f184830e9e06841ee861b023a2bec53e8b1f16420e044f78d4d13ee1a8208ecb3f0e9e068430a83dd023a27941c089ef0d4e1a843ac879b0df61b5c152826d13e602024f2c45d159e1364243c49119f6122a08ec3e31a662a8c5dc8bb71a62290c26c869f0f320472241c48307ca3082241cd230e9e0a641ee83b9076e0ed459f848313ca308c5618bad162a018c1c086a70eb21dcc37d8543054a0a9c27c84ff04da08245ef808100fe056c0c0817f001600540218b8903e234bc6ca8b5889072cfc1e2874f07ba0ee41da83e309062c745658c4100c630b434f815b0f322e3c3648291023201fc1978015047d120e241887117660a641c0886907361a141fd886c89072c6c2418d39090e0f8c3a7829907ba0ee41db8bb30702364c616815b030205fc0a88d410a8613e4148807f0026002c00a80431b2a02f4070819b0dae1b743cd87590d421bec03182a7041213fc0f88aac9b2b0b2c183831b05b209ac4444d9387ba0ee41db8acd13ea018c35387590ee61bec2a182a5054e13e427f826d04122fa4040807f030205fc0058015008605440f882d9060d348e6918c209b23363c61283ed183d363e1f183e1186d3636043809e8f0311746a68781096906860d08c209b17070c11f4d2b89c234aa6c4c64b0969361e2d085ad0c6936166908c3a9b0719142c04d818b8e18d2360c0290d8135fe1e98d7d874616d26bdc5351af309743194d77837e08da6bac1bf03d535be642876a8e271e6c3894d5d897e11c268ec3b91a3933ce1dc83b519e5352e3cc86c9113b227408c4d4581fe01326a1c379054935061dc87731aea1d6454b86a700c5349e0058d0e98532eb40928b8897d710242394baf805206fc6b14b7584ba08da59fcb3f1aee2a8a59fc13b025e2dd259bc77b0e291d3e125824915951aa638d86a883430edc1f283e317ce1d3c0d08b1d0a8a1dcc3ac86a70ee21dec3a6876b0f321b241f28af5148629f459b813302562c5c6568aec966f0f9457a815b07720ed408b808715da32b458b83b51add290e1dc812f00c527de3cd86d713e7056c1fd819e93df0ee46a541a18e9e056c1f083e3077206840bd8c371a862e2c3b587990d9227bc6938ac693df0f741dc83b5113a0464099812b185232b45ad489d865e0a4429a823f002a01fa109c45d07ae053c26c8d5883430f941f18be707c20f740d08bb11a860e043b6879b0dee0a94136821314b61b6e01d807e842706841f08bb11a861dc43bd874d113a30a41c083e507c62f9c3b6879b0dee0a9c38a86d7186a1d3c0ad8d2504222b1c5f183d70052084c08f86c184ba01ba109c19b06ae038407382d316b6053c20f80c083431d3c0ad83e507c62f9c1db89f70d82350459b8a430702084c0928b8f17261514267876d0f361b5c37b81a1008e0a9a109c381076e084c5c78b930a8a133c3b8819f0b331dec36d421387020ee41db83b5042615143b5876d0f321e6c36486d70dee04640cf82a5054e0cbc267826d04222fac29a825d0475084e1c083e107c60ee41da8c4313e627bc267819f0dae1b743cd87590d961c4c37d87ab0232045c1ab82a5054e19b41988333010e022c0fb8213042218fc6ae859894871d3c6a083e507c62f9c0ad89f707ba0ee41da8d451a622ebc3b5845d07ae1e6436482911aaa046426b811f02562cfa360c3e507c62f9c3a7815b13ee290c1c08d79024a1b026bcc3dd076e2e3c51d854500761db403f879b04da297e37b82a48d830f741db86c10a8a35ac52f46f38f321bd2360c38107c60f941dc83b50ed61db43b887990f361dec36486d70dee1c5408c811703360a9415383570662021c04581f7061609e407786c10de535de09d8125152d35d61dc83b50ed635ce3cc86c902320a446b6c32f0da714d411f86d30475290e1f283e317ce1d3c0ad89f707ba290c6b5c03b1a1d349e0978d26966f2cdc5d783e507c62f9c1db8d6d1ad535c63cd874a975f1d3c1da8d451a622ebc3b881330ef61d346b7c3fb08e12cde3a78d4107ca0f8c5f3815b13ee0edc59b8d6b8a8a30ea6b2c5350b012cde1eb845d09b2056c3b5876d0ee21e643cd877b0dae1bdc38a811d07020a9415381f7042608446b2811f024a04dc246841f166d35960cd835306ae039c07282c706ba1c062cc87910de609e22ccc7070e020ba42cc82d6823b1b2422e815b07ba0ee41da8d310522355408e8119010e047c59fcb3f1ab3107c2464d55865e354e29a823f003a0f4a6a0c3e507c62f9c3a7815b13ee0f741dc8d410f361bdc6aa8bb515960e0409d82a500c609b4353807f0eb2005438b8d529aab0f741db85451a4a1dc45518a970ef60e040928715052201fc00a8d5293ef0f8c1dc83b7076a31045db8d6b172215141c081251a4e1dac3b68acd0f321e6c36486d7022e066c042808701c22d840a780271aa91d3e1f2874f163522761da8d588e9f1d3c1f183e107ba22744fb8c37185b0a44040489d87c60f841f28be7113a30b414c850f0b2e22d23b3c7671abb1e443d149f787c60f945f3874f07ba13846ae807d0102010c020826d05220ee41db83b513ee31044fa8d190a8a) (ReplayFast.packedGroup 6 0xa9c15289b11532049413cc1f707d20fac1dc83b506a60d5c163830b06ba045c045827894372b6c50f8a1b062a2e7a379c24b07020a641f483df07ba0edc04084b504da1bcc30d85450eda1e6c52f46f38736318c50e857515f5121e1db8bc1178a2a94125861b17161512109c11d07d20fac1f383df05320f741098a0d141e314c5088b2918be2f0422e8d4d02b606045cd831515ae0f5c58c8621066e2f8a18ac12507020ee41da824913de1a9c34f86a10eb21e643cd86fb0d921b5c15282a7022e04640cd81f706ba022c18a827985d232ac13c4213823a0fa41f583e707be0f741db824b0de615143b587990d92121c58e8b2516562bf46a6815b04262bbc09b8cf315ed2c7658e8bb0971f0e046a78a67054a0a9c13682090422020c5f7800b002a358a58ec3d7076e092c2a287710ef61c543b6879b0dee1b5c3b587990d920fa41ef845d171e2c741098bb697c70a446a94bb797720e04152826d176d2ee6092813716712ede1ee8d5506a52c761c083dd07720ed415282a704da1b6c536821117ea00a4040815b173a049458e811706ae066c5b6808505a603840a780b6971f0fa41ef83dd178635340ad8b7704262d040958cf2890f0edc12586f30a8a1dcc3ac86a7023a0fac1ef89f7090e29fc4f78afc93ef0f9c1ef8ad313de2ef2243c11d04960edc37985450ee61d6435389f70eda1e6c37b83df05320f742438d4d0c4206045c7838113de0a944d7826d066e1b4a5dac3b9076a27bc54c812519e6045c1ab819b151a021416980e101752e3e5528b8b96ee04bc68e49f787d20f7c5e189ef15b1121e08e8b8b090d1bce08e83e907d60f9c1ef83dd0c2a2e3c1eb86f3164a2cac22e89f68de72e3c30a811d0de62ec61f383df18a12e460928b968de70f5c12583e907be0a641ee845d163212445e1811f029e0e045b68b9d07d20f7c37983af14d91bce1ee8d4f0db6056c1368cf3054a1bcc3644b8f823a2e3c30a83e707be3144243c45d090d2e3e1f583df164e0f9c1ef8c5117170f7c56a83e907be0f745c78d4d02b60f7c12583b9076e0ed403086a70eb21dcc37d87170a8613e427f8bbf17322fc41c0813b1a5e0a941538b6904da08245c54b8f84960f741dc83b7076a2f0c1c0813b13de1a9c3ac87730df61c5c2a182a5054e13e427f826d04122fd4040815b173a34bc5b68b8b805606fc4f24b639ae21ce25b0c15300d12d7e3b6879b0e712c8613682a4963335340c08b6095f7260413582910a6a06fc11f8c790b011ade3cd86b685fb0bf41ca4aa398660fbc58d47458d4a16640d146b98f121ae236ec78f0eb9108e3c8874487f706fc0f841a1874614dc1e9411d834218541ee811d07f6308c67d824b0c36108c6c88c1f07de2c544f98c1f1b22185458c815b175a0e041f78b1507ae0f746148b8905221b6c52b8b1d16b2053c57d84bb167e1b743ac86fb054e08445514b1d81ce33cc0cd86c90f321b5258cc3dd183e0fbc58a8c2d1b212a8e3608bde8847309c1eb845d09b2122c248814d1546136422e83dd162a0fc46128d4d0c8a108a551cc2709b20f5c22e8491029a2eb41c08b89029e2d6408f848b08120f74551815b19e61b243cc86f50daa0a940cd826d01ce1b6c52b4aa39712053c5ac8087029a2eb408f8d4f14ae039c05086b90f121be46a443fb83420fec5518c3a95970a446b24aa38c3e30aa531c6451ac10fee1f083e5023a068430a83dd07ae0fec0a686d91b222c644f9cd271a8d1b6622e8d0087f704741f283e317ce0f840d0861507f62ec461a861b187227cc0ad86d9171527e601d8021009d1b661c083e507c22c641eb812513f233cc36487990dea1b54153819b0412038407386d914b527ce1f08bb113e62e2a4fdc4e3092127ce1f083e51632186c61c8d9107ae18544f989f996b6053c2718afa8dbf1c6c36f49f3824a0f746a78a5b07020ee41db83b5010e039c4fc87890d72027c169833f05aa046c5f186c900521e643b586f50a860a9415384f904da08244f981f093f31be4366853515450fee08e83d707c60f940d0861507ba11741fd8b1d163e186c59084d913ef3534322848b084712bc06d818306d227da1fdc3e507c62f9c08e81a10c2a0fec0ad81810846186c5da8b8f099e049459f86d70f361b2c6798cad16bd108e22e83d705320f745658b6107362ee44fc89fb17260e040928a6316c6053c24987dd0846106c29883d294c733cc36487990dea1b54153819b0412038407386d914c52d8622e84d90c8a122c25785e9080210cc20e8689072a0bac177853107a60e8c28c82910b0914c629985310b692b2e22e83d7188a2edc5c884d907020494248814f16c233cc36487990dea1b54153819b041203840738a610db300ec010804a87f7068430a811d07c60fec30d8c4108ba1b621fdc45d07f61b661eb83dd052235a21fdc3dd07c60f846a78d5b08ba0f5c6228bb709b20e04248848b023e053c2048b611722039c04380a10d721e2436c83fb034504760d083b9076e04745658d85185533ee611861f18392b2e565861f15892cfe1c0819e95f7107c24a4aa387ba0ee41da808719e6046c0ad832f06760a941368a43847e27ce00a8082823b348c08e8c2107ba0f941f189f3163a31040bd8c2c93e70f9458d83dd02f6353c4f949f788661a224f9c3dd07c6125c0d0861b02f6))) (q (ReplayFast.packedGroup 6 0x32414c82a5054e09b4104821101062abc0058015008601041838c7915320c5409581eb05b22a3216dcadb025e2e7a106c34d0706032416d820d06f634940a38c4a86f72b440998a9885b72b4c6928c52841b0f746a68adb1a4a31820d0c3dd01ca353c08e83df006603241f383b9076e06845158a6714d608346908a64841b0f746a783b9076e3534537861b1a3d06861d7811c8193092c508403387d20f7c56c8033025e2e72019c3b707be0fa462f824b15b20f741f38c5502f6353c53680610d4e1d643b9854309f21a843cd869b0d3e1e6436487170df6349430d8c63077234846268d570c86191c22e84db0962185450c8a1500660a94153826d041208440418bf500160054021804103e2279418382db0916068420085b480670f9c1f483df18aa136c0198a13142e063c1f583b9076a0de41bf833b06f62e74064811b041a021c0248b6d01c2052c0d7435d89ae356218ac26b04f30a4429a8d2c84271e142cd40e5823a0fa41f583e707be0f741db83b5042609e46238c5518a62c945de861f027e092c1c085450ed61db43b887990f361dec36486d70dee1c543a6835308e6164c0ad83e707be0fac0728b2484f3047413c83df18b109e618a8213023a0fa41f583df076e0ed4125848707021bcc13c8b231656187c09f85450ed61dc43cc877b0d921c543a6835706a611cc23882d3081213345968645065e0fa41f583df165627040ad83dd07720ed457b811719e6021457780270a6a02f449680cf06e6060a13cc3df10d21bcc0ad838104960f7c1ee83b7076a26c444e85450ed61db43b887990f361dec36486d70dee1c543a6835313ee11cc072c38106ae0d4c1f483eb07be0f7415282a7033609b404d86db01ca268413c8a3c81cb0c2c1ae81f7058a0394108870093ef0cbc1c082910a6a08ec36d825d14ca2fb44f7c211054d26c61c0824b07d20f7c1dc83b7076a31345ce861f0a8a1dac3b687710f321e6c3bd86c90dae1c543a68a1d022e0d5c2398027010a0b4c20480bd01c2066a379c38104960fa41f583df07ba0edc1da88690de627045918b2b0c3e15143b687710f361dec37b87150e9a0d4c238832f097613345968645096a0f44590892d8b0a08fc0e181c10a3121a6092813f17291bce1ee838104960fa41ef83b710d21bcc1ef889d8c3e3122434c3dd1a9e0e0412583b7189a29b430f85450eda1dc43cd877b0dee1c5415282a706a609b4108832f01062fd400a8b748de715143b8877b0e2a1bca3c0c01503dd121e1258213023a0fa41f583df07ba0ee41db83b517762bf45e1861f0a8a1dac3cc86c9090e056c5bb813311391bce1a98593865e14ce14885351485121e08e83df07ba0fac57e83e9185a2f0a18ac213023a0fac1ef83b9076e0c5453f8b231a422ca218ac11d07be0fac109848707020fa41ee89b1023a0f7c10983eb090e164c1c083e9076e0ed4125853302b6055418a861f0a8a1dac3b687710ee61e643cd877b0eb21b2436b87150e9a1a9c5f58bb4862b28044fe8ad1062a2e52299c11d07be0fa4109853307ba30b22c9c13b027e2b42299c3b9076e31346908ad8890f0ee41db8bc1177634845524213823a0fac1f383df07ba0edc10984bb090e14cc2c98c5718a62c945de861b0706092c2a2876d0ee21e6c3bd86d70dee1c54506815b1722067a2c9c4d7042514ce2718212890f12ec1f583df05321bcc26c839b090e29fc5948afd165a04ec1c088690c361214452448789761bcc26c83df07ba121c1c0859315ae092409d853313dd164e1ef83e909761bcc26c848707020fac14c83dd076e092c2c9815b1436186c2a2876d0ee61e6c3ac86d70d4e27bc3c08b3e8b270e6c040859302761e060928a988b270a4463185930c3624b4242898c8de70fac1f383df07ba2b4c6298b25177a093409d838113ee14ce35386a10eb21e6c37d86d7054a067c136815b0101084e08e83e907d60f9c1ef829907ba0edc109839b0de614cc5928b2b16522bf4596824b0702186c2a2876b0ee21e643bd86c90e2a1e040ad8a1f024a2bda50fc3df07d62bdc1f383df07d62c9422e83e916560f5c1ee8cf315de14d40a787dd07a51e0622e83d7096a287c1a9811f092212342e88780943f0f5c19785351aa60f4c2ba88228a671bcc14c839b07ce0f7c1ee83b70a66315c6298bbd0c360e0c12585450ed61db43b887990f361dec36486f70e2a28340ad8b9107ce0fa41ef8c5507ba0ee41da835306ae0b4c50f8b9719e6045c5b38085004e053c05f84791261287e19783d717c528365c8835705a62e3a299c5331419284612082431a7a2fca506c3df07d2317c1ee83af1ad629aa299c45d0de60a641cd83df076e092c5068a110a8a1db43b8879b0ef61bdc38a8533195a2ee2299c3df0a6528761f483df173a33cc5b6453387020f5c14c83dd1142164c5db814f12621f7424683d30ba214cc3174a1187d20f7c1ee861b18c60ebc6b58a6e941b0f7c5df46f387d60f7c1db8a0d0de629fc5948afd165a093430d8d1513dd28361f383df076e2b4c62b8c53049a186c68a89f68de70fa41f583df07ba117424383810de626c65068a1115ae09244f786a70eb21bec152826d0102056c18a8b9a8de70e041f483eb07be0edc12586f302b6286c30d85450ed61db43b887730f321e6c3bd87590d921bdc38a86a713de) (q (ReplayFast.packedGroup 6 0x3666012804c9b2b0fbc6ca4d97810e02826cac16700e5364e01181070171101e21684069b2300e41f5815f0246363e0398d8b9912017a6c4c51f0a8528060df8a009b0b08e411e81fd06da0a5a6b9c3d91ae536061ec8269005201ba6b9c26100dd35ae6758a5e8d9b1ae43664d69848a018227bc1c309ed358e0b78a109ac3350c50a4d5b87de05bc03b4d59816e176405c4d578c120cda6aac7030d7a03c26a9c17b07ea353a6a6c03b1a1f0fdc6874d4b883e02ea6a4c31d05c1350e35686a100c13506296852b0b69156e1ea855a9a7b02dc05c85d905c134ee2eb82e49a6b096c44e4d33810e04a42f04d318386142a697c1eb03de14141714d2b802a012a693c291047d156e2ad855f0c521652683c25b0ab527961f78d068183279417140bb8182003405d4d2584be07ba691c52f04b608e268fc00518fd347608681b4972304a45c84d0782de01ca680c3d9004233ee130806a99ef1a840324cf3863a0b8a677c69f00c9332e1b8860f0ca932ee1df83cb0ab532ae3b48706994701f40208306954b0fc45524c8b8d9e0ef2643c10b009531e622b87350da2045a639c4530235318e228846c988b04246434c41823a167c2d686090a16157a61cc6a900bd30d61368a12985b0db408e4c298ba218c2612c02904c6019a5f5c645095d2f9e043812d022d2f8e3088336976f035406c801e976b1aac0394bb18d9e1abc0394b91810e045a5c7c6ad00e52e2e2ea842496f30964590800f00cd14f620886cd190a1c8c3a48a5f0a7a11ca5bbc4730d36297a5bac01300992c8612c889c80f3320c03c4695847208ec0db832f0d2a1b3408d4b1d877e01a258cc10b00a52b2e0148aca95f726840254acb84ba019a553c25900cd2a960188c9095370e4c0d9476584261d92288c5850966109e288842707552a4e229811894df15141dd847094cb003c11c4a5f88220e9a07cc0f90f21290e22987089457114c043811a871f0e241c74a1f88ae284250ec03100e50406126806081eb03d4080830694370a1c1fb8080943300c403a47ab879608e23d4c27714291e760b785e10f37000c03947998a3e09dc2b64791843e089c1834789865e0fdc299478780b634ba3bdc0571a0d1dde2f48c728ec30fcc695475987e636222f0c05b19ed145e2ef85168a2b177c28a4335858e0cd2214c5e1085117c62ed85f08bdb176c2f645ef8bb617ba215c5e1085518f62ee863c8c7f177431f411580b6045208dc05b0235046602d8118822f016c08b407780b201da16bc2c505ad01e602c807880e70164039405f80ae017a032c05700c91d363a6871d87be363a38dc3f31a991bc638e86f08d8f1c7436347058f221c1238cc71b0e311ba638d86e88da31c6c36846bb8e361aea359c71b0d651cb63cd872c80131e6c00446e38f361b8a3a3c7610e8d1d063b0874084271e7410947538eb21eaa38bc7590e2d1cce3bd87a88d2b1e2434a47098f321c22348c7990d211cc63cc87768e5f1e643a9459b8f0e166a1dec73107791cb639783bc8e171ccc1de47098e5a0ef2174c70b05d11c1e38482e88e0b1c1c17446938e0a0ba2004c69300111a5634a80088d231a440044a1587d6016464541ff8bce07fa326c5e50c9919562f286548c9f179432744078742101a329c5e50ca50b8e16582e28a33179c28c451b8bce146a27bc3a309ed10c62f4843090d30fdc4344a1384be32ea3abc77b0ead284602b8129010e33bc0324a0d84ae18ca500c25703dd1dce230877293fb0efc1e4848c8efb1d643be41c7838e027a4fbc3f71a6927ce08581b4915b03fc456438f871e26824f2c02b03dd2706304823c934300f44d049b187ae053412c806c934300fc18348ad915a02e2496c3f308ba136c25848ad8026012a02ac3d7029a0084034405380a6002c02a489d8a6a0a0411c41f58c3e11c20f6c1f5001e07b2434c043052601fa3c2c31d016d1dce22f85b48edb31e4565474d9b220f9c1f48c548e971a2c6c0868c8d971e6c365471584ba34f2380c5371b151bf60d186fb99961d2a350c79b0d411bce1668c788d932074414865f10491a6e3a6877b0e49183630686508c87187c2a2459399460a92243c28d060d0f763ac826d0df60a9219bc2cd06de0cda1bdc37b0276049409f8a9a87730a4463b437b86f6051c0998a9286f72a9c0978b78823b0b3419b40e587020a92019c11d0066039218ac149020606b20d0c38306a503961ef83eb164d032612e8063837e08f2019c0e5023a0fa41f383df07ba00cc03180c902f631545cb89f30266311a064c3dd023a0f7c0728033115a0fa40318c2d189a04cc5ce406381ca00cc08e83e907ce0f7c1ee83b9076e0ed4031815b02f631546298b9713e60324623861f0a8a352c3b5406381ca00cc08e83e907be0f74040829107ba01f4040826d0082010c45683b7076a317c50a8a19189a092c30f85450eda1dc43cd877b0dee1d3423884bb051a0c1c6a1810d036500ce072811d07ce0f7c01981a102b605ec5cb80c915a604bc14c83b9076a018c6b9869e841b14d411d41a1823a039401983e707be0f746a781a105b60834515812f14790b6e1bd812f028e2e52106c20d05b62b4c0978b9685b7121c1ee84db08ba353425a8d3b1b120c5416d448795ae04bc5cd431581920f741db861b0a8a34943ba831508031c6c37e4315935e) (ReplayFast.packedGroup 6 0x1a9c34f8d0d0d56288c50a8e3707ca286403b8a3b02de296a511c2a5162127de136814b14461dca3b6c5a104620a040f0814d07a22ad411e826b08fa052c443876d13ed2ad616781c30ee527de0df802503e1221e37f82e3064234423b6c22504120f241e683c307a211840f0814b029a010c01285a1037e08f4120847b04620a3c140826d08fa047c22e876d0b6613dc4d085790ae6007c345808506f238ac22e89f700ca1a9c68688870d3e1aac3538d0d0542285460149f793ee2cf4032869f190a178457849f7889e27dc520c0650d3e1aac57c8a15171927de0328d630d4e3434443c2a116211db622f845d0ee60be42f3c431088908c61188e228b43118419bc3371bce06ca021c29100fe27dc00580150076010c11c8d51059a1bcc08e876d0b0a0bb42c38cc304d6146411681f10b420b8a0f0c4610792078414882311c3e38743148a8917c638e471142358d9e1a94032423187a20f242f385e50b0907860d68be303c208c422e81ad1a060f4411e823b037e070411a436f86de0954394c249049e2f6a1b7ca41060b092c1218ab483c306b45f181e101b2189c72181b483c311740d6823117c6340c00781e11aa20a2c11ac281045108c60d6845d079a1ca4443823106de08d45db818c8463221c39481ad1c82036622e83cd1c62063418280d901aa388c118801e9c8711741e183cd071a0e4c034818d060a036406a801f037e08c41358e231c722a22443c1ad08ba0f445f1823d04760b3c0e1828f031a0c147214729835a0f44007872917c608f2394c729110e06b422e800f1c76063418282f907a22f8c6a8857909ee390e3b98e418c4e1074247472988ba06b40078e3b031a0c1417c8e390ee613c41e484f904820f44720857f04da390c3148261091e10243944e4383d20e7a720c1e91c81221e22e81ad001e38ec0c6830505f20f441e4888703d238e43b984f10af639062c3839e9c73189c2ea848e910f38e44434e3f953a38ac0438a90910f014c71e8887008e218271eca69075a297271dc37306de354271cc00f035a11741e88be31aa206d414785730cfe063427b848f05f20c1420e87729c630bfc1b98e229b570f9403b4a8987a20f0c2c385568b7f16fc6d54a41952a29ec544808714811ca61d3871f0e521aac35480611c6228545644e2b95222a745418e2b15c938de5c48ac316b2307c6b18b149c6b0f441e48e338bce17942bd4b57825e019255fce33054a2c4460a8b571ac62afa719c6f70dea1a843558e31142a356c6194e3180c22a0a511c45d138b27344e18a231c5a2712520cabd1c562a221d8ca41171a0ec45cc468387a20f2433a86830af538be5938b6918a238b60438e2b8256389a714c2a51b8a2852713cd5b1c4b320c2f04e239aa21c0416787729b7b00ac05d80b9059636f2710c00d0016037a70fc46107860f341e4829113ee38745f186d31aa2003c6a34e1d835e379c2994e1b8a3e0f8c3844e1980622ed65da869e82e719140b94e17849a151270ac79b022d384e0988453022d3846010804c9c1f050c6fa8e0d993e11b24f9c39313e5382e5f88495875a2f92247c48f07861252704c0d9019e0132703c04d009e07f407e4e0580423692701c63b0949345668a80649c03028c19f847297cf114c5f34dff84c237f6297823c8d371a6c2394dfb8da21d426fccccf07f937de12a80609beb050c02f4df38262017a58ec021163a1b6a6d2c3d91b4937c63c181ea8ac316ec2f545598ab20f142b0451b8ae6146a10cc04704311d8e0fe82288d8f1b1c3b14201803e345c10083068c0f181430383d29bdf0a540bc80809bdb0f5c0a6848c9bd714d45064de98b7e17ba6f3c365023937960d483989bc714a42ae4d5d88a235726dfc05902de115c6df80729bc311741f983d29437094c03049f784fe14d41fb89f714360f4c00a8be31aa1377e272848b0de60f242c24dcd84ae06fc1e884610c6608f413e811c8cab0ddc32a476589c6373228ac7650a29377628e86150ab9376e384876b0a8931ee0148c7a9bb30f442464d4189b22faa037c027029e01ba20bc417083a35026ebc13d00bd375608680fb060d2fae1f98bea9ba70fd40bd807c9ba31acc39f4009810e00226e7c15f00e51ba637487749b9b18a42454dcb999e017a6e4c543190332040304dc788a61cb263cc08718f1371635586f49b870fbc0b380769b831aac6d94dbf8d661cd26d7c5d71b5d349e29a8d269b7b02341834dbb89f218542af4db9848e36e267dc3d919f536e628f870b1afd36de12c827f00d601fc1e280150471368e2328da28e1712dc3854db589fe0e9a6d9c03907d601ca6d8c783088d0d7622e814f06b936be0f382e09a9f353c1b986da9b5b09dc03b4b8f80422e3a648c3f1192111d630c84cd08e936ae18785ec9b5309741144da7810e116a1b8c60f06e2193a6d2c26700d536760b384c11b390ef664e83bc9b4714e41e94da182be287204ac09503a92e3e12c806a8013016c01c815f00122e3a6bfc4ff1b11349626b848a81fb043c07e83068c47188c6a08d7e9937117464d4c63863e0b8a35dc6bb0ea1121e0df8d2485130a242434741804a00ec646459b8982318a22dc16108b3115c08b41c7838e1a4220ac45908b610543a0859a9b3f114c0af8bb1022d041608289a09b3b36540ce8d9b8b321aba65fc023197d)))) (q (q (ReplayFast.packedGroup 6 0x15c690435584aa0d525abc25516ad00b6273802c9a230c6c6f2432b86561d8a0dec025037918061ad8d1086bf0d7c3004de9861e37a2515c3f71bdd101e231840686bb0f5c1ae48bd825a28aa037c3d700dd018e29780629177174c68243cb87961572453c8bb114e199c45e40c1818207b2721c367052d3906297855c8acb15942524e3f897e380a71cc5d70a0d38de50283ad13cd335e66b857a9beb136c2464d6b9ad637d26bfc4c907f90d5616382c5028e187c1aa4d25848e35fa622c45d1a4903e6622804d01f2013a622c03f007a31143c880529a8b008c6a24c8d804a3232718c277194d333e135823896c7283c6678b6299bb00ec66e4b1d807600840348b1d077e16a2717c021154d029e053801e8ebb1c143ae84d29c5700c46ca4e2388a211c26bec3a11af9369e0908da69b2f04846cb43e788a20f9c38445838a5e08e22bec583079615f2258c42f096137ae1408dea9c3f126c07940b38bb202cc6314e1d862e17b208dc319023517c618b85f09c33036c0c64e078b7217b26efc31b1b6f174c1704d8b815a05426a7c3750ca5344632e85fb8bf618f267bc3e51c32017a676cdd11ab533ae50d8ceb1b6931f663e81d48c03180431e4ce7806a00dc3824ce186d20e621dac32105c5031606283b4996f0c842e682e094c72cdc35243b58186298c1da80728dff176405a86fe992b1e843754c418f82007a61cc02319cd300e2e485f68eb71acc3ad4bfb80ee37141524bdb870618743364b63827a0192578c15f0246362c03b4ac1897612d2188c2a306220a9255fc24301c92ad6124814700c92a261088245054d2996264888494c7022c061811694832a9413b8a40846b0fbc11a4a419b8a0a8a298c5b50a620e8c6f04a0f89960ff21a9c38306a527de18f82de93bf0cbc06449dd96c611c24e4c3cf003d271613f807a8e530964394478180161e024d2c0251401268e01d8227043e342403d499f84ee329403243538c3a0d4a4b0c31d05bd226e1f98a62837b08740de81ea9127327c032489184460b0a443c5050a0616d2442cdf91be921be25e87ab87c20ff2276c1f909da145a3b6c3e307f9018e12f80628ecb1e8c31e472984fe1ca4035800b001e1eac03f472984fe0efc1e28a651b6d1bb612c83d90a5e01ac0078239047a09f462046db88a6049c08b4689827e130422881f48be71b6c2d4cd4f1c0d0a0e14282831baa34240d945a1876e094c2a1453388e230e43a8447d99da017a23dc45d05cf0f543b240f3819610a2076c0f305ce03b2230cc5908bf0eb461d43fb825e18ca1b7c7770885085610a86ed0bdd0cb6091805e860b0ecc53a42d7864a0e6214fc32519c20e620c4c18905ad08d60b78a1c8463050402f422d84ba01aa0f0c24f00c906c643583a510dd046e2de85ec81f7021c11a811a81a31a2418240438e522b02016c043005a189c068847d01f606c2068c45d17c638c4118829101a103ee016832d00860f441e483910ce619fc71a858101f6288a086ca0b075a27b207ac6f30b010346067818c805b0cb414f804308c20f0c2f9847b005a01542d080d100d2003c6a8828b01f634644d283af13d9034614f85f308c21684688841d046100b608685f3053e117c196804308c20f0c2d083fb071a08b42c380d904be1db471a85d51c462ad414581e11446034407a802c845b010c14f845f08c216842f986d3045a02cc2ec8886845b0a7c23085a108be1b4c145804307f60f240d2837908ba17cc086832d089e0f4420f810b01f634642d48cb90da609b429983b1157e0904116836e821b04340214883963605bc5c645f3891e05342f947018de61612068c3cd019b0344066801e8be70a7c0218461091e117c2d081a707f71a3c68885870da50cb62d282cd059e0f4411e85b30f3a1694166823105020bdc021832d021632da196c2cd0b4a08c4148826d0596117419683fb00562712196c76d08ba0be417a85a5059a08c4148818d0502010c085832d09e30ecc4d1429f8086040c14f432d941e267c4de8a03139227744ef821102de13fc4b0429f8bc617cc021832d07a20f2407d843f13ee1dcc51187010de6160433c804302161184380811d05f60f441e486f30b02162c65b83c3091e069c6ef84f1112233944418885053e227a441cce5074a220c14f889a9123224c1d2889094470a2c147830693ef17cc166845d04620a4413689c48f3b141c12f850a8edb18a45444689849a1ca20f0c28b051e3112021c04303c211ec2f9844c8c67321435583ef0f3908b60df863303e607b41458025045916863798de70d11117e1c9858b0d1d03662c38de280870f241e683c307a211840f0814b029a010c23d85a1046207a455a80d9047a097c120845e8d0732540eb445f88fa052c0a6811f08ba09b471f845f0af32c9c27bc3ad1635117e22f826d1481117e544826d08be13dc27c845d00ca1a9c34f86e70d5638bc13683e500ea00145fd857385aa075227bc45d16e5117e6ad8cf70d5907a62f485e3088d03661e483cd07860f4423081e10296053402185a1156a08f4118828104d613dc0f480d9036611ec22f845d0a0e13c4341857281af035c00f45738eee112a27bc5a104620a040f0814d07a22ad411e824108fa052c13683c9079a0f0c2308043023e1db44fb84f70af215cc345837908ba38fc22e844f00ca) (q (ReplayFast.packedGroup 6 0x2e643e3812919dd05fe091847d133902060508081177d045616580bc81030204050811502c22e6208ac5270102045408380e1001604043528599014205fc5b44115892e002c080869f0142045462d874d0a3e1f1c5cc41158016028408a800b049a00ec050805d03022fc4148853504f2082463f81b7199d09e629a8051001e333a0c0c4ff17e10456080869f190a2e640918e53065e09e2040c00b0a4e01140508115184231441fa808104da06041488c5a83030404353877d1a1a12dc126851f07d234942b68e1706220a942b582a30c02144c64a8216822b002c29380a102b60454070810716d20404352859902ff04d41c0819a822b002c29380a1022a040435384b70076282c6288a0713f205fc0c08415804a39cc028411582b6002c08086a30e461a7c64286a70dce09340508053041204545058c51140e2824502817f03022e64739812317e213fc6da8c7f03ae001c0dd85c5022e384c20a41158412056c080869f190a093409a8a0b18a2281c0bf8181173239cc0438bf1022a13fc1978c7f036e349a293c0a118b1115629384550e112676091845a90d310bc71047798d421ce43d540a199c6002c1d983ad014229741ef810b0ef2014a3bdcca502011de6104803b1876093408086a7096e3434151826d00fe0fdc5f28d251879028605085a1875a0a4e1d98a5c8233041c20f844c814300ec005845f02021a8439c86a30e461a7c64286a7096e09341d6805d176602845f284ff093e34946da85490b420eec61e84090c2a0ff450782910976398463b848f02b6047c5c68d6d023102861d681010d421ce45d987ab18660fd44f689e900761a8c35c86a71a1a093401280a1010209b43bc82a307c6082461e829300a11de639c83ad07fa283c2678e61187e117438d87791879028601289ed13d200ec0ad817f03022e347398123197e01445ae80e1010e284405083bb074a1dea3c4c33b054914e629c82388e2b0c6c18346838b3a16ac2f184250891067639c80138d423922005c00b033a004c74e8e5887bf009466e430589b611743ac4295829202da0bdc2110d05004e56a800b833a39c41d9800b00260084529401399ba294a005c013075a0ecc0bd800b004200a46e983df060a296c5308a3b052a2922237c46d1bf62f9a0bdc013075a0ecc66e8d4708de05ea321c51f0ad511be52c8a610c8628ea0bdc3b319ba29d2009c3b3075a3a7c74a8cdd1a8e05ec5388a3f14e633746a38a7110d228ac4ce899b1baa28ec25e87890292019c12087151a1e292400984ff0172187c099840908de28ce68d85488f1312f4519846d0e9232145f3878911793a7e53a8e9d80423372236c453082204b42364e9b85b202ea74cc39f115d3a5e2f485e5096539e6125861f0a91190e28f8e790ed6190a74ac00b1a1d05ee148817a9d27052c05c4e4d81660b8c2e9848e821300940848e4c9d2337bc747c5e308953a366db80ba9b1b049407382d51b193a2e65885469d130e0c5e246fd89821a2409f86fc93bf14744ef4e878a3e0fa4384478982b61e22342c68507353a16125861f1bb510661b58652880f106420345318c42189c2984e83891610cc3434407811e101a537cd7119fa29ba5c0cda717013a06313848a9cf3016c73c4e7f870e18ec3364e7d8496187c73dc51f0a8934a6014825d1a5135e628e8d7894df092c30f813f14dd1a6634c878a9cf3114c70d4c7980b631e273bcd4d0b2108b601083d7045939d601180f7011a02e2739c225043a0c1a067c0cf060d039612580e48513007c046828881bf03dc04680de8be705842f94c8b804a08946454da9803207aa2f9c125167d067608685f3033a3962321c24b0c8527e65f88d2518b517ce0ce8e730076008402689f90652281c2f98e75077e0c046d4806a9ceb00ec010804d13f20ca42f983bf07ea01ac144825d00f608a417d81869ce72b540cec3b3075a297425c8e710be60fd41fb819c9ce30eb456444b9875a27a221bc4b9086e12d26edc51f1bb51c6638c87749b730f5c0a786c0852b016c22b8db885270a5414980fc95831d2434447798a3e1ce43bc876d0ada18e45604e5b826e068a645c2d903d52c7625b85469153016c22b8c8b1b4d166e09c84110b351f1e02d8e5a893f13fc1238542833b16441d983ad176629745648c3b186630f401d8021163a13143b6804d11561f1c08f87370e7e038421b8e1b0dbe067424f88a89cdf141c2eb81ea9cdb0da41ca45f3807600842f946fb827e130434486fb167d39ae09d819e9cd30e140cf4e678076009468b4e658276051c5dd4e6387860f442ae4285850a05e403d4a3f88a6114451f43df87c60f7c5304e61875a30aa683c52f1a0d2f3e25e84c9179d397e5e4814316892ece1d68bb29cbb0f542ab83d109150f2e1df83ca9cb7115c3844e5994d2395e1d78c209cab114c2288b969ca7115c0b081189ca314bc13f823a9c9f13142678c6694c7019453183509c9b08940254e4b80763512724c24900c130b611e8c2d04711eae26287aa994737e402f417b87ea05ec0404041860e328c020808d078e007a723c5d705c139162cf85ad0a15328e6848ca29bdf17a406d83069a6314bc11e80631a61379631d88b69b7f0fbc6df400987d600226cfc1271b3d290e02d8a428ddb32cc3764d6388ae358a07dc12901f514f61dd853c9a43) (ReplayFast.packedGroup 6 0x4e46ce49c78c5227ea10ec6370296269c6ef821c84f3051413c46db87e616142bf86450b2d14c6722855689b31b2c35586da885b136422e8beb0c8a10b42988e8288930fcc2244519949a0ecc5f844f58996283c53787388407080c27a8518851306fc14449c38cb222924d6c07f06e601f24d5c9ab1cbe2aa24d5c9ab15ba04d45b849ab827204f454849a987aa18a406c49a78296040c6a5499b8d96045a168c3f31b050a5616582d1004e0a5244fc3d91969169629483d51bc113c61d280a2859f322411842378442002a0cbc24f00c1060e0c182990b4a002c4e1819704da060c16782cd04ee35441d689f4832f275c0c18299046e090427889c307ca065c03080770d4e1a846868739054a06541fe41978d5a1ac435586a11a1a1cdc03282a5032e0ff2278c183053208dc12084f11356269c1f2889f07022fea44fc9a702be26a22d2c3ad0306275c1c082cf0a5e0b3411f826d0b4a13c44d6813b0b67164c03245a584820b3c1668dfc89e313c42d985a50306271c4cd81c50a1a0a6417a82eb072a0eb44f884ff0702227a4cdc29900160eb44cd89da938f0eb44e7499b84ba08da43dc06b05ef0f14064423785ee0bd416782cd046e08f429a82968b57371407244f1859e0b346ff42f9877611ca0c1c9e109e2275c68989c310f627340918183075a0be44cd805e85f309042d589f104a6276a0c1c87b139a048c032899b07ca057c34f86ab00e600bc17a82f9030601744e3802302a2218a4e3c7b11a2d266e4e6815f10f6048c34f86ab1b6633dc4cd487b90f60eb44e3487d87ae2e3a43dc2f505f2060c6a3815f059a0b2c43e887b067a096443c4d47875a26b2689cd1313c1349e6e0869e9a270b3c166825b1bf916ae11185aa89e3278411084f09263009c6d24287850e0fdc29485890afd045620f8114923324c419f8918822b008c083811498af021c6cf4c459a02002a38cc71904421682000c0011c351cee12a8a608e67313c2608c568dd30eb4689440787ea101a315c3c90925188e399873a880f117426b8d3708ba0f5420f8407188a18ac31141d58dd2075268fc31f1c9927164e286a29a37163468d441789c618a41ea8e5d082e155a68dc6290ab11d560b08da708ae1d520c0c13705aa094430d818099370fd464d4d13875e08845344719844239620c0c1810e321522687c5d305c9342612d8e508ef3048c3bc805e8ffb133c1fe47f98ff207343fe4cef826e0b5404f4c7d82820b5463e806496bf2d7c6c442218e52088266dc3ad1879333e13f8d228b5700942d547558d961d542524a9b9c0a268a4e2c723074d088611089a39ce22b523cdc12515511d0608584e915351a0e27289928b63138c314868a844309fc01d8c39044201fc1fa85b1075a2ecc5ae8c331a161a7c6428da7171916c601d8c3916d208845df8135007601fc1fa8c510e822fc412780650d3e32146d38b98899b132c727441b899a311a142c5a70b610a0e6fc8060844300ec14284b902162c64113821f04421394141807b1d22268a141c2ad03663a4414142219632087c113810b0076351414289c51a1237bc341408f8836023c05c421b8442086c18346db82be1e6c36d4ca5836e1a42650c14102762d12100c201040a0c1a64ac4cf187d320612d888c938327046164c7f84b6157263bc45d029637d2631c14711262ffe30e8d5c97cb058457b4a7787a2124a15ac2b5055e08e2456c023115929d60af86da81ef03dc57d4a5d87e2115c0b78e02915f16b42798c2c820b008c027810500a50af612b827d05791c5665b80bc822b0b4408a45ab85960b3c0f5458f8a6a3282225c2cb0e29112632282811ac9060630d838506ad05d60c0858f0a8e00ec6a2828500f605d425c810b16321e442f4859d0b56178c224844b09ca109225cc4b9140d163e13f8180842b0c5c10a444594ee0ebc61f43e989fe150a0e9cc810a9106061f48deb0b1e060412a81d318ba3204222458f84aa14ec1d683b3073e125452e810b1116014c15a88ae87d3163c2e283e914d2395c1f4c3ad187a09541f484f90766163c12a81d3134a29dc03086a7096e298630d8e7a8b1f074c29d8a5317fe13fc2c78e9894a7095470584ff07d1292600a800f009928fe2eb8c62934b088c4d24a3b82960872515c14716e1287e0a08b689423040c0a5841f1d1a0872505c61b116927e612b823c918f147c46348ad829622b24cec42f02ee12ca463c61b02823452300c4ff088b186c2a441d384aa151c2bc839309d2042c0da8a9b00a6047c1048223043e089c03286a70d3e1a8c25b86e70d561c8c0ad8495074e1024222860117e2281c0e98def036e38ec6c48c5a8c030eb43008be4892b13fc24a81808c030f9468f80728b8b088c58c45698bc6179434645478b423962293c4ff0a8d144e20e8cda88fb17742ef856887d3147c6e442a38982388a050c26d157d002e050800b181909e620884511a250876272841f091d06be08184e50296123c0d78ddf0175002e00580a11cb104a6081841f1d2502060ad804196d2314450f8b988017149c04080a1001635340948a0b140e0102094c0a10a4e35342c8800b049a0204085803b073e06044638d4518b636243b787750e461aa41d3806501322da2020cd530e9a0934085803b004a0424025821d1a1201ec0df828d0082314462d851f16d2))) (q (ReplayFast.packedGroup 6 0x10a1afc0b30d0e170c247879b0b5e11a42e088cb11f623a424e85eb06be23da2e0c53f1a8e304a2d7c92512be23742f5835f12b5158649f88f1022202c414d810501661a1c2b0824b049216bc342848f0f36170423488748bd7197c30245c19a8e2b7a2d7c957068224822b0c11101620a6c432444382060e6a1afcd77196d0c16058829b022223c449f831f060a23ca17bc5bd0b82256a14dc1a71b1502c605883d705ee341405684430bae27dc012879e840b0a6c10242f781620d7c0d582f686bf02c408280b307360d7c33f8685091d0d7e0588111020a0e6c1af84e312890d7e05884bb05ef32b468f40b1822202cc18f80b1117636dc6c0850f0d0219fc4a289390162174c45d831f1b6e360431a85f90b5e143c33f867b0d02167432b811106d20d6466a893f05ee15844aa85bd06bd158624b843111a90d7e2f5878b0f420d7c4ac42f791a2249c491849d0c7a1e8c3c785610be2247c0f288e0816304442ce836919aa0414058839b034e02cc435839b034e06ac18f810313ee0b8c01485cd00d22504436887508d20bdc386c6650cb6257217bc62b18cd06c60fb85dd062e38743c5870d0f421c0c19a816b0bf502c6165859d05fe346417b80b110c6044448d80b310c606c246ec94911ba12744af491b863e36bc033479b923a1e6c4a442f78596167417f8d1910c624fc4fb82f70d8227da431c0ad02a51e7e69481df00d51a160d586848c5721b4431849d10ed18162f585a38f3e0d7a088c105022206ac1cd84e305650dbe1df862a8223047c478893f01660c7c4da811106f6123c6a5891a8223047c0598111091e26d4159411182220c7c6db8db9023e0c7c6db8d810ba624fc31a8605019104464da859d06d233544fb831f0222009408f8d1f06de25040348a8686df0c7c17185cd0b4602cc1b749b5927e040c08f8d1f13ee2a1c43dc02910f525360a28133167125061df83c30969246e6968db68b3b041418f859c91e3041418f83670b3b0e54225859d05ad1e6e1a088f08e8b19644a541c184f607044e4823e8dfb0f5c63d4443863e2a3a182cd771c8d0b7608f8d1f150d08ee0818a86840b07dc10a4105863e081449f8105056e0ac46bb82e0840b04142e985d704760b7449f80ad016602c415b8067040a040c1bd42dd85620adc49f8d7713ed08ee2eb810505720adc18f823b13ee0c1468f878103563234088423b8166174c08282b1056e24fc056823b078a29da102c8f3074a1a1a082c0b3020a174c2eb820513ee02b416e8cad088624e41d2894c8d0f23b448d83411279110e24781ab057903ce25180f285bb08144fb8103056604142eb80b3040a27dc05681b0840b08146468546840b0c7c49f81050b3a175c16e89410712112c102838a860b069c0888223191a1e041318150820b0c7c08282d782060b8a082c105063e24fc170830509c60b5c1b3838b84ae35da182c0b31a0a041418f893f05c2352c18242bd857a1e6c54e42bd825e04ec5bd421b8bc617943434105820a086a159cba116f604cc5e4421b863e086c16b82bd05c1086e16b8367127e0c7c17082b31aed0416682831f05c202cc1bc82cb07160414221821a820b0c7c68282e101660de40828443944227642f185e901c2110c25d84dd144a1bf43a28a271b0226d2082c31f05960e2c17181050a8d2e8609f81251741152e2a5850699ab17941b5844a951f069c0568110950f28ac66a8a8702662a3a66ac12b19a928ae0a08a2a92a32474491865f124d23ce4a8891f068223ca6aec01d047d24fe18f893f1aba0b824a0c9a5022124fe4a0831f06ca24fc1ca81bf04ae09ec29c8de692830c7c1b282851bcd24fe0818dc091ab23544a0893f0946252a4a0c49d0936250246ac8d711aa126446f4dc1863e0b8c6aec59f1bcd029e05880a697e3114425e8d5c8f0b014c4fd878517e136c66448d949a87350c6ca4dad8a5e097c0df8da5938215723a2cdd7027a1d126cfc02100d536760b38a0e9adb28dc2be420d850208326b2c1df063921ee12e887a8c17182c326432b89fe0caa6aec4111c1d32660fe829690d317640f9479187ee32621c7c629091d087e0858b19044e087c1c7817d02ee37bc7478790871f2c640858e9703660e3c1c4804d10d21e426a5c3c51bb1351e297823a8c2318446164ba582ce057c5d24d33839a382a63bc41f18ed0cb60bb817d1ce5048e09186330d3e0cb2689c7830899320e4d3841f0296139473a808f086236c25afcd33190608d24e7cb5f0ed90cae12989c481fb014c027803f01f90256003809485530aa4195431d863a36da4ccc1df196d26564e789951332263a5f5c2111c152f3e2748bea939f18e44e741af883e06ba4fcc4cb179d1e661f8879889b7136c6894305837e27e206fc17d060900f601e80de93a3060c4e8469580b61a52288c3f30a21347630583d29a2f021c0968e26999b333402f4d1388ba37b2553c149004e2a9a67bc3ef00b21c225f8c05313f634f40ef80b697d70e4468e417387e605ca26cc73909b21cda5bac2610abd2b761eb814d0d812a460a48c2494df147c70b4a4d837e2702507c3f11b5927ee0068b7493eb051c0f049f18aea0dd43274883910630ca4f0c51f1b7d276e00a800f009d275e1b383730365273e4ca89cf133319844cc49cf8cb226324ccc667133127164e28064939b) (q (ReplayFast.packedGroup 6 0x11042a7880d0876004400d80bd087620bc3eb809b086a20e430987f507522d72309c011002e082402886c481331d9432d87f9074a026433a882c813312e43fc8639087610f4220843b086a20ac008801b017a153c1d186130fde0ae40ff883107522d7404c8cf50fbd184e404801d00220824405443d8bc60f3c1e68011003611042e68d7d0c260d94688843c8ff318e42e487650ff210ec41188190a9e20d61d2881e904f01142a341cb8f4607e40fb87a5039616f22e4c5c90f99202e0f88d328fef1e0c425801d00220e9441a85cb0bee07c43fb4669909a0e9441b45c99082209c334454f8a9e1722334c7650cd21e0c1a3880a904f210421d88271806210e3de85ef874a1f0a2a7c54f0bdd209e0088017104e151a420c7650cce1f2a413c44100a1208642483a510651f562ec84248133026440480970fa91fe64108829104e196c40e46c98ff21b22408c5e50c0612e46be409d906e027440945ef874617ba3fcc7f9108a198442047f98cd6198c42d437586ea15d464c41ef9cde07ba21ec0b901ad0ac600e889c817f004400d80b7087a02fa11cc2b7079e007415882388fef1fdc4258d331021146e0088017190e151a0e5c3a30a3507263fc81c903962032410c82110ba198c42148218cd2197442243238fe60c8c41145c99806172240ac609199120161b3839690070bbc65747f58746211c0ff87f08fdb17943018d7c8fbb15d450945bd8b7a1ffa3e9c7d30fed17261d1801d002237c42e4850a8f4b1e9442947d38fda199c3fa47a590a2199c41047a390ae2154333882288db11b46cb819317cd16a60088017078e16a221bc3cd078e10da3cfc5d905c91e6e19f88148f1f132c26c4785800e07423bdc31d01791d9662e874b875a30fa3a2c249176a01823a1c7dd102a0d0c41346c792320ce41a3892489a7134c076c6c701d912466cd8b3e85c7122c05a8490837b0bbc17181bc8af7081c661857a8e4b1194443470d8492306a380c98b130e197c4c746dd849a09dc3bd46979b62342a194c5510cf2143a067c329019d1a1e2448c288d0b0c8c15c839c8bdf172428345bd900a199c401431f844a009402989db063e07aa18cc3190d2e16f42f7450989121422340c0230f0919d62e583588133027404c87d28b0333e473642078af6081c2c046559c8a195226cc3e509b20ff2327c495111518ae2f48e8e8c0b33b4437447188a604cc1288a3308e117fe30a8e40819f07f4067428387ca0a0a2fecdf91ad117c66fc810085af102416b45ed8a3e1c222e1c101191232422e0c5891bc5062e17882ed03150ed612e81bf076a34a21b3c3cf003a0d941b3823e8a831c9464e8727096e051430f8473077615022d7c5d305c502b605689f681a7034c218459d8706090c15245619ae21cb46ee84708a7f114467b44b384061c0210fc4df043d02c611180b113b6014c0f585d71a0912861268d890eea1aa4080446f84fa348a221c211148110e633a864e8857389411a4423846a05bc22b808713361ab21ffc6330e910ed667981f2874f0fbc13b863b0add061e4d6818686d309842c1400184ee1dac3ba84b700021cc4200873d0f320a94331876c86bf0fcc2c38d82851300ac14440f38b7a03cc3a185ec86b30c9c66f42f781ae00ac65b40cf86e6033a077c465095d0376251836301e617ec3a387a481af17341da40cd81ba035a021c0cd0085031e06383ff013610ac66280ee85bb182c669855c85af13e40d2429b8a3e0fc439a41b18d5608d203bc6450e9500061f1851f0ed61cc423e877508021aac13b8799192201dc152831106b600042508ce70bfe1d920d3c7cf0cc21f2a0d2ccf1074d04463098d7c820b008403340b1844602c2059c16f08dd02c60128781009d010e0588105063e010c17d83950206041418f804305f60e540d381ab13ee2b2c16e40b1863e041402182fb072a069c059886b063e041402182fb072a069c0d5811101620e5c0d2893f036219dc43842298dba134a0d8c86d10e6185417b8228822302c40828043127e0c7c17d8395034a0e5c0d381ab016621d4339886d06be14fa058c31f020a010c17d83950b9a0b5a021c105008633441ac81b101620a6c08880b306bf21ac2de887286b319ec2214305807601ea0d8c10500860c140d880b1053604442ce836919aa24fc43682298c5608a4433430583561a041cd41b1822202c414d8947022216741b480b10536335449f892311b6257424e84b2808702cc49f8cd50b3a0da408880b105360c7c0218daf060a108c0d8891f11b2254c49b894f1286127417b85ea8363108c18280b1053604442ce836919aa24fc05983590362254421c870d0e8a251a0d8c0b3022202c414d842303620d662dd85c3127506c6059893f020a33542ce835906d20444058829b00860c14478831f1b5e0d7c21181b10a7f219c31584b390e608a62f5887683630c7c49a891d1292170c0d881df045106c646b894711c606c44a5443992be23744a485eb12b5108e182831f01620a6c088859d06d233542e682e3020e10e425988d514e60ebc619435f91fe233447e890d1216241448185c3093a196c2fd85eb0f4624242118e1f08722402182c0b105360444082868510e106c62fe82c70361010e058829b022216741b488f119aa041449f830509f215841af86850ab2255c47a853f1aee) (ReplayFast.packedGroup 6 0x195c338809d0f6e01342df86091aae1e2c28487b1096a32f43de8e1f0eee1efa04ec09b0f92011c1e0801100d201ac3c986710f9e025c3dd83290f96195c2a8801d0036005c62085d3117602d431a87ad0f7a17e4088811a81371f2406d8765013a026c02386790ce208540cc81e5012e011c1e683a1078e01346ab81b3096a02bc06987cb0f9e1ec43de81cb0f7d013600e8011002e006c62087cb0f9e1ee402687b70b4616fa0f2c097008e22ec18e81b303ca355c00e8011002e006c62087cb0f9e1ee402687c30b7617aa0e5c31301e5066628d809c816b02d40fd411186b61e2c3d0804d0c79036e04b80db0f76072c3e040db808e171c05fc1fd0f8102760aa809b812e011c008801b022206640da809d0cae02fc2db85d10b9e171c2e98d590c4a26ac3e887df0fc21f8c3ed809b168e13fc06d40bf813a025c0888199036a274402383cd078e1fb43e087af0f9e02fc0268d3713a902fe1d183a1017e16d204ec7c10eca025c08881b50332011c008801b042a19ac10c80b903e2198c4e8804703fe1fb406b87e5106e027410242198eca011c2e881fc842b025c3dd420588d62d0a0ffc097008e204436441fd812e1eec023866310221f3a0e5c66b0f9506261a287b68223044411d87ae82230dec3d74097812e011c088831b06ce06241cb41118222011c0f387bd0ba207f404b8011003a005c00d81cb08fe31040ff820505da20120ffc01d0036004400b804703ce1ef40fe85d10222072c23f8c4108ce1edc0c786570ce61f3c026822903fd081602381e70f7a174404b8765072e0bac19387ed0f96197c3e741cb80220e8400d8cd90849044602381e70f7a17440fe87af012e0f04008806907460e841cd80bf01de16d417581ca81df0bcc17f8394812f011c0c48096817f18841bd4097808e12e410a85d10fda1f3c10283c70f920ae415b84b9008e08542e887ed017e1d9400881fd074600741d0801b0cbe1f2c2f1854f087e10cc6f885b501de377c08880b70f5a01343db87af012e2d32102c7c1017f08140fe8047003a00441d082b70572085423f85d1084a02fc3168dde840b079c02383a1002e20cc23f85d1084a30e42a340af815e081210ac1e70f7908162e881fa83fb07f43e441ff808e1d942df867b0f9507f602381e70cfe1ef434386ff091218243db87930f720cf43d941fb8742122421241f18b8e1f2a0f3c7c9008e0e8c2f785cf0a95077e2a78842831319fc3e4404d809a06220e5c2f50729011e02381e6809b125c24c804d0f7d062624e87b0808f1f2402387cc81b70c3c0c485be809b0e8406d8430808f011c1d181ff09720132067c36d00c5013631c83cf0022005c1e387c50a8e01340e581df019e16143da85670131077e3e2863907421ec421b80d30f7e0ea42518c32839717a43df83a913d902b60fe8e42808f011c0fd80ac83330074008801700360662056c2050f9e072c0f88011002e151c02687bb0f6a339414e834d068e1ecc3d787b703be02b2102c7cf078e005c03f84b90bca16a42a341998f7631040cc87ac83f719dc3e741f183ce1f241e7801d0569079e0088017009e151a0f1c3171c0d073e0f182a8808f185402341cb855e0dd20e4c00f19f507061278c7c83530f8c3fe40cb84aa231a063c3ed08a9026666d8c5a808f031c0d488550196011c0d4885906d602642e485b903820a641cc83a3064a0c8c3ec821903ee07e44008c75109d06a60d481c1819602641cd41a98472032a088c1c90fe21fac0e787e8818f02640658327008e031c0e08858818f032c19381a90396153c25c85e30196026402383cf079a19a440985cb018e04420e5c0cb013207020d4c0cb064e02642a780470352102433481c186d60e620d4c0cb0132011c1ac82d30a9e0c9c00e80110b9619a41ce8685056e07c43f781c91c15032e02385c907460e8441481a9100e032c411854f103e0e9440c85cb19821e6a065c5c90352201c0238829019628dc3cd41ab82de2dea065c5c90eca2094332881d0352201c18782c5008e20a424b84a70952206c3f3879b0196172441285db0eca1e8c023882907460e843078cc106e227c42b185710b7a1e941b081fb0e0e0ba43b4874718e210a440f85d5103106a602385c910521d941d183a10f0620942dc8665103a06a40d58cc10e8506ae2e485d90bae20d440c41a98b9206a440c88250eca1e8c023882907460e9440f85d70a1607140f381e50ff61f4c10281cb0ffe08542ba82990b2906a61d080b509021f5204cc0990b921eea04cc343079a0f0404c843b0352124c0d4801b002206ac05c83c100d212ec543843481330d0c02381c105ea0dac1b28099102e173419f8812838307041a18327072d070621e8047047221641c48343064e004400b801b055610e432982b103820a12158c3cd078e05dc25842ab879e0ac41558d5d087b011c11c86f310b10d0e2e487bb0f96011c3b28665086a1f3c1a186f30f7110d621a81a90f5d10d600e8011002e006c620430d86ca1e52023c0470f9a1d9432c87ca818f0c6c1b2839881330f3c1e682ff06ca0442023c6390eca1fe404c8613008e10ec165843c808f1d9404c8613087620cc4078435088220ec3ec8821061a300c66387f3109e011c1d480c68c27215c32d883e8133153c3fb854f09721fe431c87650cb6026441e843b087a))))) (q (q (q (ReplayFast.packedGroup 6 0xd9c352826d187e16641af8c3302ce13140cf41c38b120a0412d820d1a46080c0e1858f0afa0fcc1e58cbb146e189428544239ad21a7c3558dab0827057c5c6427f9a0209fa206c24918c50fe66248c5d18c631421fbc41116ed0f4e5938c51173205bc02043d1828e328a1dcc24f04922f5213fc09b184209fc04d8ac91c16026c272824f16360ee461f8283098608a461943b98a52161c314802d05ad072616a8141039109fe04d8c21013609fc5648e0b01362c6c6158c0501360d8461f8d690d461ae434f84e90b0e27b425c8529028e0f445ae8b8d0c660ee21e8c14708220b54051808717190ee661983f3007a0b4432282071a321a342fa8a22807b05dc01e40919342024400f428988220b540e4c785014503de01180f681870f640e4409b813612e414480c286e7131c734411387d600e4089409b8a8e0eb404d8d0115a9077e02a8ad4801f0f54130800f1ae506ae0b381aa81370dcc04d83b903bd08660a0821887730ea4124806100721a7c35583ad18a227945cc42d787aa155c16b848a8137151c06183d501350e7661a8d6086e708a4061423f875a0f42109c4e51476269c081841f0c52344a09ec17d0eb1038620684130425036e25f8ada81870eb46248547047e030c25c80e100720eb409e8bbf043e2e6406d8c50827b162401c83eb0a520eb409e8dd71b1e1a7c0b386ab18a228541f9826d0afe080c69a435382de07a211fc0c30a8e0eb47028ad48187030c0efc3ad1819044e0af81e881c3030c1d68c0d03be2c9a061c3d300720fac02c8529075a0fdc1dc8c49073a382c1228d69075e3584353869f0d4629a4136827304de1b9c38b86ab0d7236cc0a380c316d2041c11f8b9901b6314426f835f05563174379835301e6044c65240c3828e29a41228a09140a0b542088373014603840618007047e07440c7820f1aa908fe0a38529177e29246a1823f18a20cbc1af835318b90fde680854687a70eb459383ad1a9a0f461d78a68879f28dc03143cd8d9a2f9a1e0c3c114d10f1e1788e8917510f065f58c0c87730eb456a43a9875a2c9a17dc2fb1986335a1d1cc9f05f10e862968512873b284c13682491ac10e660058b10872b0f4415541a18c3606821c7c41f11590e261cd88a086f715dc50942f58a5a0bd2144c3d50a521624140825b1a0e160c2e089a90b9e080c0e18288835f0f540d7437789d227ca1bac4e3071d0a26140820d051235b213fc5890502096c44e820d057e080c1c483930b1e15f41f9860f0ca101ee043812b0145005612d8d09199e09fc00a807f00f6355c1e5437385aa05040524219810e08621a6c4cb027a328a182c34d05490be630f82f91a4105e60bc830486d71a7c1f980390d561cac03a8db304da056c2bf842712590d9e267828286bf14a41af4361848a1324141435b848a0a0a155c0390d561cac03a82ab1b650d1e130806c868b007c01f82968687114425e89dd10dd0c5e10183168333021c0cc433d825621c20ccc12b043101de0cc807683e30a4429a81f080972584172804b0b3e00546164329805206fc616859f0b5a141c1da432780420f645b0432396620884538431d8f02321a007c00f03c9086601c8218835f31dc0d78d0314210726130852f0392369218bc281041a1bcc2be4313829238ba187ce9b1b790c260a48b7885fb092c09988f885eb119411e42878a6a0a1a179c6290436105a178c381070a306a01ec42f00790bae003857285d30fe411e42b787e638d469b428987e60a2415b42cd87b214bc64b42b787e638cc649823c856b090c16a861d06ad0a160138cfa80b7016c6e340fd837e382471d8e7301f906661f9828482e706640b942b182562dea0e5c1cb0e710aae0ad826d0a2100460088bb68403004410040438022010a066c0110199029e00880a68553004464d429d8022399a148c0111acd0a260088606850f00446f042858022368a11ec01107a5076600881d8803f004400f409b802214a401d83f70f220a441dc8be31aa2080c2bf85850b0e0ddc255809a847727e45e54239802200ec0df825f1426322c14442298022169210cce2513c908562c58448840b130c2ce8d3f07f907fe2088d710e421cb42398a5f0a3a36ea0fec6bb014507ee0518003192107d61b98ce9052d07c6308823c83d32ec454941e79a0208da0f2c52f1b49077e1438203199d072e3508196834f04ac211419987a2226a0c4c45d1a81046e5e88e7d17a504460a381f481e714bc11f40db82de0fbc0988d8e81a7187c23840bf8cba198445c40b59ba23672057cdcb035102764018e42813700443068d1d0ca1025e12f855e80d309dc2d587a88003147c0008542809b0bc417e4047826e049459d401d8dd22b0a00dc2771ac1005e6da8cb1093d00463e480170022006c0f387bd0972011c2e887ed042a005c0d38764803710ec0ef40178022011c33e87c88023025c3dd801d0022005c00d8c41009a011c0fe866b03e101360268047013612243de83a307421d94313862100d21edc18483390f720b346ab8cc10b6a1ec43e785e90bc61efc07987ca8137013402383cd07821ebc24685d1017e1d940c48069808e0134310862707460e8416585b505e616bc034841f03d101a61e683c1117632a2026c04700220f0404d806b00d20f3400e83a1002e0f1c00d8c410f92154419487930f96) (q (ReplayFast.packedGroup 6 0x12e400681ed075a2ab20f6c3e109860ff439c86a1075a0ee403041dd87c2130c0ee8201055907765ee8ab705822c1a0c6c657097200340488043031a07741f181ed05f62c3c5408b2f099217f217dcc1515ca09dc179cd690d4e0b0e686859c83db0f8c55981ed17f1077660b8bfd15ce31941b08b34831b130c1f08091058606340ee85fd1505077653d80ad1619063616180910cae12e4006818d07c20774102c27704090776161809109860774174c3ad15710b0e32b84b9001a0f841618a7903da2c12161c0910cae12e4006818d0c760f84261829b07fa1cf43a982c317b62ac2161c4c305360b06124828285370eb45ea418d87c2130c021818d05360ab658985fd15090a6e021820195d2130c1ad83ad180d06361d68be88123030c1008ad50402010c0488657097200341ea8657031a2b942618ae90c761a0a11ac04318b5080632b84b9001a080470541dd849e0a0a0c6c60b0c9a334c2984091831a195c25c800d0cae024204dc4bf0c3a026a0c6c04303ba06345728de515d1077632b84b9001a010c0c681dd18da0f8c0f68bf90403093c64041ed89920f420eecde518d20eb40568be8831b195c20c864d19a6353c2cf84490bee0b0206ec2350eb62972056c24f18c502461fc8e0b049e2b52015c4330e0219ac3318996801b02b4021800d037e018c12f8a1306da326414b82ef03ca018c30480910f1a00aa048c0630c12097c3c685af03d900ae0158090815b02b41ea80430a5e373417440ad801a02b403186090f1a269422240ad84ca010c0068cd300c6284c30480dd015a33243c681ec81bb018c30486310b8e1192006c00d07aa14bc12f855c801b003406e818c837b226445a833f112d063640180431c86284a06ec5c50a8d0036156825f0586010c0068a130157033c64c400d80861564282800d199634c2006c2c30a8e009414d80430ab214144ca82f303ba018c509836d052e0c0418182ef037a080400680a9015610bc0c680dd18ba31bc1a18c6a85e711ac2a342c39122151a14dc5590a0a0b0c02185590a0a337c17682ef05350ab61ec82691c810a76186806285370a5c509419191d6064446541a184960682089c127022508a6229822883cb0f540f2423989c60bca066c29d0471003600680cc85270f544e340ad855a02b2120c0590bd902c601280b0844b010c36d41db8086156a0c3c029076904f602c829a802300440c640bf828e02fa021c1870972010c29481bf04be270205fc133152d026e0a38532812f0fcc19684df09621d64739409180c6205421b404f87062282021c1870a5202fc1f9809b030e14a4021809703b6010e0c38043044a151c02780bf0876154c1cd83c307e6061c26f8d39027a090419684b11ce5010e0c38547009e02fc1ac85550bca192c3248887012211ac048802503ba0c6c0218afa844b16241328558809f02fc1f981870a52013c04dc5870c8a15ec21d404f8a8e061c04d804f044a009461f841b08a908960c3843b009f013c2a681db830e02fc1f9809b0a5208f44f68462809f061c2a380bf07e614a4719857b05f6192444380910a8e061c05f83f30a5238cc231804f0aaa08f2027c3f30a5238cc027410f97662eb206bc0d7064203fc57d40bf830e097c05f40d9897a30ca05fc187017e161c2ac80d90a520f2c71982fb06b219044438293021e0246012822503b60244739410f830e0a4c05f85870a520f2c7198559009f0bec012804f063e268205fc18704be02fc1ea85290abe043c1ea8529063a08f2087c1870a0a140c04d810e863b061c1ea837b1bc5043e4f68772817f061c659810f0a8e10a40c383cf017d0906012831c817f061c01280bf087e10da05fc09b030e009461f80bf0836061a087c09b0482061c1e7809b0852061c2828547021e018c61f847f044a02fc1b2839688ff02fc0318025061b0c346ba410f804a300c66f8df1021e34aa202c3830881033620280cc86b314a41df854d0af509061208359187d10c65f88b5c86b32b246158c6318650a4e04d829318410b0e1ac8c0305850336066843085ff0bfc2d3811d00c5106e3c18436847708ec23f848108362ef2244c1ab17ca2bf2231c4630e4908ee11d87331789120626384bf177511fe26789f909862f1a238cc5117322c9c5b48a6916be2b52235c0251ae902a6054800d1b51119645088b30cc222da22ac7dd017d112645a88b30cce2282220c98513060cfc4c6443f861a018a21ec06115b510ee12f855886771b1c48789170676244205fc8a7017e270c45144399bde3864256820687f30fe456a4437837e097c0f9442f886e10bc5714437828e04bc5d140db95a2036c56944358c8a13843464433932626443308986885f04cc55040dd885e0d2c494892b12660374469442f91de23ec47680dd119510a66f581868477133411d442781ce00c44e64423804e0f64035435f964e18cc628427f84922f620e1c16702760dca0c3c1c30a8d01f60c3807c838735340e14229824e057c1f784c10be6080e36b86d50d961aac70a40f781ee0c1a0c5c18b19c107f609f82d50b3610440fe4191832222fa0e1c1c3013630820e1c09b1636382c04d827f0386080c60282611766090c1c0835f185608a44d48ba5030a0e6c4b2435f899613645c64203838609fc04d8b1b180a382c5d98ac9048a35a41c0813b0846) (ReplayFast.packedGroup 6 0x13d2062c4951d31027600a8c5081232e2c4348424800313fc0008d25058a0b240ea408b85d633ba000c24709fe000201ac24d0a3e09dc1f884a10dba32443cc87a9141e0c442b581f909da00d41b18caa809f057c4b3404788d2069200ec0431879003e32b800d003a011c048800f177a302c1c3839b07b209846d6898104862fba007c657001a0244023808b009e133c06283d90a5e098404e800e8117003432b84eb009e133c0628047803a003404583d50122099c0378047177a2d9c1c28bbd026e381453380e7172e03ac0cd8bbd02be2c943748c1e81d71b5c35b8d8d18f62fba023c0910116007402180eb04ce01bc7028385008e080426783ad03521cfc36f81a314b6039c5ad40eb801a2eca048c01d01223142056c3f11b41024600e804f015a04ec04840ad803a013c0218c6d015e02461d68ac68117003432b84eb047622aa027c00d179a0076027800d012203ac00e808b015a195c178839b0c760f54021898f0c16193466985570b3e16b43ce40ad811618ec1ea865700860b741cd82f1131d022e0218c11070e195c1c4401d81d60244263804f001a195c0218385003a3814133806f011618ec1f680ad0dd22d643aa8b88815b099c0378043177212240c2818d02f1022e0378a6d16da04dc092401d84b603ac02780910116010c0b8801d02760f5432b804305ba18ec26380ad03162562056c0430159022e027809101162b520c6c3d505ba237c0c5c4851c8105e6244818502f210644b7408b81162c9a0bcc489030a25d20b8c385098e2b6409d805f0d4a16647358161173903ae04884c7001a195c27580c50122013c1c2800d0cae13ac263804302e20f6413382dd01d6313431d89890e522c8c0b3818b12e903ae32b8043070a131c075813f1c0a010c5368125824a1ca459541718122013c624817107da18ec2638451027e2ffc3a487510e5e1aa4252816702f2007409f8bff0ea21aa46eb4179827e017c53f4171898e010c6268ad908a204fc30e8532824b059c7158d9b06e503ae31d8204812300345df804f801a024414c86570736013a04ec4850ab9024600686570086024404e83d501d60ba45d9812507aa010c0b841258c760e6c178898f0ca6332c3058cd305ba0bb42ab8daf033903ae38c809d07aa003432b8043024a3814133806f05ba03ac31d818d070a05e44c7816102ce0a7c4648aeb01ce28b20c6caff09860f841fe87370e5e29745bd40eb84ce01bc70283e1098606341fe87370e7e1aac36f8385035e28c40758af2835f059c7158373026e28e20c6c3b3148d049604e8091001a010c0928aa904b606320cec385088106361ea863b09860f841fe873d0ea60e142ff866c824b0f842618aab150a0ff40b3873f0dbe0dcc0928a9e82f325dc0c5898e82e309846cf83b314a903ae0738e5a813b003432b84eb013903161cd82f1130d02b616e8992813b130c4554091801a02441f084c300862f4c09d8ca28117070c09d8ccc801b0034628800d002b0eb4619400d8116003431d8657008622dc3298ccb0832193466982ed00c6167c1708404801b0054606808b0c76010c26180c503da0314045800d0cae010c056809d0766130c31d83ad0eda072c52c40c58766003432b8043002a02b404e83ad149d02b66f2808a812318ec1f684c3012102763298d4f02f102461fe8ca30e721cf4350875300c20d3c1a4866c811708d40458043013a010c06183e10986024204ec3e10986027405680c5156e227c0a68b83067a2d3a062ccb3075a2b32056c4c307c2027405680c3156d02b66598ae10c3a0d0c0998a9e813b06741fe40918bfa2ba200ac0150019022e0068043002a3062006c65700860244062808b140631545928c0b001a09dc5f783830486036c569809d00aa110c533409d9816195c501800d17de090c1c1804304c2063404e89808117030c06282ad058202b40d7817114fe0e0c161827504e209140cb86a70d3e1a8c68686b915120a9c1078af700ae031c64283ed025e1f1c29280eb02d6022c22c40eb945e26ec4df818f0e061a4c35e82cd15de03ac0a580ff11890b3616a808701c2028a161c2f314fd05c606282ad058206bc1f6827702e20e0c1218bfb02de2a620d7c657058609dc1c180db135e003455740db849206ba056c2c1055a031416680db164602b453f40db8c76195c0b88ad101b62f6c3d38d7105b62ffa0b8c27707da18ec71b82451ad238c46b086a70d3e083c1058d0d0efa1aac15283a70ada283c1be85df09de145c0b88caa859b0b040628657059a0034557840d17d90b364ff840d135d0b0e4de800d16050b0606280910cae12e40068abb17ae093c58580610d3e0fec5c242ad818a08d213fc2c30e7908061d68c3683db195c1c184e50409072e3118bda818b030c062418d87b2098429782cd0aba351c304878c818b072c57280910cae12e4006818d0396010c63680c5166609dc179827704fe07761c181af8b260182062c18f17b22c3c55e824f076606bc5aa8b8705aa05040cb86a30d721a7c64286ab0d4e1b9c043809f014603141d281d7038206e436141cb8cae12e400680910086130c1f081dd03da072c2fe8201150508164c98419130d08061f082048397010c0488657097200340ee81cb14f60f8426183fd0e6e1cbc52e8a94839707b41f084c303960ff20f6c0910cae))) (q (ReplayFast.packedGroup 6 0x28ec4d383bf1a72174c31786031abe05f43ca802b1302266406b4041808200d2035c06b01362b5c6298c2316d608645cd409b80d600d404d80c515322b4c0cc8ac2818b026c1c180710202032c06d8a1f0d4e1a7c07d826d0e2e1b4c19781a081372d9c5468111167101ae03580350cae031462580350cae026c062c0230216320a04dc06b15a23074623810100721a7c35589e5172901ae01a806b15ae314c228809a80d700d430c84670083195c0cd4035806a1d2c0764035806a030c0208d5301da13dc67280ed008200d4270806b021601046a9809900a609dc44a89d7193101ae03580c508bd00d6076874b01da0eb460280ed006a39c206fc2771ad2329c34f82090d5601440178c90806b03b41d68041006a010c06f80771aa6026458d814100be1a7c3558c910006050402f86a5193a1a8c35c869f190a13845c6852f020a30ac22e862904920b5a082c453117a104470040df808203b41d680350086354c04c8b1b04260eb461580bd875a2e346f981310d3e1aac6428c91005e000c65f8c7304120cbc4cf8063077100d601a812e80ef0eb45ae403581da117c076874b01da0eb4564824d00c21a7c35586a70efa343407683ad0082137c08580771aa618ac6158b1b13d227ac4f38035017a30f41df83c50c8a037c38d8189040e05da05ec9e913d6279c2168035187901de076845f01da1d2c02084df01da02f41d68ac908ce0f6c126810507e62a1c03280770d4e03d41bc83dc820b00cc02b8d210776041205ec0bd025f338c07640bd817a03b40a5812f08ce187c0cd414b875a310a097c0ed017a0eb456780bd01da010407f8497008a092c03086a10e720eb4049818f172600cc618812f07fa052c26988c4817b02f402084e1092e03fc049818f008a218426988aa817b03b422f80ed01fe39c430f824b00462ad40a38d21111a22d435283bb193a11cc20489fb00a6359405e4105875a30ec1d68e85187903b660680ed01863174076805500820414624894d1aa606b430a8b69184231645938b99049601641f584531bb60fdc04c806b092906b6270821b021606ec345868f0c8e17d40d641bb871a0e440d6ca0713423842076cc0d15aa092407641a586fe083c15040ed808203b411a8d53164e006c61041798c8a13841f5817900ca056c34f83950ec103b66068ad5034a09240208d5318b603b4594801b184503b60208d5318b6137c0858497031e00cc593851f049203b408f80650d4e1a7c686877d0d5611f43d489e3006903b613b851f049203b40a08061120e23d468a86a7046634343c4892081db0114076812f035a1ea45c441ad84ee092435686b119fa34341828a6e81db251407688c4834b06940208535035a06940208d53183631846278c2715b62cb412683eb06d610f20d6c53507e6354c32282d1040e0a3c0d6871b031212e40bb41ad8c8a137c6258ad1181227fc60e8b2305b606b4126894102b605e20dcc3eb055505de0bb84df056e0fcc21c8d190bea10d20d2c0411aa60fcc23383db01ea09b4145828f097206b456d870d034906b626f82b70c8a01dc1c8899d060d03b607684d4834b309c56d8d61165903d629a80f50da5010607480c3008103ee5958b9d07f6315206cc35f1731010606c874b00810366074804101b2339473884b9047213e427486291476042c1d68b8d18662d7412484571ac6069407d8b1b08120cbc66e844d05ee06f206cce7100861d341d68c2b01b20f420cecc2b186612f405f8ca2808303a40208c5c80ff091400d40418082303456a84e907aa18a451d821b0216287c12484b9082e0f4c27c803b138a2c64204848b089a0f2473181cf00fd0106274810b033a055c0d6815b13463034124804083472c641ef8762833b3144011804319ba0b6c5938ad500be1a7c3558633170a2e243d48b9c82f3349c0324011871a0042082c14901fe1a0408240119a7a006400840e981d2338c0748c0c82230fec34f8b5681d303a4088845e816b131405a41118a8e0674088874b01d1044604e8111001603a40d18178835f35ec61e41a9835601ca0d1c4e300aa068c2628167030a25c20d1c055176505e60bc819d81d2002c27b417981d202741258e71075a018434f83fb171903a662c809d02f20672071c087024213fc16a857319de0d440dc81bb01d2038c1998331059a1a4a00bc51f002d06760058489030a22020bcc19d0222027462e81a302f22b7456a41a380162c9c02e824d00c21a9c25b869f00160fec23884e70296269c51d841f020618dc5e782cb0c2a19ec4fe8d4b035a0e34537844708722e720cec00b164e044404e805515aa040434f83fb173104961d48b14816b02d43b64111824a044422f40d5821613a45e781ad036a0e344d08afb03b20354739412598b204460628125022101ae014825d037e21ec565853500d605241df8c2d0de6167c2bd81868337143c45a4179878208ac1cf849512f10446088809d1ce20f841d681790be1044656a8c49013a0934030800b00ae1a7c354819b1842093429085230a3e0edc2288111049a018422886a5193a1a7c39586ab0d4e1c5c0a3861f06aa11cc207840b164e358401c8db304de126c1d585df0a29066e22883e715461cd20c6ce0b05aa2dc20c5c2ef052d05e625e8c2a8223051c449811082e3059c37d41258496097444640eb87ca) (q (ReplayFast.packedGroup 6 0x458089b713722bb41c080c30ede1dc435c86e5166e038c57a4001800209dc1d683e307022fec0af8b7c80e70eb428f83e317aa2c245a884ff0186273c3b5876f0d561ae43728573011600140c9807282631684097c87d1345049620e8e80807b00f42d040978b42088c01289a504ae22bc04b411d844600944d28257147e35d208ac2510c01044659084b3041904260068bb2820b09441258bd481ff2b240cb8e0a81f71cf46868c0504ee2afa07ac3ad0b42381456440ed8c7602fa074c3f3037e09740f840df837e284c05580cf01b7062c69740d987ae0a4206bc38101b5035609a80ae81a314bc5ba40cb8bba177c2b740c58a720e2c6f382ba818709441f440bf8b2203a205ec58d0c52346c271855d1cc6086c24584f3074102a66b785e0810318a42c68080812f280471c8d74810314bc63f407798de29945b94051892a0e7c43f40479cfa09dc3ba840101c9010630f803589fe36d401a872707762c7201ac69b1b69004609f84c1002100b61348d81004a284c0df80ab019e054c05483448023059c2488d9c801b003467180108057114c0988e0d1be50046606800d801a004402a8e710022077c006c00d0056002c01d81090346284a006c02b004a00440068041006a13dc008800d00fe00b401a83e5008600ac1d680250972117c4f6810b008e1d140178051012e2e340888c32808f056c44d8882808306fc25c807f0b22139c0204035805600440df8025001a12e403f84e7006a1644020c3d50a5e097c509862903b6361406782970a0a140c6ba830305de1dcc1718d2e806b092459380610d3e1aac6108db302b61c6c628816f173100ae0088055134600ac01a83ad077201847058b190d4e1a8c72582090dce1ae40208b5c806b004401a800d00fe09243148a3b0216014c1048e0b143e019435186b90d4e1b9c5b4804185aa07241d281d680670b540a0809e80570044019802b007b0154738402b806a00cc0158011001a38dc1d6807f0cae18a41dc8467031e382c51d80610d3e1aac3538d0d075a2c6c4f58c3d171a2d741418a0f04ee38c46b1816902da0c44105875c806b00ac05e4033802200ac02081de8057010c230801100860154068809a802300ac0108cfb001a39dc0238e610056008467d800d005600442c8804700ce01dc2088e0b08be13fc2a08db4802332d41e183bf029203fc006807f004200f42748d3715960042015c9a30056002c02180471aa61c741d6819c805702040158e71008d00ae023802b006a00cc02184f7004a0eb461e8b5d145609246b5899f09f208242434033808e0eb43a7803308bd00d6023802b006a010c1d68b1b075a051c55a869f0d46382c66d8b5d0d561ae416a841103f502f62c8800c8057011c1d68c2b0056011c0218e7109ee02f466d409b84d60e7c327402b808e398401580468067051c30f8ab501360e8a015c3ad0e9e0eb401980bf1ce200ac22f8ca308d2026e1d281d2810339840234035875a00cc738845f0e9e00d42f84047808e3114023802119f60202033c87b1af60a3c04d403d801a01fc2c8810b004212e40a4806701aa00f204dc09b02390206023800d00fe042c274808110f62b2c0a483370137167c2d68507030d02060238081189100f601e80108103042c010800d0b2201fc04d803d0102114c5cc403d801a01fc274810b004214d425c8cb502920c5401e8d39179e05f45118d3d15f608bc112409b80223144228808196d2051462c84950c3e0fda008c4e902920c545e78011036901fe2cb80430b29011e56a8047008600342ca84e900fe042c1248d5300c21a9c6868e4b163208241538379010206ca03fcad5008e0924593804300820e746104047801a16446a6804715aa00342cb82db04922c9c0bc8c2080d7125473c404795aa312412480610d3e051c06c4035892a011c0e9402b828e01843528c9d05f2118200dc2490b6500360068ce3181a003600d8043006a0034015806b1aa60eb458d83d519b636b413b83ad00aa01fc55682430b3a1bdc37a86b70dc61aac6488005000631dc5458a9705aa15cc09584f080ff09dc1d683b903b900ae00d8043006a0034061807f004a354c015407f80d60eb401a801b001a354c021807f14fa2c0458b8b1f0992026a03fc06b075a00d400d804307ca031403f8ac5155a2b346bf827704fd01fe1d6807f04ee032c1798be081970f941d684c9110a0d845a440c5804603fc73883ad00fe037c5f083e5075a13241b08ca302622df203fcbe906c230ba035c01b00d600d40068d530036010c01280350057195c5098063037e097c26f80ab06e207ac14e8783005501ae03580c3003501ae00d8035001a354c0218ad5008304946108e0b00fe316a00dc0c5008201ac671801a80d701ac062c45f0035026e1f185fc80d7092c00d8e71003608dc1d68b1b0036018435384b7075a00d414184c318660e0c39d80db013209b404d401b981a316400d8041806a015432b850f1415006e00d8237164d006e0208c2300d62b5c1248d61003609b462f809b87e603d2020cad5006a195c03580410706092c30d819b08ce125c0c78045143e019435384b71a1a1c5c3a9873b0a8a152415382a506ae148c0e681f704e60c2c10b86eb0dde1bc43d0875f0f2e18fc2688de90cdd01060358023006a137c32b83830496186c020811518ee) (ReplayFast.packedGroup 6 0xe04125806901ca2fec37b86f502ce059467e86ab0e6215145308d891922190c3cc84fb006e17ec3b38516840b1ea42098a0e840336c450d40f7941a095c07b40c58446031202dc05b0d5a373a0fdc12b016602f206dc52f04be018c50981bf1b0a0db406d41f989fe36d41288e8a83c3114c0f041f78346382c020846081c7094407141f1828a0a220d2c243034907ae1c181ea83df131c73f412589c60492068c3d901a107b61f7835283d7051415a41e5882211b20f0c3f1048103e601180f883bf285408741dd80ee2a9402741db950e07820ecc1ab02d1075604380f483a705d423040f78a6e06fc0f740c5837e095c64580c504fa09ec07b40c5837e095c062400180020f020e7c001078d07360008e54839700044a641c9800239920e1c001142d07060008c5e837b00044e541bb80022b620d9c001178506be00089d2835b000454c41a980022b6a0d1c00116d106860008a6a833b00045f9419b8002308a0ccc00118a5065e0008c60831b00045e0418b80022daa0c4c001181d061e0008c1083070004604417d8002312a0bcc001189105de0008c4e82db0004569416980022ef20a5c00114cd051e0008b66828300045b6413180022d92095c0011469048e0008a8c821300045b7410580022d02080c00116a503fe0008a6c81fb000460540fb80022ea207ac001173103ae0008bba81bf000459c40d980022e6a06bc001173903560008b7e81a700045cb40cf80022e52061c001173d02f60008a3c816b00045c440b180022e12057c001177d02ae0008a56814f00045ef40a58002308204fc0011839026e0008c00812f0004522408b80022942040c00117dd01de0008bd680df00045fb404f8002292a025c001174d00fe0008bec807b00045a5403580022aba010c00117e9007600089b28017088c1c740018002010c66d800b003a00841d685a1053200341f18c2b069a2eca005c01d00420eb42d08299001a2ecc0058c330ef22e32005c01d00420eb44f685a1053200345d9800107aa002c25c83f508ba101c17a823d007a14ac289847a80431684005822119c5007600085a11a0239c2005c3ad16360eb400e80210016000412f80350b42002c0128071000212e40218a13037e02ac06781eb052e0c04181803f014e105201ac5a10016009403880010086037a010c021006a0f94025834d1cc1012e01080010016099401a83ad09720f5405e813b015e30fa01ecb5d01aa30fa01acbb30b4200342e2800b807a002c027803500960eb41f2806f01f60ff2037c4cb1cc1013e01a800b075a2f843c78b7c806b012c00583ad009e01bc01a8c0480df013c025800b053609dc06b404f80160f9402782771c1601bc1c08243174a2fea037ce710016382c027835d04ee0eb41f2838104862afc5fd86f70dea343435b86ab0e7a32441fe8003032633bc5ae404f8096338a01ac35b1ad20914353869f1a1a1aac01a404b80160eb4025802107ca0d34615404b8b420004702800b075a0f9402583fd0e721a841d680fe809700041ea80811929008607a80008017002c5d9401582820052005c021001500f61d6801d803a0002010c03d00421684085800d075a0f9400084b9043e2c6452482271cc2012c6a289ed08de2682025c3ad086201da010c5a1001a01c400084b90b1a087c010403d8b42042c58c8a49011500862d0800d09d20e4c2b4804b06ee1d040008e050972096c15f8d0304fa26846a2815680170084027809701362f34005803d175609dc5e4860516f5002e5e680010a5e098403783e50002076c5a28e0b1756090c27c800a8137013c5544097809e16840008e051551012e2d0800d000212e4021804a81171684006800100e7096c69182af03c9013e2d0800115360032025c58d082e0e4c3a086550b6100f6000804317a500865d985a10972087c0064001875a000461d401585aa029404f83a5000e0702000c3ad0b4208dc58d800107ca00541268021020217c4353869f1a1a1aac0258b6306ce00d426285a1053200340c183ad19b600944f68c2b186600f461f404b8b420a64084403d81fa1c6a01ac277141e0654152402180020054126829900ba026a00acce3007a33940008015075a05d45d98c3302462e3200ac1751766294c1d68e0b19b6094c10a8c950505002e5bd812b010e18cc2f086e10d9e15cc35780050351000600085a1046e39c40058015006a00841cc87ab0e7e1b7c26285f315f1008601a80011ce2002c00a87ab0e6e1aac0b38dab04da0eb40108ce3016a06ba01ac0011ce21684005810880431684005800d046e005401083ad030a01cc58d402182121682005c00b009e1682005c5a1046e012c1cf80150016382c0108045030a2ecc0398035064501ce0b380508097005401e839f0b420c4c025404184a210440a280408097382c12884950b42008402a8b8f04b20f14085804b12fe063416a84bd01a62cf2027cc2504c602c2005c87d0b4100062d0804f001a00040058bb31cc2338c1d680eb1635013e01e804f1ce100d624a85a10c3e094409f8035081210441d68b5d020e27ec029877b1161013e1cf84951c16094412c888a807b06fc04b400188ba00041f980d91ce1000601e81311346336c67180010016092c1d6825d0b222c6c5d983ad04ee25ec5c681f5009d000600583ad0a3e2ecc082835d00e6)))) (q (q (ReplayFast.packedGroup 6 0x1b60ff86ac80cf00f40148d170101014e230801504c2119c01480530846054a029c26107b201b2028c2771c5101266598014805b3814016402f8d2a045c1368078805300a40178ce480730944293402f8972087c2a340298532023200ac00b1345004e01480da8017151c03980531c16002c0bc80a50072014402480130192005427f818c8027014402480af0026041c097810d005d0056028800b007200540be820101d50056028805908a201240c68e870ed60052028c115025e12e410f809c805f12e407c8a4908dd002e029801307e204bc0058107187227ec017806700a1014e0098107025e088c029400b80160872009c013034501be2288e3e80c31ea405540499bae1a7c39786ab07e2039200ac51f04aa323a009c0150092004c356404980e600543d4806f040a043a00ac0010132005403780ae802b012400a8d0b0d3e1aac1f88e0b142609b450a8af10169012667281c5002a093c16a813500de024c02e807102a2096c47382df13ee33e418d8190802b005468586a7096e018404a804919ca382c71e802f012601d204ac0610072066a03ac11d1b31018623083f11a161a7c35580750d4e12dc00a804904da38f46728e0b004a088c07b40498a3e094c1f44015802a339401880490d3e1aac00080b28093005403780611a16084a00ac06f015e012400080e71a161a7c35186ab0d72005404c83f1143209b47058a1308c10126018806f00b203041298a1b19d613fc353869f0d461b9c34e86b9015e04d40738049012a071a060c06f015e000404c80e70062342c351869d0092082434f86ab0d4e12dc354813500de0174022809307e2147c09e8a19089e09b4705825504ae06fc506886510be0aec1e28159053e0c94092854309f20302072c4c108a2059c29f85651b8502e600081c104ee285461d406f81720394039827704da01bc01880590462339434f8d23036e075434840e580de00c4064c00108c2074c04c85c319c902e6037807307e2286435686a1017237dc23040b98086026403783f1059e2862059cc91013101ce000809880df38f40068b1900e605d402e820900de024c02e81db049e1a9c35181790dce1ae40f8406f844612e40ce80b307260ae4037821f001d02ce01f80d5021612e4049821f010202cc25d8157036901ce08584b902ea2c642e2821f149201cc127809d1ac603d2039c073033902a600680fe80d704e4035408f87de04cc1a9406b824e037a000c0a50086000403581d3011b00342a3406b800203bc0574067820e008c26b841f0e2a0462028c05d03b20af46c7400180a2010c046806b13461184047806706ba05240068043073e08ac000849502f20444472408f80ce040c14a8149004e137c1f980430a6a03a412e8d7b037e03241e18d39051e0a2c61686f3095e12d418785ad1bde32e416c81f2811b014403589a300ce05240138043020602340478461001a019c0818179013a02a405c808501ea04cc21540a980ce052c04580bd009e039409984ff010a02a473c408f801a010c047819902fa068406c8031026636fc4ef81ec811f019c0a4800d02f2187c29a825d1af606fc526826d05160a3c61685a7061e1024047811301a60bf407e41138062073430f83ef00ea1ab46b88473022304cc07a408f8c3e022c17e80bc811b040c0a4802709ca107c094808f011a179a05cc067017202dc20482d30222382c27f8db5048e05ea088c077016206c46da40e5809e13fc0458247017202dc20482d31b6a1c9c373800103ad01ae03380510612268a028c04300a203944d184610226019c1ae811109ba191467281790a6a01ac3b581b90149044e033835d0566044c06c817d033606340af83eb0072050c0f4411386ba02bc089824b02f2187c29a8206822702c404d818307d600e4089814393be016a088c1cf044903964d1805107e614d41408259022101460218050814f173c6c3850c80a3029c4d180e500a206640c680d9031208a40be4051815e0274159805102e21a241ff80b080a30fbc038818503b2060c1c0824b17f609b46bd805081cb01c40ec818501ca162c275823b0a1e25cc0bb819702f9039612c83171641029e0338cad1345019e0218066813f05e422880f5010e04b40b78c790a7a045a033c8271c7a068c03380a7025e11840ba809f01d6050c208832b0419027e0528d0b0d4a327434f86ab026a28546d9826d02b605e404f841102e60392053c067014e04be0068115815e0294077cd9101e9029e033846102ea02bc0528461014e342c34f86ab0d4e12dc6d9815b0e361d946f581151c15029e052809f80721a5c04e4067825e268c033846103460034077809f00960104075409f81de089c04f8041014d089e07783eb007205e40208c5701a90896287839b02ee2292077c00d01de02ba0fbc00d015d03be052800d04ba35ec136828f0516339450a86b11a1a092c1c082a111120824077804d08962eba033c9a307ae019c0cd8039050e00340c6818b0332365435686cb1b4e0362033c9a3001a02bc1eb828700ce00340388ba5030a0142097c12f1bd607dc0bc41d9974a076210dc137056106c60d8871e843302c40d3810082ef186c30f8176842f00340454215801a052a109c24901f508366f5804a84171ae46cb420784ba293444741978c3a065a072c4750ec901a628f827707e2) (q (ReplayFast.packedGroup 6 0x3cc65b828d0906230c4948319125d0046000822103ed003e0008221001a02bc0008237044200340028d93010a0aa4007816d035a004464286d5057a0584002837306ea06a2008c2bd08b5003e00082370442364c04282a9002205fc1ba800f01850046000823700020aa404e400f80fe003a004c00104423392003c001044200340e4400583ce00060008578800701ac067812102610006002801500e600041eb8003000e002402a814d09b61b642048615002e092c00182990021002603980af000601a4003400380060006000809c8007339400a80050dfa001c00184ff00121462001c009014a000c1d7804e800700240528015000a001c039851f0006004c1d7809680270f5c0a684db00521b62001c003002a00141ae8007034606043b24009800a21f400a4003800a005437e8e0b0012001422e801507ae04941ae82e50006068a004c495000d000e16a800704a2005429d8259073e25fa000c00302f2000465680148003000c0bc80070026068c00080090366147c016400982ce009c003801503460fbc0008137001228a40e1887d030e0e041258bfb04da035c45486331af21ad4370871101c60082004c1a3002a009c00383ef0a3e22a4004887d016100260048006804f001c00981a307de000401380ff012e147c45480bc804f068c0098001004e06cc71586ad0d96369c07a4027804e004c057402d87de125c0ec8b7b043631e2014c4090c2a07e2013c0070a3e068c1f788a901e9002613b8008802700540098027005200c40038001005a061c4f080b0805b00544d88026805301544d8808a804f068c1f7809f000d004e14c80070a76125c000802701da001c14c87990efe1acc009402780020a640d180a9034e035a008c6c1000e000401081dd19fe39ea004c5ab1b39001e00a800708c200141ec8009068d002e1cd89108013002c0a786ed000200240a0810101be0fc413b82430702057c5fd400980161bb4000800901ae02c4121838100a202d2004c2d5038a053c008852f04c2002c0a686ed07b201c40af80270012258c014896b039e0d2c314896c8013000403881f506d206dc004809a80530e6c2c086290abe25b472283411bce25a2013c2430702258c2c0897c802334ec68780d08017053c0a6811f0dda00040d9810501f62dec16a82770486021c713816908ba043c3d486ad0d6e01ec028840905ce073a003ce0b00921182002c1790007002c4d180030dda0012001c00700a60664008818b0822000c16a80d902de0f3403d4003800e000c0028027113e2a440ce4027800a000c003807307e2009c659826318f6062c02981cb039a03641e2819902de021c2e281a1006200ba013c005000e1bb40ce4007800600a400380730a3e000c00283f100b200b4553861f028e00f42288026802300145538002800f00140018a9118f60f14131853b0651000e057800700e603d40018052800f001c002807307e201640e68039020a051c06f806b0982010409580ad00060374356803702120f6413380108083001c01c810501be051c002807307e238140c5851f14862b0201cc1d9039a01cc1f8803916f62f9c36786d10d5e010450e8096808300140398e05027a063201cc1d9039a0014039803901a62f9c36786d10d5e02b40a58e05027a066201cc007000a119c01c81531c5d00e621384c1000e07ea01bc18b0342109c0cc402d80820204228851f00f1001e003813f015d001e00380ae804f1c2c01c4007804e0014233800701b2096430f802d01b2035412884ff111e029c445402d837a12e406283b0800f009c002807307e201c4229800302be080c029825903320614260863310f2067c3a48006804f24c400240118b1a1582003c34b054500160038073000a39f403080470ed607845bd400580a60044002828503310046003807300261ab467e8011004e39f406c40278002004424b8073000e004c357875707e205bc03780be802709dc5528a0f1ab602f400681aa80230a140024007800a009c03983f100b233ec0c4851f000e052405880fb0007114c28f83f100b604f400186d114e9001e0138cfb0312187c565807700721dac384845301610016002801100ee001c07d810100ce14ec02980fd07b201cc1f8805904c2004c6ca800303f9004e228814500d90046002800701f60404033853b00a603f4213808b0002119c038802c800b019c29d8007000201c4002801300e6012c0088053010100160338007015e01cc29d801100ea01cc13b80050dca1be455f400585aa0e0409f824300e609dc1f88abf17f61bdc37a815f02ca058c38986ab0e620d5c1a88c910196185c1638335000a00dc38781d1041e1c1203ac053028d019e0038ce500ce1dac35580b90d5601cc13b804703bd019e03980011cfa046c00880530331001e046846100e6025413b800d000e00c40958029042a38b405e400780e6025413b800100e2001c0098066800f025413081cb00e6324435683d9001a0fc402c8029039a01d400381ff01bd001e121807319221ac468686ad0dc609dc7168e27011e04ac003821103a20ce44f740758052025413083d900ea051a033c06701a9025610b8029043203f2046c0730a3e0184080802901fa14fc07e874904f1018600680731cfa1dac3558aa500c101e61de827880eb073403983f100b208540698aa5025a) (ReplayFast.packedGroup 4 0x3405780050012001c0088001044200340a880130002090c1248035003a0332009c00f000e047c02f86a71a1a00140008221001a001c0a88009070200ec1538209197d004611b8000801f00144d14007800a268c00781c50012092400380010442003465080650d461c8c35c86a70e2e1b9c71b801102f2004c16a81eb03e2104452f80a31226140427e80891a1e32dc49e893b0c2e176c34c81e28027001c0d14011800208dc0048249000e08840068ca100ca1a942cc86a70ea60aa400881050282051c00986150c5207bc0844013891e12ec2f980de802300240038001046e0924110800d1942019435387170d3e003c1ea86a50b321a8c35c8d0d00760b54008836f091e124c25d844f00262cfc0ad80a10105004e16a8c85000238dc02b8221001a00ec02281af036605a41f680c716f61c245c8808700f614940ad816b0066038404186bf04da069407840118002088400686150c52073c1ab400f8012092400380010442003465080650d4a327435186b90d3e321411b800f009600f4008817903ca0352008c2a917020202007c001046e0024124800704420034650825f10c9001e00289a301ea01140078179001209240008221000e019408380bb1b260064042869f190a00441c0823701260034709815d04920b4c531832f00c6))) (q (ReplayFast.packedGroup 3 0x544000818f046e0714003879f00760884154800b000a0f2423c8477122a004c488833b032a2f8c4674013831e013403e400f82f238f40038409000200ec0e2818f0006008c2108107001e01744fa869f0d4a321464e8cbf1a92055405b808501ea04fc229802b1c2631cc2398193067e2302001c18f0005002e16a81a2800b0a4c0e7800a8007001400080030282010c11b85468007151c20880f508ce000c11b8043064e00540dd400581ea068c23388271c7a000c2b180050812004c00ac45300be1e1c70786a30326082a009c467104e38f40008237064e268a008c01f08060242003c0051a9a0002002c0010442) (q (ReplayFast.packedGroup 2 0x405783af0005000611f800d04420002001ce3d000a000400182371c1608b44d18e0b001204ec1c08c350035000e0028e0b0006000411b82ff0199000e0028003037e0094000803b000e004412f82368007000c01f4005801e001420f80071c79001671e8001046e3404002813b026e048a002c18f001e) (ReplayFast.packedGroup 0 0x14a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22364 : (runProg 6 (evenMask 217) (s22364,get4 s22364 0) p22364).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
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
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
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
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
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
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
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
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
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
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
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
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h2 h8 h30 h34 h36 h38 h52 h56 h72 h77 h85 h94 h98 h99 h104 h108 h116
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s22364 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4408 u56 56),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z973 91),(R Z6607 u104 104),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u121 Z2093 121),(R (R Z7652 u99 99) u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z3118 57)⟩,⟨⟨(R (R Z350 u69 69) u72 72),(R (R (R Z4780 u8 8) u56 56) u72 72),(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u85 Z1178 85),Z6896,(R u85 Z1178 85),(R u85 Z1178 85)⟩,Z2368,Z3306⟩,⟨⟨Z603,Z5107,Z603,Z603⟩,⟨(R u91 Z1390 91),(R Z7086 u99 99),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u34 Z2561 34),Z3566⟩,⟨⟨Z770,(R Z5460 u56 56),Z770,Z770⟩,⟨(R u30 Z1620 30),(R (R (R Z7316 u52 52) u77 77) u116 116),(R u30 Z1620 30),(R u30 Z1620 30)⟩,Z2856,Z3830⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4536,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1026,(R (R Z6660 u52 52) u116 116),Z1026,Z1026⟩,⟨(R u108 Z2159 108),(R (R (R (R Z7772 u52 52) u99 99) u104 104) u116 116),(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3187⟩,⟨⟨(R Z481 u2 2),(R (R (R Z4855 u8 8) u56 56) u72 72),(R Z481 u2 2),(R Z481 u2 2)⟩,⟨(R Z1222 u8 8),(R Z6931 u77 77),(R Z1222 u8 8),(R Z1222 u8 8)⟩,Z2398,Z3373⟩,⟨⟨Z672,(R Z5134 u56 56),Z672,Z672⟩,⟨(R u91 Z1424 91),(R Z7144 u99 99),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u37 Z2706 37),Z3633⟩,⟨⟨(R Z802 u8 8),(R Z5999 u104 104),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R (R Z7384 u52 52) u77 77) u116 116),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u121 Z2932 121),Z3881⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4664,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1095,(R (R (R Z6775 u52 52) u77 77) u116 116),Z1095,Z1095⟩,⟨(R u108 Z2268 108),(R Z7794 u99 99),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3239⟩,⟨⟨Z511,Z4908,Z511,Z511⟩,⟨(R Z1252 u72 72),Z6979,(R Z1252 u72 72),(R Z1252 u72 72)⟩,Z2439,Z3434⟩,⟨⟨(R u30 Z688 30),Z5171,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 Z1509 30),(R Z7194 u104 104),(R u30 Z1509 30),(R u30 Z1509 30)⟩,(R (R Z2774 u38 38) u56 56),Z3713⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z6140 u104 104),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u101 Z1890 101),(R Z7465 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z2952 57),(R (R Z4024 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),(R (R (R Z4747 u8 8) u56 56) u72 72),(R (R (R Z270 u2 2) u8 8) u38 38),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨(R u85 Z1131 85),(R Z6854 u99 99),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z2310 101),(R Z7816 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3271⟩,⟨⟨Z565,Z5076,Z565,Z565⟩,⟨(R Z1355 u94 94),Z7025,(R Z1355 u94 94),(R Z1355 u94 94)⟩,Z2471,Z3488⟩,⟨⟨Z728,Z5202,Z728,Z728⟩,⟨(R u27 Z1570 27),(R Z7263 u99 99),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2805,Z3763⟩,⟨⟨Z921,(R (R Z6478 u52 52) u116 116),Z921,Z921⟩,⟨(R u37 Z1960 37),(R Z7533 u99 99),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 (R u27 Z3015 27) 57),Z4168⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u33 33),Z4436,(R (R (R u1 Z18 1) u2 2) u33 33),(R (R (R u1 Z18 1) u2 2) u33 33)⟩,⟨Z989,(R (R (R Z6615 u52 52) u104 104) u116 116),Z989,Z989⟩,⟨Z2117,(R Z7661 u104 104),Z2117,Z2117⟩,(R u121 Z3138 121)⟩,⟨⟨(R u1 Z415 1),(R (R Z4802 u8 8) u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u85 Z1186 85),Z6905,(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2374,Z3313⟩,⟨⟨Z608,Z5112,Z608,Z608⟩,⟨(R u27 Z1395 27),(R Z7109 u99 99),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R (R Z2590 u98 98) u116 116),Z3577⟩,⟨⟨(R Z774 u77 77),Z5737,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1640,(R (R (R Z7362 u77 77) u99 99) u104 104),Z1640,Z1640⟩,Z2889,Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4552,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1037 u116 116),(R (R Z6693 u52 52) u116 116),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z2193 u44 44),(R Z7782 u99 99),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3198⟩,⟨⟨Z491,(R (R (R Z4879 u8 8) u56 56) u72 72),Z491,Z491⟩,⟨Z1228,(R (R Z6942 u52 52) u116 116),Z1228,Z1228⟩,Z2418,Z3380⟩,⟨⟨Z676,Z5139,Z676,Z676⟩,⟨(R u91 Z1428 91),(R Z7149 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u101 Z2729 101),Z3641⟩,⟨⟨Z819,(R Z6038 u77 77),Z819,Z819⟩,⟨(R u36 Z1773 36),(R Z7426 u104 104),(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u121 Z2936 121),Z3890⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),(R Z4680 u56 56),(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨(R u30 Z1109 30),(R Z6797 u99 99),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u108 (R Z2273 u100 100) 108),(R (R (R Z7804 u52 52) u104 104) u116 116),(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,Z3251⟩,⟨⟨(R u27 Z524 27),(R Z5053 u56 56),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R (R Z7005 u52 52) u99 99) u116 116),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2449,Z3441⟩,⟨⟨Z708,Z5176,Z708,Z708⟩,⟨(R u30 Z1514 30),(R Z7206 u99 99),(R u30 Z1514 30),(R u30 Z1514 30)⟩,(R (R Z2779 u38 38) u56 56),Z3742⟩,⟨⟨Z894,(R (R Z6262 u77 77) u104 104),Z894,Z894⟩,⟨(R u101 Z1895 101),(R (R Z7475 u52 52) u116 116),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2974 121),(R (R (R Z4036 u8 8) u56 56) u72 72)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z4757 u8 8) u72 72),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1140,(R (R (R Z6859 u52 52) u104 104) u116 116),Z1140,Z1140⟩,⟨Z2341,(R (R Z7838 u52 52) u116 116),Z2341,Z2341⟩,Z3280⟩,⟨⟨Z577,Z5090,Z577,Z577⟩,⟨(R u27 Z1377 27),(R (R Z7032 u52 52) u116 116),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u108 Z2480 108),Z3496⟩,⟨⟨Z735,Z5235,Z735,Z735⟩,⟨(R u91 Z1585 91),(R (R (R Z7268 u52 52) u104 104) u116 116),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2827 u56 56),Z3789⟩,⟨⟨Z928,(R (R (R Z6586 u52 52) u99 99) u116 116),Z928,Z928⟩,⟨(R u37 Z1970 37),(R Z7537 u99 99),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 (R u91 Z3041 91) 121),Z4256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4464,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1001,(R Z6619 u104 104),Z1001,Z1001⟩,⟨(R u34 Z2135 34),(R Z7665 u104 104),(R u34 Z2135 34),(R u34 Z2135 34)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u65 Z447 65),(R (R Z4817 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 Z1190 85),(R (R Z6913 u52 52) u116 116),(R u85 Z1190 85),(R u85 Z1190 85)⟩,Z2379,Z3317⟩,⟨⟨Z612,Z5116,Z612,Z612⟩,⟨(R u27 Z1399 27),(R (R Z7114 u52 52) u116 116),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2594,Z3598⟩,⟨⟨Z783,(R Z5847 u56 56),Z783,Z783⟩,⟨Z1651,(R (R Z7368 u77 77) u99 99),Z1651,Z1651⟩,(R (R Z2908 u104 104) u116 116),Z3861⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4604,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1069 85),Z6746,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R Z2222 u99 99),(R Z7786 u99 99),(R Z2222 u99 99),(R Z2222 u99 99)⟩,(R Z3207 u94 94)⟩,⟨⟨Z499,(R (R Z4892 u8 8) u72 72),Z499,Z499⟩,⟨Z1236,Z6953,Z1236,Z1236⟩,Z2430,Z3388⟩,⟨⟨Z680,Z5146,Z680,Z680⟩,⟨(R u30 Z1450 30),(R (R Z7159 u52 52) u116 116),(R u30 Z1450 30),(R u30 Z1450 30)⟩,(R u101 Z2738 101),Z3666⟩,⟨⟨(R Z827 u72 72),(R Z6071 u104 104),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u36 Z1825 36),(R Z7456 u99 99),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u121 Z2941 121),(R (R Z3984 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4700,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u30 Z1113 30),(R Z6821 u104 104),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u37 Z2278 37),(R (R (R Z7808 u52 52) u104 104) u116 116),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3260⟩,⟨⟨(R u91 Z546 91),Z5061,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z7010 u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R Z2457 u44 44),Z3449⟩,⟨⟨(R (R Z718 u77 77) u94 94),Z5181,(R (R Z718 u77 77) u94 94),(R (R Z718 u77 77) u94 94)⟩,⟨(R u30 Z1521 30),(R Z7229 u99 99),(R u30 Z1521 30),(R u30 Z1521 30)⟩,Z2794,Z3749⟩,⟨⟨(R Z904 u2 2),(R Z6318 u104 104),(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R u101 Z1901 101),(R (R Z7483 u52 52) u116 116),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2978 121),Z4052⟩⟩,⟨⟨⟨Z300,(R (R (R Z4764 u8 8) u56 56) u72 72),Z300,Z300⟩,⟨Z1155,(R (R Z6870 u52 52) u116 116),Z1155,Z1155⟩,(R Z2353 u38 38),Z3292⟩,⟨⟨(R Z590 u44 44),Z5095,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1381 91),(R (R Z7049 u52 52) u116 116),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u121 Z2516 121),Z3515⟩,⟨⟨Z742,(R Z5294 u56 56),Z742,Z742⟩,⟨(R u91 Z1592 91),(R (R Z7279 u52 52) u116 116),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2837,Z3814⟩,⟨⟨Z933,(R Z6590 u99 99),Z933,Z933⟩,⟨(R u37 Z1974 37),(R (R (R Z7542 u52 52) u104 104) u116 116),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R (R Z3077 u44 44) u52 52),Z4292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4520,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1014 u52 52),(R Z6624 u104 104),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u108 Z2147 108),(R (R Z7683 u52 52) u116 116),(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3172⟩,⟨⟨Z472,(R (R (R Z4845 u8 8) u56 56) u72 72),Z472,Z472⟩,⟨Z1201,(R (R Z6924 u77 77) u104 104),Z1201,Z1201⟩,Z2388,Z3341⟩,⟨⟨Z642,Z5127,Z642,Z642⟩,⟨(R u27 Z1404 27),(R Z7140 u99 99),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R (R Z2644 u99 99) u116 116),Z3604⟩,⟨⟨Z796,(R Z5871 u56 56),Z796,Z796⟩,⟨(R Z1655 u94 94),(R (R (R (R Z7373 u52 52) u77 77) u104 104) u116 116),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u57 Z2914 57),Z3866⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4628,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z6762,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u108 Z2259 108),(R Z7790 u99 99),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3211⟩,⟨⟨Z507,(R (R Z4901 u8 8) u72 72),Z507,Z507⟩,⟨Z1245,(R Z6973 u99 99),Z1245,Z1245⟩,Z2434,Z3415⟩,⟨⟨Z684,(R Z5161 u56 56),Z684,Z684⟩,⟨(R u30 Z1501 30),(R (R Z7180 u77 77) u104 104),(R u30 Z1501 30),(R u30 Z1501 30)⟩,(R u101 (R u85 Z2746 85) 101),Z3690⟩,⟨⟨(R u1 Z833 1),(R Z6135 u99 99),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u37 Z1881 37),(R Z7460 u99 99),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u57 Z2947 57),(R (R Z4004 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4720 u56 56),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1124 85),(R Z6850 u99 99),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z2294 37),(R (R (R Z7812 u52 52) u104 104) u116 116),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3265⟩,⟨⟨(R u91 Z555 91),Z5067,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1347,(R Z7014 u104 104),Z1347,Z1347⟩,Z2464,Z3471⟩,⟨⟨(R Z723 u94 94),(R Z5189 u56 56),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1553,(R (R Z7257 u99 99) u104 104),Z1553,Z1553⟩,Z2801,Z3756⟩,⟨⟨Z910,(R (R Z6336 u52 52) u116 116),Z910,Z910⟩,⟨(R u101 Z1941 101),Z7507,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2982 121),(R Z4108 u56 56)⟩⟩,⟨⟨⟨Z326,(R (R Z4769 u8 8) u72 72),Z326,Z326⟩,⟨(R Z1174 u21 21),Z6887,(R Z1174 u21 21),(R Z1174 u21 21)⟩,Z2361,Z3301⟩,⟨⟨Z596,Z5100,Z596,Z596⟩,⟨(R u91 Z1385 91),(R (R (R Z7064 u52 52) u77 77) u116 116),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2541,Z3547⟩,⟨⟨Z758,(R Z5404 u56 56),Z758,Z758⟩,⟨Z1606,(R Z7301 u77 77),Z1606,Z1606⟩,Z2850,Z3820⟩,⟨⟨(R u27 Z945 27),(R Z6598 u99 99),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z2009 u99 99) u104 104),Z7552,(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,Z3105,Z4320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4412,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z977 91),(R Z6610 u104 104),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u121 Z2100 121),(R Z7655 u99 99),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z3132 121)⟩,⟨⟨(R Z352 u69 69),(R (R Z4790 u8 8) u72 72),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1180,(R (R Z6897 u52 52) u116 116),Z1180,Z1180⟩,Z2370,Z3308⟩,⟨⟨(R u108 Z604 108),Z5108,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1391 91),(R Z7087 u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2574,Z3572⟩,⟨⟨(R Z771 u77 77),(R Z5604 u56 56),(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u30 Z1621 30),(R Z7318 u77 77),(R u30 Z1621 30),(R u30 Z1621 30)⟩,Z2857,Z3833⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4540 u56 56),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1027,(R (R Z6674 u52 52) u116 116),Z1027,Z1027⟩,⟨Z2162,(R (R Z7773 u99 99) u104 104),Z2162,Z2162⟩,Z3192⟩,⟨⟨(R Z484 u2 2),(R (R Z4856 u8 8) u72 72),(R Z484 u2 2),(R Z484 u2 2)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z6937 u99 99),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2401,Z3375⟩,⟨⟨Z673,Z5135,Z673,Z673⟩,⟨(R u91 Z1425 91),(R Z7146 u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u37 Z2708 37),Z3635⟩,⟨⟨(R Z803 u8 8),(R (R Z6014 u52 52) u116 116),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z7387 u77 77),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u121 Z2933 121),Z3883⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4668,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u30 Z1106 30),(R Z6784 u99 99),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u108 (R Z2270 u100 100) 108),(R Z7795 u99 99),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,Z3240⟩,⟨⟨(R u27 Z518 27),Z4910,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1253 u72 72),(R (R Z7001 u99 99) u104 104),(R Z1253 u72 72),(R Z1253 u72 72)⟩,Z2443,Z3436⟩,⟨⟨Z689,Z5172,Z689,Z689⟩,⟨(R u30 Z1510 30),Z7196,(R u30 Z1510 30),(R u30 Z1510 30)⟩,(R (R Z2776 u38 38) u56 56),Z3716⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z6154 u52 52) u116 116),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u101 Z1891 101),(R Z7466 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2954 57),(R (R Z4028 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4751 u8 8) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1133,(R Z6855 u99 99),Z1133,Z1133⟩,⟨(R u101 Z2313 101),(R Z7817 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3274⟩,⟨⟨Z566,Z5081,Z566,Z566⟩,⟨(R Z1356 u94 94),Z7026,(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u108 Z2473 108),Z3489⟩,⟨⟨Z729,Z5209,Z729,Z729⟩,⟨(R u27 Z1572 27),(R Z7264 u99 99),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2806,Z3764⟩,⟨⟨Z922,(R (R Z6569 u99 99) u104 104),Z922,Z922⟩,⟨(R u37 Z1961 37),(R Z7534 u99 99),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 (R u91 Z3029 91) 121),Z4180⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4444,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z990,(R (R (R Z6616 u52 52) u104 104) u116 116),Z990,Z990⟩,⟨(R u34 Z2122 34),(R Z7662 u104 104),(R u34 Z2122 34),(R u34 Z2122 34)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u1 Z417 1),(R (R Z4807 u8 8) u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u85 Z1187 85),(R Z6908 u99 99),(R u85 Z1187 85),(R u85 Z1187 85)⟩,Z2376,Z3314⟩,⟨⟨(R u108 Z609 108),Z5113,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1396 27),(R Z7110 u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R (R Z2591 u98 98) u116 116),Z3578⟩,⟨⟨Z775,(R Z5747 u56 56),Z775,Z775⟩,⟨Z1641,(R (R Z7365 u77 77) u99 99),Z1641,Z1641⟩,Z2894,Z3858⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4592,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1038 u116 116),(R Z6723 u104 104),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R Z2194 u44 44),(R (R (R Z7783 u52 52) u99 99) u116 116),(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3201⟩,⟨⟨Z495,(R (R (R Z4885 u8 8) u56 56) u72 72),Z495,Z495⟩,⟨Z1229,Z6944,Z1229,Z1229⟩,Z2424,Z3382⟩,⟨⟨(R u30 Z677 30),Z5140,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u91 Z1429 91),(R Z7150 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u101 Z2732 101),Z3642⟩,⟨⟨Z822,Z6042,Z822,Z822⟩,⟨(R Z1791 u33 33),(R (R Z7430 u52 52) u116 116),(R Z1791 u33 33),(R Z1791 u33 33)⟩,(R u121 Z2937 121),Z3891⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4688,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u30 Z1110 30),(R Z6798 u104 104),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u108 (R Z2274 u100 100) 108),(R Z7805 u104 104),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,Z3257⟩,⟨⟨(R u27 Z531 27),Z5058,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z7006 u99 99),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2450,Z3443⟩,⟨⟨Z710,Z5177,Z710,Z710⟩,⟨(R u30 Z1515 30),(R Z7207 u104 104),(R u30 Z1515 30),(R u30 Z1515 30)⟩,Z2790,Z3743⟩,⟨⟨Z896,(R (R Z6264 u77 77) u104 104),Z896,Z896⟩,⟨(R u101 Z1896 101),Z7478,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2975 121),(R (R Z4040 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z4759 u8 8) u72 72),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1147 u94 94),(R Z6860 u104 104),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2342,(R (R Z7839 u52 52) u116 116),Z2342,Z2342⟩,Z3283⟩,⟨⟨Z586,Z5091,Z586,Z586⟩,⟨(R u91 Z1378 91),(R Z7037 u77 77),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R Z2485 u104 104),Z3508⟩,⟨⟨Z737,Z5236,Z737,Z737⟩,⟨(R u91 Z1586 91),(R Z7269 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z2829 u56 56),Z3810⟩,⟨⟨Z930,(R (R (R Z6587 u52 52) u99 99) u116 116),Z930,Z930⟩,⟨(R u37 Z1971 37),(R Z7538 u99 99),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R (R Z3073 u44 44) u52 52),Z4264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4468,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1006,(R Z6621 u104 104),Z1006,Z1006⟩,⟨(R u34 Z2137 34),Z7675,(R u34 Z2137 34),(R u34 Z2137 34)⟩,Z3155⟩,⟨⟨Z459,(R (R Z4820 u8 8) u72 72),Z459,Z459⟩,⟨Z1193,(R Z6917 u77 77),Z1193,Z1193⟩,Z2380,Z3319⟩,⟨⟨Z630,Z5118,Z630,Z630⟩,⟨(R u27 Z1401 27),Z7116,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2613,Z3599⟩,⟨⟨Z784,(R Z5849 u56 56),Z784,Z784⟩,⟨Z1652,(R (R Z7369 u77 77) u99 99),Z1652,Z1652⟩,(R Z2909 u104 104),Z3862⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4608 u56 56),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1070 85),(R Z6755 u99 99),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u108 Z2252 108),(R (R (R Z7787 u52 52) u99 99) u116 116),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R Z3208 u94 94)⟩,⟨⟨Z501,(R (R (R Z4898 u8 8) u56 56) u72 72),Z501,Z501⟩,⟨Z1238,Z6954,Z1238,Z1238⟩,Z2431,Z3390⟩,⟨⟨(R u30 Z681 30),Z5147,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u30 Z1457 30),(R (R Z7163 u52 52) u116 116),(R u30 Z1457 30),(R u30 Z1457 30)⟩,(R u101 Z2740 101),Z3668⟩,⟨⟨(R Z828 u72 72),(R Z6072 u104 104),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u36 (R u34 Z1831 34) 36),(R (R (R Z7457 u52 52) u99 99) u116 116),(R u36 (R u34 Z1831 34) 36),(R u36 (R u34 Z1831 34) 36)⟩,(R u121 Z2943 121),(R (R Z3992 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),Z4704,(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨Z1114,(R (R Z6825 u52 52) u116 116),Z1114,Z1114⟩,⟨(R u37 Z2285 37),(R Z7809 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3262⟩,⟨⟨(R u91 Z548 91),Z5062,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1307,(R Z7011 u104 104),Z1307,Z1307⟩,(R Z2458 u44 44),Z3463⟩,⟨⟨(R (R Z720 u77 77) u94 94),Z5182,(R (R Z720 u77 77) u94 94),(R (R Z720 u77 77) u94 94)⟩,⟨(R u30 Z1524 30),(R Z7230 u104 104),(R u30 Z1524 30),(R u30 Z1524 30)⟩,Z2795,Z3750⟩,⟨⟨(R Z906 u2 2),(R Z6319 u104 104),(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z7484 u52 52) u116 116),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u121 Z2979 121),Z4072⟩⟩,⟨⟨⟨(R Z322 u8 8),(R (R Z4765 u8 8) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1156,(R (R Z6874 u52 52) u116 116),Z1156,Z1156⟩,(R Z2354 u38 38),Z3294⟩,⟨⟨(R Z591 u44 44),Z5096,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u91 Z1382 91),Z7051,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u121 Z2519 121),Z3539⟩,⟨⟨Z749,Z5296,Z749,Z749⟩,⟨(R u91 Z1596 91),(R (R Z7283 u52 52) u116 116),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2839,Z3816⟩,⟨⟨Z934,(R Z6591 u99 99),Z934,Z934⟩,⟨(R u101 Z1998 101),(R Z7543 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u108 Z3090 108),(R Z4300 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4524,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1016,(R Z6625 u104 104),Z1016,Z1016⟩,⟨Z2150,(R (R Z7684 u52 52) u116 116),Z2150,Z2150⟩,(R u30 Z3173 30)⟩,⟨⟨Z475,(R (R Z4850 u8 8) u72 72),Z475,Z475⟩,⟨Z1202,(R Z6926 u77 77),Z1202,Z1202⟩,Z2389,Z3352⟩,⟨⟨Z643,Z5129,Z643,Z643⟩,⟨(R u91 Z1421 91),(R (R (R Z7141 u52 52) u99 99) u116 116),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R Z2646 u99 99),Z3613⟩,⟨⟨(R Z798 u8 8),(R Z5994 u99 99),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R Z1656 u94 94),(R (R Z7374 u77 77) u104 104),(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R u57 Z2929 57),Z3868⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4636 u56 56),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z6770 u77 77) u99 99),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u108 Z2261 108),(R (R (R Z7791 u52 52) u99 99) u116 116),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3219⟩,⟨⟨Z508,(R (R Z4902 u8 8) u72 72),Z508,Z508⟩,⟨(R Z1248 u72 72),(R Z6974 u104 104),(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2435,Z3420⟩,⟨⟨(R u30 Z685 30),Z5162,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u30 Z1504 30),(R Z7183 u77 77),(R u30 Z1504 30),(R u30 Z1504 30)⟩,Z2753,Z3692⟩,⟨⟨(R u1 Z840 1),(R Z6137 u104 104),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u37 Z1885 37),(R Z7462 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2948 57),(R (R Z4008 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4728,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1125 85),(R Z6851 u99 99),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z2296 37),(R (R (R Z7813 u52 52) u104 104) u116 116),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3267⟩,⟨⟨(R u91 Z557 91),Z5070,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1348,(R Z7015 u104 104),Z1348,Z1348⟩,Z2465,Z3472⟩,⟨⟨Z724,Z5190,Z724,Z724⟩,⟨(R u27 Z1560 27),(R Z7260 u99 99),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2802,Z3757⟩,⟨⟨Z913,(R Z6366 u99 99),Z913,Z913⟩,⟨(R (R Z1957 u98 98) u104 104),Z7509,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,(R u57 (R u27 Z3003 27) 57),Z4140⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z4771 u8 8) u72 72),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u85 Z1175 85),Z6889,(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2362,Z3303⟩,⟨⟨(R u108 Z598 108),Z5101,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1387 91),(R Z7073 u99 99),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u34 Z2547 34),Z3550⟩,⟨⟨Z759,(R Z5427 u56 56),Z759,Z759⟩,⟨(R u30 Z1608 30),(R (R (R Z7303 u52 52) u77 77) u116 116),(R u30 Z1608 30),(R u30 Z1608 30)⟩,Z2853,Z3823⟩,⟨⟨(R u27 Z954 27),(R Z6600 u99 99),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u36 Z2016 36),(R (R Z7557 u52 52) u116 116),(R u36 Z2016 36),(R u36 Z2016 36)⟩,(R u57 Z3106 57),Z4328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4416,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z979 91),(R (R (R Z6613 u52 52) u104 104) u116 116),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u121 Z2106 121),(R (R (R Z7656 u52 52) u99 99) u116 116),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z3136 121)⟩,⟨⟨Z406,(R (R Z4793 u8 8) u72 72),Z406,Z406⟩,⟨Z1182,Z6899,Z1182,Z1182⟩,Z2371,Z3310⟩,⟨⟨Z605,Z5109,Z605,Z605⟩,⟨(R u91 Z1392 91),Z7089,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2585,Z3574⟩,⟨⟨(R Z772 u77 77),(R Z5659 u56 56),(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u30 Z1622 30),(R (R Z7335 u77 77) u104 104),(R u30 Z1622 30),(R u30 Z1622 30)⟩,Z2858,Z3835⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4544,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1029,(R (R Z6676 u52 52) u116 116),Z1029,Z1029⟩,⟨(R Z2168 u98 98),(R (R Z7774 u99 99) u104 104),(R Z2168 u98 98),(R Z2168 u98 98)⟩,Z3195⟩,⟨⟨(R Z485 u2 2),(R (R Z4857 u8 8) u72 72),(R Z485 u2 2),(R Z485 u2 2)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z6938 u104 104),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2406,Z3376⟩,⟨⟨(R u30 Z674 30),Z5136,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u91 Z1426 91),(R Z7147 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u37 Z2712 37),Z3637⟩,⟨⟨Z809,(R (R Z6016 u52 52) u116 116),Z809,Z809⟩,⟨(R u36 (R u34 Z1726 34) 36),(R (R (R Z7388 u52 52) u77 77) u116 116),(R u36 (R u34 Z1726 34) 36),(R u36 (R u34 Z1726 34) 36)⟩,(R u121 Z2934 121),Z3885⟩⟩,⟨⟨⟨Z141,Z4672,Z141,Z141⟩,⟨Z1107,(R Z6785 u104 104),Z1107,Z1107⟩,⟨(R u108 (R Z2271 u100 100) 108),(R Z7796 u99 99),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,Z3245⟩,⟨⟨(R u27 Z520 27),(R Z4917 u56 56),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z7003 u99 99),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2444,Z3437⟩,⟨⟨(R u30 Z690 30),(R Z5174 u56 56),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u30 Z1512 30),(R (R Z7198 u52 52) u116 116),(R u30 Z1512 30),(R u30 Z1512 30)⟩,(R (R Z2777 u38 38) u56 56),Z3719⟩,⟨⟨Z883,(R (R Z6218 u52 52) u116 116),Z883,Z883⟩,⟨(R u101 Z1892 101),(R Z7467 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z2956 57),(R (R Z4032 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),(R (R Z4753 u8 8) u72 72),(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,⟨Z1134,(R Z6857 u104 104),Z1134,Z1134⟩,⟨(R u101 Z2316 101),Z7835,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3276⟩,⟨⟨Z570,Z5082,Z570,Z570⟩,⟨(R Z1358 u94 94),(R (R Z7027 u52 52) u116 116),(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u108 Z2474 108),Z3491⟩,⟨⟨Z732,Z5211,Z732,Z732⟩,⟨(R u91 Z1580 91),(R Z7266 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2821,Z3786⟩,⟨⟨Z924,(R (R Z6572 u99 99) u104 104),Z924,Z924⟩,⟨(R u37 Z1962 37),(R (R (R Z7535 u52 52) u99 99) u116 116),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 (R u91 Z3038 91) 121),Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4448,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z995,(R Z6617 u104 104),Z995,Z995⟩,⟨(R u34 Z2126 34),(R (R (R Z7663 u52 52) u104 104) u116 116),(R u34 Z2126 34),(R u34 Z2126 34)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4809 u8 8) u56 56) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 Z1188 85),(R Z6909 u104 104),(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2377,Z3315⟩,⟨⟨(R u108 Z610 108),Z5114,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1397 27),Z7112,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R Z2592 u98 98),Z3589⟩,⟨⟨(R Z776 u77 77),(R Z5748 u56 56),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1642,(R (R (R (R Z7366 u52 52) u77 77) u99 99) u116 116),Z1642,Z1642⟩,Z2900,Z3859⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4596,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R Z1040 u116 116),(R Z6732 u77 77),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u108 Z2197 108),(R Z7784 u99 99),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3205⟩,⟨⟨Z497,(R (R Z4887 u8 8) u72 72),Z497,Z497⟩,⟨Z1232,(R Z6950 u99 99),Z1232,Z1232⟩,Z2427,Z3384⟩,⟨⟨Z678,(R Z5144 u56 56),Z678,Z678⟩,⟨(R u91 Z1430 91),(R Z7151 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u101 Z2734 101),Z3661⟩,⟨⟨(R Z825 u72 72),(R Z6066 u99 99),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u36 (R u34 Z1819 34) 36),(R (R Z7453 u99 99) u104 104),(R u36 (R u34 Z1819 34) 36),(R u36 (R u34 Z1819 34) 36)⟩,(R u121 Z2939 121),(R (R Z3976 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z4692,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1111,(R (R Z6802 u52 52) u116 116),Z1111,Z1111⟩,⟨(R u108 (R Z2275 u100 100) 108),(R Z7806 u104 104),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,Z3258⟩,⟨⟨(R u91 Z541 91),Z5059,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z7007 u99 99),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2451,Z3445⟩,⟨⟨Z712,(R Z5179 u56 56),Z712,Z712⟩,⟨(R u30 Z1516 30),Z7210,(R u30 Z1516 30),(R u30 Z1516 30)⟩,Z2791,Z3746⟩,⟨⟨Z898,(R (R (R Z6278 u52 52) u77 77) u116 116),Z898,Z898⟩,⟨(R u101 Z1898 101),(R (R Z7479 u52 52) u116 116),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2976 121),(R (R Z4044 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z4761 u8 8) u72 72),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1148,(R Z6861 u104 104),Z1148,Z1148⟩,⟨(R Z2351 u38 38),(R (R Z7844 u52 52) u116 116),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R Z3288 u56 56)⟩,⟨⟨(R Z587 u44 44),Z5093,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u91 Z1379 91),(R Z7044 u99 99),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u57 Z2490 57),Z3512⟩,⟨⟨Z738,Z5245,Z738,Z738⟩,⟨(R u91 Z1590 91),(R Z7270 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2830 u56 56),Z3811⟩,⟨⟨Z931,(R (R (R Z6588 u52 52) u99 99) u116 116),Z931,Z931⟩,⟨(R u37 Z1972 37),(R Z7540 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R Z3074 u52 52),Z4272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4472,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1011 u52 52),(R Z6622 u104 104),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z2140 u44 44),(R (R Z7678 u52 52) u116 116),(R Z2140 u44 44),(R Z2140 u44 44)⟩,Z3158⟩,⟨⟨Z469,(R (R (R Z4822 u8 8) u56 56) u72 72),Z469,Z469⟩,⟨Z1194,(R Z6920 u77 77),Z1194,Z1194⟩,Z2381,Z3321⟩,⟨⟨Z639,Z5120,Z639,Z639⟩,⟨(R u27 Z1402 27),(R (R Z7137 u99 99) u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R Z2616 u52 52),Z3602⟩,⟨⟨Z787,(R Z5869 u56 56),Z787,Z787⟩,⟨(R Z1653 u94 94),(R (R Z7371 u77 77) u104 104),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R (R Z2910 u104 104) u116 116),Z3863⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4616,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1073 85),(R Z6756 u104 104),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u108 Z2255 108),(R Z7788 u99 99),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R Z3209 u94 94)⟩,⟨⟨Z504,(R (R (R Z4899 u8 8) u56 56) u72 72),Z504,Z504⟩,⟨Z1240,Z6956,Z1240,Z1240⟩,Z2432,Z3412⟩,⟨⟨Z682,Z5158,Z682,Z682⟩,⟨(R Z1473 u21 21),Z7165,(R Z1473 u21 21),(R Z1473 u21 21)⟩,(R u101 (R u85 Z2742 85) 101),Z3670⟩,⟨⟨(R Z829 u72 72),(R (R Z6088 u52 52) u116 116),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u37 Z1879 37),(R Z7458 u99 99),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2945 121),(R (R Z3996 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),(R Z4712 u56 56),(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨(R u30 Z1115 30),Z6827,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u37 Z2290 37),(R Z7810 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3263⟩,⟨⟨(R u91 Z550 91),Z5065,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u30 Z1324 30),(R (R (R Z7012 u52 52) u104 104) u116 116),(R u30 Z1324 30),(R u30 Z1324 30)⟩,(R Z2460 u44 44),Z3469⟩,⟨⟨(R (R Z721 u77 77) u94 94),(R Z5187 u56 56),(R (R Z721 u77 77) u94 94),(R (R Z721 u77 77) u94 94)⟩,⟨(R u30 Z1525 30),Z7233,(R u30 Z1525 30),(R u30 Z1525 30)⟩,Z2798,Z3752⟩,⟨⟨(R Z908 u2 2),Z6332,(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R u101 Z1939 101),(R Z7503 u99 99),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2980 121),Z4088⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (R Z4766 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1157,(R (R Z6878 u52 52) u116 116),Z1157,Z1157⟩,(R Z2355 u38 38),Z3297⟩,⟨⟨Z592,(R Z5098 u56 56),Z592,Z592⟩,⟨(R u91 Z1383 91),(R (R Z7059 u77 77) u99 99),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u121 Z2529 121),Z3545⟩,⟨⟨Z755,Z5297,Z755,Z755⟩,⟨(R u91 Z1597 91),(R (R Z7298 u77 77) u99 99),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2841,Z3817⟩,⟨⟨Z935,(R Z6594 u99 99),Z935,Z935⟩,⟨(R u101 Z1999 101),(R Z7544 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u108 Z3097 108),Z4304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4528,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1018,(R Z6626 u104 104),Z1018,Z1018⟩,⟨(R u108 Z2155 108),(R (R Z7770 u99 99) u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u30 Z3174 30)⟩,⟨⟨Z478,(R (R Z4852 u8 8) u72 72),Z478,Z478⟩,⟨Z1203,(R (R (R Z6928 u52 52) u77 77) u116 116),Z1203,Z1203⟩,Z2392,Z3353⟩,⟨⟨Z644,Z5131,Z644,Z644⟩,⟨(R u91 Z1422 91),(R Z7142 u99 99),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2700,Z3620⟩,⟨⟨(R Z799 u8 8),(R Z5996 u99 99),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1657,(R (R Z7375 u77 77) u104 104),Z1657,Z1657⟩,(R u121 Z2930 121),Z3875⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4652,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z6771 u77 77) u104 104),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u108 Z2262 108),(R (R (R Z7792 u52 52) u99 99) u116 116),(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3234⟩,⟨⟨Z509,(R (R Z4903 u8 8) u72 72),Z509,Z509⟩,⟨(R Z1250 u72 72),Z6977,(R Z1250 u72 72),(R Z1250 u72 72)⟩,Z2437,Z3432⟩,⟨⟨Z686,Z5163,Z686,Z686⟩,⟨(R u30 Z1505 30),(R (R (R Z7184 u52 52) u77 77) u116 116),(R u30 Z1505 30),(R u30 Z1505 30)⟩,Z2758,Z3694⟩,⟨⟨(R u65 Z859 65),(R Z6138 u104 104),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R Z7463 u104 104),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,(R u57 Z2949 57),(R (R Z4016 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,Z4732,Z247,Z247⟩,⟨(R u85 Z1127 85),(R (R (R Z6852 u52 52) u99 99) u116 116),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z2304 101),(R (R (R Z7814 u52 52) u104 104) u116 116),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3268⟩,⟨⟨(R u91 Z558 91),Z5071,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1353,(R (R Z7023 u52 52) u116 116),Z1353,Z1353⟩,(R u108 Z2467 108),Z3473⟩,⟨⟨Z725,Z5191,Z725,Z725⟩,⟨(R u27 Z1564 27),(R (R (R Z7261 u52 52) u99 99) u116 116),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2803,Z3760⟩,⟨⟨Z918,(R Z6370 u104 104),Z918,Z918⟩,⟨Z1958,Z7510,Z1958,Z1958⟩,(R u57 (R u27 Z3012 27) 57),Z4148⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),(R (R Z4772 u8 8) u72 72),(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u85 Z1176 85),(R Z6892 u99 99),(R u85 Z1176 85),(R u85 Z1176 85)⟩,Z2365,Z3304⟩,⟨⟨(R u108 Z600 108),Z5103,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1388 91),(R Z7074 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u34 Z2551 34),Z3551⟩,⟨⟨Z760,Z5432,Z760,Z760⟩,⟨Z1615,(R (R Z7311 u77 77) u99 99),Z1615,Z1615⟩,Z2854,Z3824⟩,⟨⟨(R u91 Z967 91),(R Z6605 u104 104),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z7559,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u57 Z3112 57),Z4348⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4428,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z980 91),(R (R (R Z6614 u52 52) u104 104) u116 116),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2112,(R Z7658 u99 99),Z2112,Z2112⟩,(R u121 Z3137 121)⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4795 u8 8) u56 56) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1184,(R Z6901 u77 77),Z1184,Z1184⟩,Z2373,Z3311⟩,⟨⟨(R u108 Z606 108),(R Z5111 u56 56),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1393 91),Z7093,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R (R Z2588 u98 98) u116 116),Z3575⟩,⟨⟨(R Z773 u77 77),(R Z5734 u56 56),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1626,(R Z7338 u77 77),Z1626,Z1626⟩,Z2887,Z3840⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4548,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1032,(R (R Z6692 u52 52) u116 116),Z1032,Z1032⟩,⟨Z2170,(R (R Z7775 u99 99) u104 104),Z2170,Z2170⟩,Z3196⟩,⟨⟨Z488,(R (R Z4858 u8 8) u72 72),Z488,Z488⟩,⟨(R (R Z1227 u8 8) u56 56),Z6940,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,Z2414,Z3378⟩,⟨⟨Z675,Z5137,Z675,Z675⟩,⟨(R u91 Z1427 91),(R (R (R Z7148 u52 52) u104 104) u116 116),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u37 Z2714 37),Z3639⟩,⟨⟨Z815,Z6030,Z815,Z815⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R Z7403 u104 104),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38)⟩,(R u121 Z2935 121),Z3888⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4676,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1108,Z6791,Z1108,Z1108⟩,⟨(R u108 Z2272 108),(R Z7803 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3247⟩,⟨⟨(R u27 Z522 27),(R Z5043 u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z7004 u99 99),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2445,Z3439⟩,⟨⟨(R u30 Z691 30),Z5175,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u30 Z1513 30),Z7199,(R u30 Z1513 30),(R u30 Z1513 30)⟩,(R Z2778 u38 38),Z3722⟩,⟨⟨Z885,(R (R Z6258 u77 77) u99 99),Z885,Z885⟩,⟨(R u101 Z1894 101),Z7474,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2973 121),(R (R (R Z4033 u8 8) u56 56) u72 72)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4756 u8 8) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1137,(R Z6858 u104 104),Z1137,Z1137⟩,⟨Z2329,Z7836,Z2329,Z2329⟩,Z3277⟩,⟨⟨Z576,Z5089,Z576,Z576⟩,⟨(R u27 Z1365 27),Z7029,(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2477,Z3495⟩,⟨⟨Z733,(R Z5218 u56 56),Z733,Z733⟩,⟨(R u91 Z1584 91),(R Z7267 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2824,Z3787⟩,⟨⟨Z927,(R (R (R Z6585 u52 52) u99 99) u116 116),Z927,Z927⟩,⟨(R u37 Z1969 37),(R Z7536 u99 99),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 (R u91 Z3040 91) 121),Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4456 u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1000,(R Z6618 u104 104),Z1000,Z1000⟩,⟨(R u34 Z2134 34),(R Z7664 u104 104),(R u34 Z2134 34),(R u34 Z2134 34)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u65 Z441 65),(R (R Z4811 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u85 Z1189 85),Z6911,(R u85 Z1189 85),(R u85 Z1189 85)⟩,Z2378,Z3316⟩,⟨⟨(R u108 Z611 108),Z5115,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1398 27),Z7113,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R (R Z2593 u98 98) u116 116),Z3593⟩,⟨⟨Z777,(R Z5749 u56 56),Z777,Z777⟩,⟨Z1649,(R (R Z7367 u77 77) u99 99),Z1649,Z1649⟩,(R (R Z2906 u104 104) u116 116),Z3860⟩⟩,⟨⟨⟨Z88,Z4600,Z88,Z88⟩,⟨(R Z1041 u116 116),(R Z6740 u104 104),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u108 Z2203 108),(R Z7785 u99 99),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R Z3206 u94 94)⟩,⟨⟨Z498,(R (R (R Z4890 u8 8) u56 56) u72 72),Z498,Z498⟩,⟨Z1234,(R Z6951 u104 104),Z1234,Z1234⟩,Z2429,Z3386⟩,⟨⟨(R u30 Z679 30),Z5145,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨Z1447,Z7158,Z1447,Z1447⟩,(R u101 (R u85 Z2736 85) 101),Z3663⟩,⟨⟨Z826,(R Z6070 u104 104),Z826,Z826⟩,⟨(R u36 (R u34 Z1822 34) 36),(R Z7455 u99 99),(R u36 (R u34 Z1822 34) 36),(R u36 (R u34 Z1822 34) 36)⟩,(R u121 Z2940 121),(R (R Z3980 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R Z4696 u56 56),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u30 Z1112 30),(R Z6820 u99 99),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2276,(R Z7807 u104 104),Z2276,Z2276⟩,Z3259⟩,⟨⟨(R u91 Z544 91),Z5060,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z7008 u99 99),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2455,Z3446⟩,⟨⟨Z715,Z5180,Z715,Z715⟩,⟨(R u30 Z1520 30),Z7213,(R u30 Z1520 30),(R u30 Z1520 30)⟩,Z2792,Z3747⟩,⟨⟨Z901,(R Z6314 u99 99),Z901,Z901⟩,⟨(R u101 Z1899 101),Z7482,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2977 121),(R (R Z4048 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z4762 u8 8) u72 72),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1154,(R Z6862 u104 104),Z1154,Z1154⟩,⟨Z2352,(R (R Z7845 u52 52) u116 116),Z2352,Z2352⟩,(R Z3289 u56 56)⟩,⟨⟨(R Z589 u44 44),Z5094,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1380 91),(R Z7045 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u57 Z2499 57),Z3514⟩,⟨⟨Z739,Z5261,Z739,Z739⟩,⟨(R u91 Z1591 91),(R Z7271 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2831 u56 56),Z3813⟩,⟨⟨Z932,(R Z6589 u99 99),Z932,Z932⟩,⟨(R u37 Z1973 37),(R Z7541 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R (R Z3076 u44 44) u52 52),Z4280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4512,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1013 u52 52),(R Z6623 u104 104),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u108 Z2144 108),Z7680,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u30 Z3168 30)⟩,⟨⟨Z471,(R (R (R Z4834 u8 8) u56 56) u72 72),Z471,Z471⟩,⟨Z1199,(R (R Z6923 u77 77) u99 99),Z1199,Z1199⟩,Z2382,Z3337⟩,⟨⟨Z640,Z5125,Z640,Z640⟩,⟨(R u27 Z1403 27),(R Z7139 u99 99),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R Z2618 u52 52),Z3603⟩,⟨⟨Z793,(R Z5870 u56 56),Z793,Z793⟩,⟨(R Z1654 u94 94),(R (R Z7372 u77 77) u104 104),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R (R Z2911 u104 104) u116 116),Z3864⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4620,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z6760 u52 52) u116 116),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u108 Z2256 108),(R Z7789 u99 99),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R Z3210 u94 94)⟩,⟨⟨Z506,(R (R (R Z4900 u8 8) u56 56) u72 72),Z506,Z506⟩,⟨Z1242,Z6957,Z1242,Z1242⟩,Z2433,Z3413⟩,⟨⟨(R u30 Z683 30),Z5159,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R (R Z1496 u77 77) u94 94),(R (R Z7179 u77 77) u99 99),(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,(R u101 (R u85 Z2745 85) 101),Z3689⟩,⟨⟨Z830,(R Z6133 u99 99),Z830,Z830⟩,⟨(R u37 Z1880 37),(R Z7459 u99 99),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2946,(R (R Z4000 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4716 u56 56),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1122 85),(R (R Z6848 u99 99) u104 104),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z2291 37),(R Z7811 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3264⟩,⟨⟨(R u91 Z554 91),Z5066,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1331,(R Z7013 u104 104),Z1331,Z1331⟩,(R u108 Z2462 108),Z3470⟩,⟨⟨(R (R Z722 u77 77) u94 94),(R Z5188 u56 56),(R (R Z722 u77 77) u94 94),(R (R Z722 u77 77) u94 94)⟩,⟨(R u30 Z1526 30),(R (R Z7234 u52 52) u116 116),(R u30 Z1526 30),(R u30 Z1526 30)⟩,Z2800,Z3754⟩,⟨⟨(R Z909 u2 2),(R (R Z6334 u52 52) u116 116),(R Z909 u2 2),(R Z909 u2 2)⟩,⟨(R u101 Z1940 101),(R Z7504 u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2981 121),Z4100⟩⟩,⟨⟨⟨(R Z324 u8 8),(R (R Z4767 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1158,(R (R Z6880 u52 52) u116 116),Z1158,Z1158⟩,Z2356,Z3299⟩,⟨⟨Z593,Z5099,Z593,Z593⟩,⟨(R u91 Z1384 91),(R (R Z7060 u77 77) u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2537,Z3546⟩,⟨⟨Z757,(R Z5309 u56 56),Z757,Z757⟩,⟨(R u91 Z1598 91),(R (R Z7299 u77 77) u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2842,Z3818⟩,⟨⟨(R u27 Z941 27),(R Z6596 u99 99),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z2000 101),(R Z7545 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R Z3100 u116 116),Z4308⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4532,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1021,(R Z6627 u104 104),Z1021,Z1021⟩,⟨(R u108 Z2156 108),(R (R Z7771 u99 99) u104 104),(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R u30 Z3178 30)⟩,⟨⟨(R Z480 u2 2),(R (R Z4853 u8 8) u72 72),(R Z480 u2 2),(R Z480 u2 2)⟩,⟨Z1206,(R Z6930 u77 77),Z1206,Z1206⟩,Z2395,Z3372⟩,⟨⟨Z671,Z5132,Z671,Z671⟩,⟨(R u91 Z1423 91),(R Z7143 u99 99),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u37 Z2703 37),Z3632⟩,⟨⟨(R Z801 u8 8),(R Z5998 u104 104),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z1658 u94 94),(R (R Z7376 u77 77) u104 104),(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R u121 Z2931 121),Z3880⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4660 u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z6774 u77 77),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u108 Z2265 108),(R (R (R Z7793 u52 52) u99 99) u116 116),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3237⟩,⟨⟨Z510,Z4906,Z510,Z510⟩,⟨(R Z1251 u72 72),(R (R Z6978 u52 52) u116 116),(R Z1251 u72 72),(R Z1251 u72 72)⟩,Z2438,Z3433⟩,⟨⟨(R u30 Z687 30),Z5165,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u30 Z1507 30),(R Z7193 u99 99),(R u30 Z1507 30),(R u30 Z1507 30)⟩,Z2771,Z3696⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z6139 u104 104),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u101 Z1889 101),(R (R (R Z7464 u52 52) u104 104) u116 116),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u57 Z2950 57),(R (R Z4020 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),(R (R Z4736 u8 8) u72 72),(R (R (R Z269 u2 2) u8 8) u38 38),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨(R u85 Z1128 85),(R Z6853 u99 99),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z2307 101),(R Z7815 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3270⟩,⟨⟨Z560,Z5072,Z560,Z560⟩,⟨(R Z1354 u94 94),Z7024,(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u108 Z2468 108),Z3475⟩,⟨⟨Z726,Z5192,Z726,Z726⟩,⟨(R u27 Z1566 27),(R Z7262 u99 99),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2804,Z3762⟩,⟨⟨Z920,(R Z6462 u104 104),Z920,Z920⟩,⟨(R u37 Z1959 37),(R (R Z7531 u99 99) u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 (R u27 Z3014 27) 57),Z4156⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),(R (R Z4778 u8 8) u72 72),(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u85 Z1177 85),(R Z6893 u104 104),(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2367,Z3305⟩,⟨⟨Z602,Z5106,Z602,Z602⟩,⟨(R u91 Z1389 91),(R (R Z7078 u52 52) u116 116),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u34 Z2560 34),Z3564⟩,⟨⟨Z768,Z5437,Z768,Z768⟩,⟨(R u30 Z1617 30),(R (R Z7312 u77 77) u104 104),(R u30 Z1617 30),(R u30 Z1617 30)⟩,Z2855,Z3825⟩,⟨⟨(R u91 Z971 91),(R Z6606 u104 104),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u57 Z2067 57),(R (R Z7562 u52 52) u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z3117 57),Z4380⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22364 ok22364)
