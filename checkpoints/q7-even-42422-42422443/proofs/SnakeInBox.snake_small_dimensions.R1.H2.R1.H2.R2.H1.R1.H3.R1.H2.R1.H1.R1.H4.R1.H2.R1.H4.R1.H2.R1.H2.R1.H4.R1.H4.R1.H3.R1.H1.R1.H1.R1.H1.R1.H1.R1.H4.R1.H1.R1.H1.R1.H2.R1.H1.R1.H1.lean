import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s10603 : Store4 := (node (node (node (node (node (lf 57349) (lf 12416622741) (lf 141303956119745) (lf 57349)) (node (lf 2013388806) (lf 128106595131529) (lf 878297595318222876) (lf 2013388806)) (node (lf 88521223397525) (lf 1144037465621479582) (lf 96766955749396) (lf 88521223397525)) (node (lf 57727649128487) (lf 137455329886418) (lf 57727649128487) (lf 57727649128487))) (node (node (lf 872488965) (lf 12953526425) (lf 3547567) (lf 872488965)) (node (lf 117110136348821) (lf 5839167571) (lf 138554572824700) (lf 117110136348821)) (node (lf 86441664369572064459407374) (lf 16443547845) (lf 107762877497376) (lf 86441664369572064459407374)) (node (lf 101716705222793) (lf 2039929) (lf 101716705222793) (lf 101716705222793))) (node (node (lf 1105927) (lf 4228243487) (lf 3359091) (lf 1105927)) (node (lf 10330428900450345598996) (lf 1098999269653250196) (lf 84671522357256) (lf 10330428900450345598996)) (node (lf 432380750814494748) (lf 66527500738601) (lf 130855037943876) (lf 432380750814494748)) (node (lf 1433647) (lf 2072701) (lf 1433647) (lf 1433647))) (node (node (lf 7379454317793297612932) (lf 1153027620231053472) (lf 13087637548) (lf 7379454317793297612932)) (node (lf 1286173) (lf 14967070931) (lf 8117288045344570212364) (lf 1286173)) (node (lf 810742502202294404) (lf 69826438291503) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 35737416622121) (lf 70927023841401) (lf 35737416622121) (lf 35737416622121)))) (node (node (node (lf 18692905680900) (lf 1564839) (lf 3383707) (lf 18692905680900)) (node (lf 95668115988618) (lf 15570903176) (lf 131954483036212) (lf 95668115988618)) (node (lf 121506572230797) (lf 6510321697) (lf 120956211920916) (lf 121506572230797)) (node (lf 57728185999369) (lf 8121131061) (lf 57728185999369) (lf 57728185999369))) (node (node (lf 4630618117) (lf 483355) (lf 3408215) (lf 4630618117)) (node (lf 2080579607) (lf 64327672045637) (lf 13423296570) (lf 2080579607)) (node (lf 122606352326799) (lf 7449944167) (lf 107763951239216) (lf 122606352326799)) (node (lf 3959808045) (lf 1693419988130267192) (lf 3959808045) (lf 3959808045))) (node (node (lf 9597689991) (lf 12953575599) (lf 3408249) (lf 9597689991)) (node (lf 88520954912905) (lf 14899929298) (lf 87970057289736) (lf 88520954912905)) (node (lf 123708011454623) (lf 132506789388457) (lf 1900648) (lf 123708011454623)) (node (lf 61026184060943) (lf 141304224768221) (lf 61026184060943) (lf 61026184060943))) (node (node (lf 1171595) (lf 1728707) (lf 13087801408) (lf 1171595)) (node (lf 51129505521691) (lf 432396697558745116) (lf 1146892) (lf 51129505521691)) (node (lf 1026919682631024772) (lf 140203907735727) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 106114751783081) (lf 70927023611969) (lf 106114751783081) (lf 106114751783081)))) (node (node (node (lf 1597573) (lf 8120705081) (lf 3375401) (lf 1597573)) (node (lf 10403094675) (lf 1925325) (lf 109964250579008) (lf 10403094675)) (node (lf 121506572181645) (lf 6913040483) (lf 96767358402586) (lf 121506572181645)) (node (lf 97318121824393) (lf 16980582645) (lf 97318121824393) (lf 97318121824393))) (node (node (lf 1122437) (lf 4362559517) (lf 3457381) (lf 1122437)) (node (lf 14429659287) (lf 121510330785989) (lf 8117197971152999383048) (lf 14429659287)) (node (lf 122608365592731) (lf 131407277777123) (lf 122057602613296) (lf 122608365592731)) (node (lf 58278008946722) (lf 2056315) (lf 58278008946722) (lf 58278008946722))) (node (node (lf 11208351879) (lf 17114325179) (lf 3416479) (lf 11208351879)) (node (lf 1269787) (lf 1794139) (lf 120955406614536) (lf 1269787)) (node (lf 123708011454617) (lf 132506789159081) (lf 127558247841886) (lf 123708011454617)) (node (lf 105015240155279) (lf 140754468896988) (lf 105015240155279) (lf 105015240155279))) (node (node (lf 2952896516) (lf 6711451652) (lf 15033524320) (lf 2952896516)) (node (lf 51129505521685) (lf 139103053717661) (lf 84671925010446) (lf 51129505521685)) (node (lf 6912598055) (lf 141303419363561) (lf 6912598055) (lf 6912598055)) (node (lf 132504104607913) (lf 581033629485629504) (lf 132504104607913) (lf 132504104607913)))) (node (node (node (lf 1335443) (lf 12953526453) (lf 3359031) (lf 1335443)) (node (lf 46732801155093) (lf 1053962173263921290) (lf 131956429316192) (lf 46732801155093)) (node (lf 34636831121435) (lf 1603345245998456930) (lf 120956614574106) (lf 34636831121435)) (node (lf 11879653513) (lf 16980549845) (lf 11879653513) (lf 11879653513))) (node (node (lf 13221601413) (lf 8389140533) (lf 3424615) (lf 13221601413)) (node (lf 13745439023113) (lf 134704470204565) (lf 78074452492296) (lf 13745439023113)) (node (lf 1318945) (lf 1908841) (lf 140750642741316) (lf 1318945)) (node (lf 368653) (lf 16980598971) (lf 368653) (lf 368653))) (node (node (lf 110512261243017) (lf 4362477601) (lf 13087473688) (lf 110512261243017)) (node (lf 102815008792731) (lf 6241869851) (lf 81373255860236) (lf 102815008792731)) (node (lf 1859747) (lf 1007723) (lf 1859747) (lf 1859747)) (node (lf 855780697969049742) (lf 141304358887647) (lf 855780697969049742) (lf 855780697969049742))) (node (node (lf 918820095354028164) (lf 8412670172895966150788) (lf 1966275) (lf 918820095354028164)) (node (lf 1946329101) (lf 53332690001951) (lf 120955809267726) (lf 1946329101)) (node (lf 15503581351) (lf 1153054011731804336) (lf 15503581351) (lf 15503581351)) (node (lf 1080969475564880044) (lf 141304224751857) (lf 1080969475564880044) (lf 1080969475564880044))))) (node (node (node (node (lf 286725) (lf 134152768102548) (lf 141303419248833) (lf 286725)) (node (lf 3087130630) (lf 15570903236) (lf 1135014319085289502) (lf 3087130630)) (node (lf 88521223397517) (lf 1144036915530088606) (lf 107762072190996) (lf 88521223397517)) (node (lf 31339370061833) (lf 8389599349) (lf 31339370061833) (lf 31339370061833))) (node (node (lf 1409359877) (lf 16711688377) (lf 3375445) (lf 1409359877)) (node (lf 6641530511650192507012) (lf 6107603027) (lf 1135043458626453624) (lf 6641530511650192507012)) (node (lf 88521357615247) (lf 1099005867797004484) (lf 1310752) (lf 88521357615247)) (node (lf 128105521225897) (lf 1693423836756607080) (lf 128105521225897) (lf 128105521225897))) (node (node (lf 1006706695) (lf 8523341871) (lf 3391859) (lf 1006706695)) (node (lf 10330428896601853558792) (lf 1761367) (lf 7231844327605877866504) (lf 10330428896601853558792)) (node (lf 432380750814478360) (lf 132506789404873) (lf 1802332) (lf 432380750814478360)) (node (lf 4228259887) (lf 8389615709) (lf 4228259887) (lf 4228259887))) (node (node (lf 900812294652502150) (lf 9445602264933327044768) (lf 13087653934) (lf 900812294652502150)) (node (lf 18143888236565) (lf 16846151899) (lf 8191147079233580695564) (lf 18143888236565)) (node (lf 1026919682631073954) (lf 69276682502246) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 26941122248744) (lf 70927023841377) (lf 26941122248744) (lf 26941122248744)))) (node (node (node (lf 1106053) (lf 104465954029718) (lf 3375385) (lf 1106053)) (node (lf 783713206178758790) (lf 868442) (lf 1144021519816441908) (lf 783713206178758790)) (node (lf 88521223348365) (lf 123709958095008) (lf 130851816718356) (lf 88521223348365)) (node (lf 10920940896786848227366) (lf 8389566549) (lf 10920940896786848227366) (lf 10920940896786848227366))) (node (node (lf 4630683653) (lf 16778772667) (lf 3539287) (lf 4630683653)) (node (lf 5838675991) (lf 51132995510293) (lf 15034024032) (lf 5838675991)) (node (lf 87421577519247) (lf 7449927779) (lf 1441840) (lf 87421577519247)) (node (lf 7181033507) (lf 1153058410180968632) (lf 7181033507) (lf 7181033507))) (node (node (lf 10134560903) (lf 12953575583) (lf 3449251) (lf 10134560903)) (node (lf 101715094446217) (lf 122060220809366) (lf 96766150443016) (lf 101715094446217)) (node (lf 106113677893785) (lf 136904835899561) (lf 1949806) (lf 106113677893785)) (node (lf 4228243471) (lf 141304224719069) (lf 4228243471) (lf 4228243471))) (node (node (lf 1269899) (lf 1859779) (lf 1638595) (lf 1269899)) (node (lf 1946378253) (lf 558499136593936412) (lf 130851279847436) (lf 1946378253)) (node (lf 1026919682631073924) (lf 140203773452463) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 132504104607919) (lf 70926889590881) (lf 132504104607919) (lf 132504104607919)))) (node (node (node (lf 1204359) (lf 3825541145) (lf 3457321) (lf 1204359)) (node (lf 14161191059) (lf 1794243) (lf 131954483134528) (lf 14161191059)) (node (lf 1302559) (lf 15504023779) (lf 107762474844186) (lf 1302559)) (node (lf 128104984289447) (lf 16712114405) (lf 128104984289447) (lf 128104984289447))) (node (node (lf 13221568645) (lf 8389091381) (lf 3539301) (lf 13221568645)) (node (lf 14429708439) (lf 117112149942421) (lf 8190984947447971807240) (lf 14429708439)) (node (lf 122606218043535) (lf 130857454854370) (lf 127555160834096) (lf 122606218043535)) (node (lf 1417261) (lf 8523849851) (lf 1417261) (lf 1417261))) (node (node (lf 1122313) (lf 12819226783) (lf 3359103) (lf 1122313)) (node (lf 405340461017030674) (lf 6376104027) (lf 122054918258696) (lf 405340461017030674)) (node (lf 1008911880453079196) (lf 136904835670185) (lf 130856782774366) (lf 1008911880453079196)) (node (lf 131403519221903) (lf 2089087) (lf 131403519221903) (lf 131403519221903))) (node (node (lf 2953019405) (lf 7822338331541218279556) (lf 15033983072) (lf 2953019405)) (node (lf 2214830093) (lf 8265136760400524181660) (lf 96766553096206) (lf 2214830093)) (node (lf 11745435815) (lf 132507192074417) (lf 11745435815) (lf 11745435815)) (node (lf 864788446912544936) (lf 141304359002353) (lf 864788446912544936) (lf 864788446912544936)))) (node (node (node (lf 1597587) (lf 12416622745) (lf 3424567) (lf 1597587)) (node (lf 99516339658901) (lf 14832738501) (lf 1135030264486920288) (lf 99516339658901)) (node (lf 52229017165851) (lf 15638241507) (lf 122056126218266) (lf 52229017165851)) (node (lf 15637815465) (lf 16980549813) (lf 15637815465) (lf 15637815465))) (node (node (lf 1220741) (lf 4362592287) (lf 3457383) (lf 1220741)) (node (lf 18143619751945) (lf 1098999269653364932) (lf 81372987424776) (lf 18143619751945)) (node (lf 53330676293663) (lf 66527500755045) (lf 120959433146436) (lf 53330676293663)) (node (lf 3288702989) (lf 17114816699) (lf 3288702989) (lf 3288702989))) (node (node (lf 756688309476966532) (lf 8657575969) (lf 13087506460) (lf 756688309476966532)) (node (lf 6862900449933387776138) (lf 6376087579) (lf 5903651734897633214476) (lf 6862900449933387776138)) (node (lf 12148121769) (lf 16040943843) (lf 12148121769) (lf 12148121769)) (node (lf 8781505959783715618958) (lf 1153061709118554302) (lf 8781505959783715618958) (lf 8781505959783715618958))) (node (node (lf 918828891447050372) (lf 835670) (lf 16644595832) (lf 918828891447050372)) (node (lf 51129237020685) (lf 69825498701855) (lf 127552879132686) (lf 51129237020685)) (node (lf 8486285992611741450374) (lf 1666398940121808978) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1080969475564880040) (lf 141304224751809) (lf 1080969475564880040) (lf 1080969475564880040))))) (node (node (node (node (lf 155655) (lf 1396149973103722518) (lf 9482770504547611443392) (lf 155655)) (node (lf 86871016292486) (lf 13490487432) (lf 878300895061114926) (lf 86871016292486)) (node (lf 86322065875085) (lf 6510338141) (lf 1212436) (lf 86322065875085)) (node (lf 57728186064937) (lf 8121131109) (lf 57728186064937) (lf 57728186064937))) (node (node (lf 4630585349) (lf 12416524441) (lf 3473749) (lf 4630585349)) (node (lf 7822122132367603810436) (lf 8043744303020015894674) (lf 13423181868) (lf 7822122132367603810436)) (node (lf 88521357582479) (lf 1892455) (lf 120957017227296) (lf 88521357582479)) (node (lf 128104984289417) (lf 13872528070710125199416) (lf 128104984289417) (lf 128104984289417))) (node (node (lf 73735) (lf 8523341855) (lf 3539315) (lf 73735)) (node (lf 84122774184073) (lf 6376054867) (lf 87970057289736) (lf 84122774184073)) (node (lf 106113677910169) (lf 132506789404841) (lf 140752253354076) (lf 106113677910169)) (node (lf 3288719375) (lf 8658067549) (lf 3288719375) (lf 3288719375))) (node (node (lf 900812294652502148) (lf 1153027619828400288) (lf 13087703092) (lf 900812294652502148)) (node (lf 18143888236557) (lf 14967070875) (lf 107761535320076) (lf 18143888236557)) (node (lf 1026915284316078212) (lf 61030009716782) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 35187660800044) (lf 70927023808609) (lf 35187660800044) (lf 35187660800044)))) (node (node (node (lf 1204357) (lf 3825639449) (lf 3522841) (lf 1204357)) (node (lf 1812111379) (lf 1679555) (lf 1135014320964337722) (lf 1812111379)) (node (lf 121506840682645) (lf 140752589668512) (lf 8117288053041151606810) (lf 121506840682645)) (node (lf 10920940896786378440712) (lf 7852564565) (lf 10920940896786378440712) (lf 10920940896786378440712))) (node (node (lf 9463472261) (lf 137451705688218) (lf 3375461) (lf 9463472261)) (node (lf 5838725143) (lf 12544308438262509879316) (lf 5682227753418909384712) (lf 5838725143)) (node (lf 105014032031887) (lf 7449927719) (lf 140749300564016) (lf 105014032031887)) (node (lf 31888924573730) (lf 140754200461496) (lf 31888924573730) (lf 31888924573730))) (node (node (lf 11208302727) (lf 17114341567) (lf 3473785) (lf 11208302727)) (node (lf 101715631349897) (lf 14430126230) (lf 107761266884616) (lf 101715631349897)) (node (lf 123705863938201) (lf 136905372803273) (lf 122060555403356) (lf 123705863938201)) (node (lf 7449468943) (lf 140754468946140) (lf 7449468943) (lf 7449468943))) (node (node (lf 1155085) (lf 1613893) (lf 14228676692) (lf 1155085)) (node (lf 6241361947) (lf 139103322218709) (lf 140746884644876) (lf 6241361947)) (node (lf 3154452519) (lf 1080995317913796782) (lf 3154452519) (lf 3154452519)) (node (lf 106114751766697) (lf 70926889590849) (lf 106114751766697) (lf 106114751766697)))) (node (node (node (lf 1335431) (lf 8120639529) (lf 3522857) (lf 1335431)) (node (lf 1220629) (lf 1925315) (lf 16107765955) (lf 1220629)) (node (lf 18144022454295) (lf 8634112179769926238370) (lf 8781532969282489057306) (lf 18144022454295)) (node (lf 128104447402121) (lf 16712114357) (lf 128104447402121) (lf 128104447402121))) (node (node (lf 10000375941) (lf 8389091357) (lf 3359079) (lf 10000375941)) (node (lf 1253401) (lf 134705007206597) (lf 8559919828922833928200) (lf 1253401)) (node (lf 122608365592719) (lf 127558852821158) (lf 130853695766576) (lf 122608365592719)) (node (lf 401453) (lf 8523833403) (lf 401453) (lf 401453))) (node (node (lf 13194743562244) (lf 17114325167) (lf 3383707) (lf 13194743562244)) (node (lf 405355854314045467) (lf 6241869907) (lf 127552476479496) (lf 405355854314045467)) (node (lf 1008911880453079192) (lf 8255299691) (lf 130857453863016) (lf 1008911880453079192)) (node (lf 131403384938639) (lf 14093889002893577404478) (lf 131403384938639) (lf 131403384938639))) (node (node (lf 24191134965764) (lf 8412634141899923931268) (lf 15302418532) (lf 24191134965764)) (node (lf 51129505521677) (lf 1826911) (lf 107761669537806) (lf 51129505521677)) (node (lf 15503532199) (lf 141303419363505) (lf 15503532199) (lf 15503532199)) (node (lf 8855301943827497320616) (lf 141304359002305) (lf 8855301943827497320616) (lf 8855301943827497320616)))) (node (node (node (lf 1597603) (lf 16711622837) (lf 3522871) (lf 1597603)) (node (lf 117108525703317) (lf 13758931085) (lf 1135032463510175844) (lf 117108525703317)) (node (lf 52229017165839) (lf 15369789637) (lf 127553684439066) (lf 52229017165839)) (node (lf 12416524425) (lf 16443547829) (lf 12416524425) (lf 12416524425))) (node (node (lf 13221666949) (lf 8523358271) (lf 3539303) (lf 13221666949)) (node (lf 31338296188949) (lf 990909030104334484) (lf 81372987424776) (lf 31338296188949)) (node (lf 53330676293657) (lf 57731273498665) (lf 122058944790596) (lf 53330676293657)) (node (lf 11879686285) (lf 16846250171) (lf 11879686285) (lf 11879686285))) (node (node (lf 900803497552822404) (lf 96718788228421268019740704) (lf 13087522846) (lf 900803497552822404)) (node (lf 8043492070650799079562) (lf 14967087323) (lf 8117261023746805940236) (lf 8043492070650799079562)) (node (lf 15369412777) (lf 16846282987) (lf 15369412777) (lf 15369412777)) (node (lf 1450033) (lf 1153061709118423230) (lf 1450033) (lf 1450033))) (node (node (lf 7527046286980775231620) (lf 704518) (lf 16913031292) (lf 7527046286980775231620)) (node (lf 6241361941) (lf 69825364418591) (lf 130851414065166) (lf 6241361941)) (node (lf 1384489) (lf 2056437) (lf 1384489) (lf 1384489)) (node (lf 1080969475564863656) (lf 141304224686305) (lf 1080969475564863656) (lf 1080969475564863656))))) (node (node (node (node (lf 286739) (lf 1564857) (lf 3547567) (lf 286739)) (node (lf 95667109314694) (lf 127556839309448) (lf 1135014320159031342) (lf 95667109314694)) (node (lf 121506572230805) (lf 53332690051105) (lf 140747421515796) (lf 121506572230805)) (node (lf 57727649128457) (lf 8121131093) (lf 57727649128457) (lf 57727649128457))) (node (node (lf 1409392645) (lf 16711622825) (lf 3359063) (lf 1409392645)) (node (lf 7822230220957683957892) (lf 1744981) (lf 13423198254) (lf 7822230220957683957892)) (node (lf 105014166282383) (lf 7047274595) (lf 140748226822176) (lf 105014166282383)) (node (lf 128105521160329) (lf 1693423836756607032) (lf 128105521160329) (lf 128105521160329))) (node (node (lf 122887) (lf 12953575611) (lf 3375481) (lf 122887)) (node (lf 88520954929289) (lf 1540282755446358038) (lf 8117288043145546956808) (lf 88520954929289)) (node (lf 123705863954585) (lf 132506789388489) (lf 1818718) (lf 123705863954585)) (node (lf 7449485359) (lf 8389566557) (lf 7449485359) (lf 7449485359))) (node (node (lf 1155211) (lf 1614019) (lf 13087752250) (lf 1155211)) (node (lf 2214830107) (lf 1810525) (lf 120955675049996) (lf 2214830107)) (node (lf 1026919682362589316) (lf 140203907735783) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 35187660783656) (lf 70927023808577) (lf 35187660783656) (lf 35187660783656)))) (node (node (node (lf 1335429) (lf 8120639541) (lf 3440927) (lf 1335429)) (node (lf 1812127763) (lf 1794253) (lf 1144021520219095098) (lf 1812127763)) (node (lf 121506840682637) (lf 140752589652128) (lf 87971265249306) (lf 121506840682637)) (node (lf 89464347826477860678582280) (lf 7852433461) (lf 89464347826477860678582280) (lf 89464347826477860678582280))) (node (node (lf 10000343173) (lf 4362559541) (lf 3391845) (lf 10000343173)) (node (lf 10671562903) (lf 12544308434414017740820) (lf 76974940848136) (lf 10671562903)) (node (lf 122606218076303) (lf 13208364209916567371814) (lf 120958090969136) (lf 122606218076303)) (node (lf 58277203640354) (lf 140754200363192) (lf 58277203640354) (lf 58277203640354))) (node (node (lf 10134610055) (lf 12819325087) (lf 3539321) (lf 10134610055)) (node (lf 828750302635278484) (lf 122060220809366) (lf 1114120) (lf 828750302635278484)) (node (lf 123708011454621) (lf 136905372803241) (lf 127558113624156) (lf 123708011454621)) (node (lf 97318524477583) (lf 139105000128732) (lf 97318524477583) (lf 97318524477583))) (node (node (lf 1879154692) (lf 5637709828) (lf 14362894422) (lf 1879154692)) (node (lf 18143888187405) (lf 139103322218653) (lf 81373390077966) (lf 18143888187405)) (node (lf 6912548903) (lf 1144045712696983726) (lf 6912548903) (lf 6912548903)) (node (lf 132504104607917) (lf 70926620958785) (lf 132504104607917) (lf 132504104607917)))) (node (node (node (lf 1597575) (lf 8120639513) (lf 3391797) (lf 1597575)) (node (lf 46730922074131) (lf 1925339) (lf 1135024766928781398) (lf 46730922074131)) (node (lf 18144022454287) (lf 1876069) (lf 1261594) (lf 18144022454287)) (node (lf 12416589993) (lf 16980549861) (lf 12416589993) (lf 12416589993))) (node (node (lf 1155205) (lf 4362510365) (lf 3408231) (lf 1155205)) (node (lf 18143619768341) (lf 121510330671253) (lf 76974940848136) (lf 18143619768341)) (node (lf 8191210140627843104918) (lf 130857387704486) (lf 1605700) (lf 8191210140627843104918)) (node (lf 3288702989) (lf 17114833147) (lf 3288702989) (lf 3288702989))) (node (node (lf 21990836584452) (lf 1581121) (lf 3441023) (lf 21990836584452)) (node (lf 405355854179819538) (lf 8255152219) (lf 130851011411976) (lf 405355854179819538)) (node (lf 1368227) (lf 909419) (lf 1368227) (lf 1368227)) (node (lf 131404458745999) (lf 14093889002893577273406) (lf 131404458745999) (lf 131404458745999))) (node (node (lf 774704907278172292) (lf 8412670170696942895236) (lf 15436636262) (lf 774704907278172292)) (node (lf 6241394717) (lf 69825498701911) (lf 1163278) (lf 6241394717)) (node (lf 11745419427) (lf 141303419314353) (lf 11745419427) (lf 11745419427)) (node (lf 1080961229026328744) (lf 141304358904001) (lf 1080961229026328744) (lf 1080961229026328744)))) (node (node (node (lf 7158066364012550996100) (lf 12953526441) (lf 3522881) (lf 7158066364012550996100)) (node (lf 117110136316053) (lf 14832738445) (lf 1135033563021803622) (lf 117110136316053)) (node (lf 86441664369572614550798358) (lf 15638241477) (lf 130852219371546) (lf 86441664369572614550798358)) (node (lf 15637749897) (lf 16443416757) (lf 15637749897) (lf 15637749897))) (node (node (lf 1613957) (lf 8523341883) (lf 3482023) (lf 1613957)) (node (lf 31338296188937) (lf 9003002017000365523092) (lf 84671522357256) (lf 31338296188937)) (node (lf 432363708182921240) (lf 66527500754985) (lf 127556503011396) (lf 432363708182921240)) (node (lf 11812577420) (lf 9372081034554964132026) (lf 11812577420) (lf 11812577420))) (node (node (lf 900812293645844612) (lf 1153027620231119024) (lf 13087604776) (lf 900812293645844612)) (node (lf 8043618171440365453450) (lf 14832853147) (lf 87970325725196) (lf 8043618171440365453450)) (node (lf 15369412781) (lf 1957999) (lf 15369412781) (lf 15369412781)) (node (lf 26941189365801) (lf 2105473) (lf 26941189365801) (lf 26941189365801))) (node (node (lf 1171471) (lf 835590) (lf 17047249022) (lf 1171471)) (node (lf 6241361933) (lf 140202833862815) (lf 87970862596116) (lf 6241361933)) (node (lf 26940786663433) (lf 2007251) (lf 26940786663433) (lf 26940786663433)) (node (lf 1387172460663054356) (lf 141304224686273) (lf 1387172460663054356) (lf 1387172460663054356))))))
set_option maxRecDepth 524288 in
private def p10603 : Prog := (q (q (ReplayFast.packedGroup 6 0x15de02285888ab70324217447180660a042ad441f85a60baa0d3c2690aed038e07181a6858f0414163416b807a05aa1cfc02b01810be6024831a81af08a406b406b812201aa101c2f90159027e1cf809f04050e2610a83a4861f085c2c6428f847e0a3a160c34f05810bbe177830e859b0e24166440b87660f5a1dac3b507ad0a3e1da82fb07ad030e20580c282470e7c050841e816309a4058401f88e611c400f401382460a3c00980848b3f0714294459d80ba0d4402d41ad85b208a42ca80070359166e14a836e8b33011c218459786ae10ea2bdc00b0af5165611480ed01ad164e07b814085ab009416a8270856b09640f340d385b203a4069407581e601d20d6c0d5056a06b22c8c02504dd163e022827e815b02b416542cd841e0e9a139c29d04e509e601c8278816302c4166458d870e0e9a02cc05906a20a222c5c03f04f1162601280548b0f0b4c1454585808e09fa2c1c04704f903ee0918084804f009c07d806e8b03011413e418d82de0cf40c643d5870a0e8a0bbc01f02ee082a121c24307a9075e0eb812701110da61c483a884ab0fcc12a8369079915a61cd809a85bb0b7414c450d886200040374451808a10c2210c0370841057e02282d302bd110622883188177008c05d43bd85ca0eee08283ba86630c7c19842d585aa09fa16bc045004202ea16ac33d0ab90b1e097850c814f00e4053422b84560ef414c42a983aa04ce099808482bf0b5c16a802504fa0154055826f04e209f413f82a906220b1a053c0a702be01f2127c2890881037e06f824f01b907360e68082834f02342b4402b8056112a0c8c04903aa06440d345758416069e06584e0832b06540d34563809215d42bc412d8122007c0ab820b025a074404541d5810a07542b14579809210ba09ac08b026604d41054575810a158c06580c503ab094c0ea436b806201241b54573854e0c1c224456f8122037a2b4c11b05b6034a095c12d025510ae05f841d0855159608e8080849f093c2bc40438086015205dc0bb00a911560168078843b0e5410e443f806210fa116c3b9045904a6094856e824b0144092856e84f70ca413d443786ae0a2a10ec21d07590dee21b837b06311146206843288970aac13741c5838a020a224c2d305d10cde0668336888b00dc0de8076887f067c02d43218026017218ac29d007201e20acc159062904061598380814b0404052431d863a0c841c0443b85b20a2a218c32904fd10be018819900b50eee04880dc83fb0d1c0fe4331853600f415b82788637074c2b1431586360cc418a425183a60222052c091014907261dd8251045506860e48082800b0014040419183220684105442180ce159220ac42108291036210840c840b112c102441b887e10c21bdc451085d0d2e222837a840b106c102428f820601e414780dc80fb019c03e4227844e0d2a06dc3f7087501ae03580da81bf01ac06f408b80d2022a06ec06b01b90a9613482a480ef019c03b427384ce09ca18ac26b062909e6133827884ef099c13b427584ce09d2042c069010901ee033807a80f3019c03c444184ce11221edc3f908810446033811082f7073c0bd41d5839e082a0b5c267051209d2087c0c9021e02920b1c067053e1152087c01300b5021e1ed818a80cb019c14f810f0ae9018e031800b00c9003e0b5800f02c50146034805103aa021a095c12b0415069e0d3820a883b0814210841c8a1b01ac2b444e1809200bc02d422d849e08b226ec0670ae5136e26d80f301ce03dc26e44db89c203fc07684da89c31384075850c8aff061c0f34019801a00640b240a7806a041404880a68af700540b242b58382044c04442b1856a0ac42bd457d809200b402f457b86ba0d6c1c0408980d202220a0c25902810bce14d82f28af30ee4115457784d60e022bac02d00f115ce01b807888af01242b144398872112c22b456d80ce15b22b8c267053a00e418f8274875f01ac04883ae8adf01a42b6c049010915ae07980728ad3024417280dc8acf0a7c0348455821e01e2229c02100e101860198060889300f414d82b704e503be01380ef00dd089602f805d044a033a092c125024e082a21ac16f0aad01f614e807c87bb09441ee409b8136080e10d8202805300a40384353886a114a1a2c24d07ee098a19ac45508a507a61a982c082eb0d140ba833483b309240b981e903b10d2e1a583aa8883089c1c8834f075510ee10f824d03e2097a213c427086b1154223418f842a063a209c43f0825063e0c783a9082610fc226441f8432080a20bc4170891101e203841e885310fc21d4409881211041bd431386260cd220bc451082d0f761dd83dc8833115421a440b840a1064205441188520b2a1edc43508aa10421e8c455084d0f361db83da82f7055c0bd43af85be03721bec3d106fa0f32132c399079d0986132820704c10bce08682b705e50dfe0858067006a01e2088c29f006a044403c42c1844e0eba15ec2bd06fe0b022b2c1bd00f5158e03480868ac3045c2afc047010115760228056835f0d5c0e381ae8ab7069402f44438442098a163c2c708530dec21484510885156600a800f00bd106622a841886d7066402f4083808e020a19bc0c704150b2e15082c684bb0eec116414b8442052c067423b847604ec12e417986d605e419b41a381620b2a0c9c1a30326082a2abc311065d) (q (ReplayFast.packedGroup 6 0x5ce178826481b30364116400d805e00320afc347050505360a682ee82b705c41b0855682af0b9406e409b860a1122018c199006215640318161073a026a003c281000d000e0db8002821b0e1c0868427074d051e11183aa828b0bb415d400f8336003a042c149010904de23f83e708f504d61df81a6826309240f58262825f00b403b4031833200c42bd805e825b054420182628257099c16d412985f60914205411b87ca046a051c2150145049e0a8817e82370e8c076c3530679039e07380f701da143a073c52501ce1462086c2fd0159004e1268012820f05cc0ed40a7857209e2052c2e507760dec098822a80ab011402a40a382da077c0c5409f82e6043204cc105014d01861c78098806700cc18f819f04ee003c04f8060807b0b7c01e82b7020e0bcc0a380a4801b018c006815b0145045e14085708113042c222404f8636013c0e983730112060a006c00d06410436129843481eb151429c82ab0a0d00260118008819b0acc152403980ce00e415880cc81af0adc08640d584460e4c20083ac8133083404c81fe819b099c14d82dc80e30a741bf400380e2000c0d740c7815e0142062c29d02061152037c02d00f500fe12c84688077008c0c3855c80430a7c21040198812108c1574007863e00fa000c007019a00040888525088a04142cb850e800f02bc00084c508a6137c000c001019a00d40888019015e134407b8007036601dc2cb81050981001e057811109a2008426082d90452035c00381b08043041422240018042006406680af018a00ec12784d5086200040eb806e807702bc25a83290076031c25840c5815e0cc406280d509a103be0dc856a81cb0f1412d83f081ab03d4014c1b900e5008600c80af096e06e405780290999006601083af0042033400c8111088a041428985970a75008601084e8807702bc12740218372008200cc0cd007604442228421037a0384082828d06ae057c22880250a32153c114819b01aa15340998019062e09c201dc03b01de06e407240ef86ae057c273403b819a11441738357004a0254145859104e20e3415182ad084a106c18c83110b1d006601d819702ca15ec00c8157024e04d2072c02500e1033607284ff019a0394210829f075e02bc07784c70056130a077c0cd01ca108414f83af0046051429040e5815e03bc25e80ef019a108414f83af0a06039428440ef819a108414f83af015e034c266802b09a100fe01f829b04e903961ab815e819f02bc26740cd819a031406780cd09b2034e02280ba819f137c066c523019a02bc07784ba819b0b5c28240c784f60b0c1ab843705520d8c16882d909660f4c256812f0605031625780af815e0be42a540af815e15e40638049019a0752057c0af075e031427440cb86ae0d92057c563018a0dac09480af050503162918049022e11c40cc8579019e046c06280cb025a039404581370412092c0f981b30256034c114851c819f045c024847106ae15240cc803100920ca409581b306ca07040674117822e14da072c19901c904b62bc80cb018a01a40248267006204b2067c0cf0115052e082831480bb0c54017805d013a00e208dc1330236081c0c840e5839e074407240cf80b6033c0f9412b80e20004218412989ca045e2b18116824f01a40e88176822f04a42bc80c7033200c4024812704da0b540ca81990af20dac024817b039e0d0c08b4129825604a4057c1a50afa00b4024805b088a15b4057835b0296086c0de81fd001d051622585248257067427441178092022c0a281fa81cb0ed42ba40d38aa204ac28e80e501a9033e0578221019d001608b800501a507de07980ff0a49075e26480f509a1030620680c0833b06e4014410d805e043208ec11d0abd064e10e83ad0726059a0c1c19303ed04a61368368821f0dcc0fb410d821a043a028c0510a550496183841e81f70124066812480a3014405fc1b700510026004805480cb085c1d440138432082a005c00b0025014605f84e900a214ac01b85670272060c2a1400b801603ea028c0bf09d2014426780650252150c2a382a90a95065619b819500b50146267805103ae09b419b819c830700941388591071a0114169858104fe15dc02b80ab0622060c220839e879b0fd41e6419d809200c421f40cd806203340ce457f8492097a0afc15f051505fe2018260817f16340bf408784e605bc05f8086835b03b40d6417f82fe14aa2b7c0e7045203520bfc52302fe152c04bc259012d05fe0bf84ce865f039c0a1417f804a09c42c88259071a0d7c0da85890afe05fc197858e812f071c0da81e48013025c004437b820a15ba197c31106f60cba214c429089910fe02e843f050516362c685228b2b113420d83188b1b14ac0fcc457038207e22c4c1b5056907e60da81f884030b6407482e883f309640f2406b820a01aa044c1d10112092c0fc4197832e08040074133809e04ca16dc28708d5049e0e8812701150b56141805e85a7011416a42a985a610da08dc0490551035616d811b01a906760ce805a88a706e422944e1802200740b044358166082a1dac0c509c10da6141836a86b702bc06740a7814e09e203ac2d90b2900860108074867b08fc1da420f841e0da2139c33d086900e601c827284f30a7413c415986b60562113c393044d06c61ab81b0875f0a74210407d807201f2083c107075d) (ReplayFast.packedGroup 6 0x60c1be847b07be0fcc032846500ee0b341dc80d9088e05cc22e830107a211b4101818a80cb016c23c8059051a004403c837d07e611fc02f8469030611ec1ef801d0036005c00f839b0ad201941e7845908da0ec406e830e80b7016402d80850722036c01f83f908f1021600e801b0022005c00f805f08d2077402c826b04ce11ec1f7803f010a11941cd81b1080a0ddc191847502c60e140a3408580be11a423d821107de0164166844f080e08ec117845d08ce036411b845a80b711e4058803f013e021402c826b07f20fcc06a805b02ea037c02f8059052609a403b80d902aa0c0404e81a308f611fc22e846d014211ba03bc01d0022005c00d801f08f611fc233807708ca03b416640df80be01642b4815502ba036400e8011002e006c00f847b08fe119c03b847508ee0e1419d811a80b701640428011002e037c2b4805b01e9037e0df84e08143084408640658142019206ec23d088e0cd403b83d68163017c06e8469016211ca06ec0590722036e05f8472813f148c02c808500be027c2b4847308d2016409d846508ba0364117846681ab017c23440bf80be11a402c83e9036211fa058c3ef08f5021602c82930036037c042805f00b2054c116846708d208c422d408589b6116a02fc059010a016402f8399036211fc06d80b108e502ce02c826704d20512058c05904ce09a40a2805e813b0274058405f80be11b2058c39900cb099c13482f1057d01861e882ca80bf017c02c806101aa019423c40a3872211ea032c35f00b20edc0be826b04d20d9c1c08477072e0e441cd80b108ea11ec23282730852083a030c47f08f20164135826700c20e5c05f832280c302cc06d847303fe11ec02f826708ea11ac1a0806108c601940ad847706860a0a032c06108c607fc23d805f08ea0d0421e8419082a111c051812d08c211640f7812680c302cc0ff847b00be11d41a0838700b207ac124817b0256119422c8061082e019206dc03f00b20f9423d847901ba0d3423540b380b202161ff847880ef02cc083405f88be017c23c805903e20ffc235835106f1017e22f805904d611e40ba83ff07b604c401f847b01b611fc2cd83e503b20214239405980ee11e402c8011002e03d402f8129069a11ea03bc0590022005c07a805f08f2099c0af828306720d0c09e807707be11f41c18389089a104c10a80f500a611d40c6847681670bd417b80b308dd04f602c845e82570544221412980b20752083c2fb08b9016602c8478816709a405982ce813f007400880170036027a02cc0590329027e234801f027a116202cc14908fa027c02c83f708fd027e0a4847d00b20dc41ef809f048e0d2419c826b02ea04ac1d98129020e11dc23a846302b60d8421c8242825304ac0a7409f8292087c1a4834f067209ac0ba807707be100c1fb847f0252127c251849d091a126c1ea844708320cd40ad833d051e121c17b8483013e125a094c339069e0d240a4821f00ee100c1fb847f07be0ecc1358175003a004400b801b08ee11ec23a8467003e08fc1ea844708320cd40ad83d70252118c17b845d013e11ba0a7c05103bd05261a4834f067209ac0ba814907be11f423b847b08ea11a41c18211062216541d2412b829e04ac0d280f4825704ac0cc814e82c70ddc0cc812a829f099c008801708fa016423c837703a1051e1d0845f03ba09ac1ba8333025611dc0eb8053039d04d6135816d02de118c0bc847682530f8c094412d842e05da06ec391028d035612683cc80b30f0402c4033850200ca03bc47d00b300fc09a8059003a004400b801b08f60fac00f40598292037423c80d504420c3402c81ef068a04b4125807680b311e406a846b00b20074133815f02c903562358479029203741338011002e03540bf81b6826b064c23c40dd81ba052206ac0d508fd037606e80d5029e09341238135091e0e54119848a829f053c06e822304bd053e06e814f03da07ea0a7c0dd043a058a0a4c16908d103760b48469007e11ec1f580d5003a004400b801b003e00fc1f5814f01c20a4c00d814901ba11fc11a816708cd053e0c8814f08b5059e126825c81ab035423e81af007d04d614a8293048e04d206ac21d007e064c0fe81b9003a004406a849503d2059a0fec4a107c612620c9c1b9044600740088192837305a424981fd092105a623e8207037208740b44207837207fe0fe846a83270b040c94169847212220b1c01d0022058c0b441fd84ce0d3414141b9837200fa0fdc01d0022088c0c941df84ce14da0edc2ff07b9075e058847683ab099c008801703a30b5416d4085802e02120e7c16f031d05161cc814483730fb423d41b780b60a120d8c3b7034d04c614a817f043e04c41b741af87c211ea058c0b108bd0596008816482c7089c0b0403f807e058a0c5c2c908dd02c619f847a80ef0a4c0588302807f00fc296828d084100fe03b852703ba01dc130803e80ef01dc296828d0842058e133818a817f0d1c2354077851a099c00880bf02c60dfc03b40bf817e13b20cbc17d016a016a07ac267050a11aa05fc0bf01e9065623582670505064600e8011002e006c00f4077857a01da07ac2670a7101de07a846c805f00bc0828076831714e40ce84ec828f0fec0a3418387f20df20bfc21f03e20d12051c341014505ee1ff821903d615fa067c52b019e13da0bbc3870751))) (q (ReplayFast.packedGroup 6 0xd2a005c523000a12f4002850104b2061c0da81e68013034400281390016004c03580fd038a132c0118047010609fc2ae8043039605c40c480b9040a0204207811f0136161c0d580088037003c03680010016005427b401389e612e401d84ee801f003c0108018801f14ac00d8013008a148c05d800e8027145c00d85230ac2004c0fc84f68027006c2918019005e004c00780e30672134c01c801d09ad004e00984ce805f07740e2805d09ed007619480588037006401b8567038a13da00cc5430023003c00885168027045c2a44011811a01d2007c0050a09003625e80c709dd0016088800d000a0ebc29b40058a860014006800f0a6e0a7400884f3002601bc0a581b3035a1442009c0710a4603dc18484cb0b02163c19380130a220b1c04c85730a61004e07b82d90876080403a856f05d60d641c582a1011e1042008c00d001e14dc0388523012a0c2407b82590286164c05481b5056a07940c38181030a070c061400f801a003c036800100e214fa002c011000a003400c84208023006c002c047001a003c01a801d086200440188089037a11141d784210a4600bc07082910612001400985148063011c2cf807100910046023801d086201fc006800f002a02240de85230aca00142c182c300220a740b5807d020a0a7403380610a36015c18e82e100bd00460448523008e159403f80950021007603680010112003c0e28532801b007400680c709f20074136800f006a00fc0de8445050600c201fc00d00370714297400d801a006c00e400d803a031c136800f006a011c01f8431001a02242918309037a111421080e10522012e0098054801b011c00e800f001a01262918081000a159408981c5010e016a006c26d001900fe00e826d001e01b4000800d821603240978283001900b622a806f01c206cc016401d803a01b401f804d00010076025803f001e09b4143801780da000429182d30612005c25c801d0091005e03680010a460b4c136807f002d012e01f806d0002148c02682d300a209b425c8017802e011c2b284d2807f00fc025804d85a61342025c00f0a9e00fe044803f00960b4c02884b8809700fc169801e807f04e4007803f09a9003e036833900020224007401f838a132a007c00f002b0714295400f804a01b419c800100e214da000c001001e13a2009c199010607040f98257028602d42178015009601342bd81610626004c1b7401d837a108418d825103a60a4402084a7094a12ac13f81a9064a12a41b6836f06ea076a007c5490a46013c2a1801f063e045c04181c100ca06f41b9819b001e00740fa4065800a011c02d814b00d602ec267401f8a46013c2a1801f008e02040028113010616140e0832500d2016c032806b0056167a035c1c50a0101a60cf81bd021d01961dd806b052e07241b7405b838a144200fc04700fe159400f801709a5007e00f80bb0021015e171835d00b5013e27b85230a86013c2a48117099e0c7c0ac8045017609e41538309053a019c07b82e905a2016c1ae80770a09013e0278057018e14fa02bc52306be14fc02b84d4809f013c02ec0510a6d013e0de804e80030004274852300ba150c032855509f606841d7853280cb0c2418f811704f20a9c1008061039a045c25c84f1008a02ec0a584ee80c3135c27e851f008a02ec04085650a16044c1de855280bb150c2918055039a13da00bc4b9099a157c0158113002e0ef425e4055810a13f2008c07909e90006291805d0022015427580010552025c271405d8022015427340578122014202ac0550a46150c2a583af0552025c29840558a86148c02a8057055214f202ac0550092150202ac05d03ba01542a0405d80a21502008c4e9012600442a44019853a14ea008c52300220c242a14011802214dc02e84ce8023148c0228011053a150429d858f0b0202ec1958503058e144c074801880230114034852300c20c7c2c582a70a86080405d851700221412030c04505ea148c2a0853b000214a42c7832d0b0202ec28182c701ce144c0a080650402045408c806081270bd400f80488123077402a402580a213da00fc025003d015e00080508093031c02b8050805b00b402484570ada070408981e3032e04fa043c1050122055c2984079800a02040898078810b011c2a0802b0abe1594002850b0226154c1de851e80bb0a04016804900ba12ac1858133044901e62818513077a14f203bc279014e0402032c259065d015e00084d680ab011401280550b1e015c043827080c310ac056401985b210ec10082eb06aa0e2c1508018806715ec019405f81260332008c0110149016e008829880b3071c0654039851200e201fc02505a61574138826f0b1e0e341558311063216042bb84330156084c060401f84e209bc2c7838d06220c642c08577085a02ac030401d80fa048c13c401b818e13da00bc4c109a2132400284b8802311e40ff8017002211aa00bc0b30035004623c826705060a1402983510672035423d846d003e117c1c38011026a07840c7401180b211e40d8839b04aa006c00e82670506004400b82850b3a053406a8485046e120200fc0d5003a04dc01f401d80b2006c1fe84788037017c234801d0022005c00d801f00b6016405f83ef0145016e01f805900b60f241e581a680b70164008828d00b601e4149801d04d2005c00d801f08f2) (q (ReplayFast.packedGroup 4 0x150c0138504801b000c05780050a92166427b4003800a14ac0018000801314340004005800200140ce800d0026002429b800f8332035c0074015827207da009c001001a03e428240118002067429b400f81e6148a006c0290001001629581c50009002607f8542800b14ac2a58009000200140dd807301f203ac0798523001a00f4007400d81f613ba002c001000a07dc07f800c801f03ec278400d81f613e2005c1b300e500160028000801314dc00a8024800b06ec039400189d200040078109053e1372000c543006e0014036800b0012014c00981bd088a02bc03d80e105220044081852300020c2419c8537005600342cc804a802700240028013018e00ac00d84ee8027002c29b4009801601b400480130a46000419c8287002e001428180d30999004e22281030031002e14e842100da002c00980010a46004400e801f01e20c2402984f70ada044c0a080ce803f166400f81c50a69007e18485830586011c0408113023a071429882e506060f4c1ec80e50a590076184829d000a006c280802d09dd006e002806a8027031400c400b875e0026002801b0022034400485230016034c00f801301a603c418484cb028209640da811302860ad40f280b7017a05b40e082410116081420e8041081e09fc13e8121064e049416283c3078e) (ReplayFast.packedGroup 2 0x108a600440018001000a00a407f80f901d6134425e803d097d001600080ef0a45000e00080050006066400380110012003c00a85230192156c0318041050210c42a440098022000c0cc80010012002c18f8032801300140048548800f004400680070002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10603 : (runProg 5 (evenMask 217) (s10603,get4 s10603 0) p10603).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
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
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h30 h36 h38 h44 h54 h56 h72 h82 h85 h94 h99 h103 h104 h108 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6641 u44 44) u54 54) u108 108) u118 118)
  have u89 := (R (R (R (R Z6642 u44 44) u54 54) u108 108) u118 118)
  have u59 := (R (R (R (R Z6643 u44 44) u54 54) u108 108) u118 118)
  have u123 := (R (R (R (R Z6644 u44 44) u54 54) u108 108) u118 118)
  have u35 := (R (R (R (R (R Z7779 u44 44) u54 54) u99 99) u108 108) u118 118)
  have u40 := (R (R (R (R (R Z7800 u44 44) u54 54) u104 104) u108 108) u118 118)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have u39 := (R u40 (R u37 (R u35 Z1959 35) 37) 40)
  have u168 := (R (R u40 (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) 40) u56 56)
  have u194 := (R u168 Z3689 168)
  have u196 := (R u168 Z3690 168)
  have u198 := (R u168 Z3691 168)
  have u199 := (R u168 Z3692 168)
  have u201 := (R u168 Z3694 168)
  have u202 := (R u201 Z3756 201)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u197 := (R u198 Z3854 198)
  have u193 := (R u194 Z3866 194)
  have u195 := (R u196 Z3868 196)
  have u192 := (R Z3890 u200 200)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3353 u197 197)
  have u134 := (R Z3373 u195 195)
  have u135 := (R Z3382 u193 193)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3472 u200 200)
  have u149 := (R Z3517 u193 193)
  have u152 := (R Z3550 u202 202)
  have u162 := (R Z3633 u195 195)
  have u163 := (R Z3642 u193 193)
  have u165 := (R Z3661 u193 193)
  have u174 := (R Z3743 u195 195)
  have good : Claims4 f s10603 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u82 Z1347 82),Z3309,(R u1 Z3 1)⟩,⟨(R (R (R (R Z322 u5 5) u8 8) u39 39) u135 135),Z1860,Z4136,(R (R (R (R Z322 u5 5) u8 8) u39 39) u135 135)⟩,⟨Z698,(R Z2432 u103 103),(R (R Z7235 u54 54) u118 118),Z698⟩,⟨Z996,(R (R u121 (R Z2945 u89 89) 121) u123 123),Z996,Z996⟩⟩,⟨⟨(R u1 Z36 1),(R u91 Z1426 91),Z3620,(R u1 Z36 1)⟩,⟨Z504,(R u57 Z2067 57),(R Z4716 u56 56),Z504⟩,⟨Z750,(R u82 Z2587 82),(R (R Z7450 u54 54) u118 118),Z750⟩,⟨Z1032,Z3052,Z1032,Z1032⟩⟩,⟨⟨Z88,(R u27 Z1570 27),Z3833,Z88⟩,⟨(R Z588 u44 44),(R Z2169 u108 108),(R (R Z6776 u54 54) u118 118),(R Z588 u44 44)⟩,⟨(R (R Z801 u8 8) u144 144),Z2662,(R (R Z7766 u54 54) u118 118),(R (R Z801 u8 8) u144 144)⟩,⟨Z1148,Z3158,Z1148,Z1148⟩⟩,⟨⟨Z191,(R Z1656 u94 94),(R (R Z3992 u8 8) u72 72),Z191⟩,⟨Z671,(R u101 Z2313 101),Z6940,Z671⟩,⟨(R u82 Z930 82),Z2824,(R u82 Z930 82),(R u82 Z930 82)⟩,⟨Z1206,Z3265,Z1206,Z1206⟩⟩⟩,⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u33 33) u129 129),(R u91 Z1387 91),Z3341,(R (R (R (R u1 Z18 1) u5 5) u33 33) u129 129)⟩,⟨(R (R Z350 u72 72) u103 103),(R (R (R Z1869 u99 99) u104 104) u108 108),(R Z4456 u56 56),(R (R Z350 u72 72) u103 103)⟩,⟨Z706,(R u40 Z2450 40),(R (R Z7280 u54 54) u118 118),Z706⟩,⟨Z1009,(R u57 Z2950 57),Z1009,Z1009⟩⟩,⟨⟨(R u1 Z42 1),(R u30 (R u21 Z1455 21) 30),Z3718,(R u1 Z42 1)⟩,⟨(R u27 Z518 27),Z2134,(R (R (R Z4839 u8 8) u36 36) u72 72),(R u27 Z518 27)⟩,⟨Z759,(R u35 Z2600 35),(R (R Z7649 u54 54) u118 118),Z759⟩,⟨(R u21 Z1044 21),(R (R Z3076 u44 44) u59 59),(R u21 Z1044 21),(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z115 65),(R u91 Z1584 91),Z3859,(R u65 Z115 65)⟩,⟨Z602,(R (R (R Z2217 u99 99) u108 108) u123 123),(R (R Z6790 u54 54) u118 118),Z602⟩,⟨Z813,Z2686,(R (R (R (R Z7827 u44 44) u54 54) u108 108) u118 118),Z813⟩,⟨Z1158,Z3187,Z1158,Z1158⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z1703 65) 101),(R (R Z4008 u8 8) u72 72),(R u101 (R u65 Z233 65) 101)⟩,⟨Z675,(R (R Z2351 u38 38) u174 174),(R (R (R (R Z7019 u44 44) u54 54) u108 108) u118 118),Z675⟩,⟨(R u82 Z934 82),Z2841,(R u82 Z934 82),(R u82 Z934 82)⟩,⟨Z1232,Z3274,Z1232,Z1232⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u27 Z1401 27),Z3508,(R u65 Z23 65)⟩,⟨(R u65 Z437 65),(R u101 Z1892 101),(R Z4516 u36 36),(R u65 Z437 65)⟩,⟨Z715,(R u57 Z2490 57),(R (R Z7340 u54 54) u118 118),Z715⟩,⟨Z1021,(R u121 Z2973 121),Z1021,Z1021⟩⟩,⟨⟨(R u82 (R u65 Z64 65) 82),(R u30 Z1503 30),Z3780,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u91 Z548 91),Z2148,Z6725,(R u91 Z548 91)⟩,⟨Z766,Z2621,(R (R Z7679 u54 54) u118 118),Z766⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u149 149),Z3105,(R (R u21 (R Z1067 u5 5) 21) u149 149),(R (R u21 (R Z1067 u5 5) 21) u149 149)⟩⟩,⟨⟨(R u65 Z126 65),(R u91 Z1592 91),Z3875,(R u65 Z126 65)⟩,⟨Z618,Z2276,(R (R Z6871 u54 54) u118 118),Z618⟩,⟨Z822,Z2692,(R (R Z7843 u54 54) u118 118),Z822⟩,⟨Z1182,(R (R Z3210 u94 94) u118 118),Z1182,Z1182⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u38 38) u134 134),(R (R (R (R Z1735 u33 33) u36 36) u38 38) u162 162),(R (R Z4022 u8 8) u72 72),(R (R (R (R Z270 u5 5) u8 8) u38 38) u134 134)⟩,⟨Z684,Z2374,(R (R Z7065 u54 54) u118 118),Z684⟩,⟨(R u27 Z954 27),Z2890,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1245,(R (R Z3288 u56 56) u192 192),Z1245,Z1245⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u91 Z1421 91),Z3572,(R u65 Z31 65)⟩,⟨Z475,(R (R u101 Z1904 101) u103 103),(R Z4660 u56 56),Z475⟩,⟨Z727,(R (R Z2563 u18 18) u54 54),(R (R Z7385 u54 54) u118 118),Z727⟩,⟨(R u82 Z1027 82),(R u121 Z2978 121),(R u82 Z1027 82),(R u82 Z1027 82)⟩⟩,⟨⟨(R u65 Z68 65),(R u30 Z1513 30),Z3787,(R u65 Z68 65)⟩,⟨Z567,Z2163,(R (R Z6745 u54 54) u118 118),Z567⟩,⟨Z777,Z2647,(R (R Z7753 u44 44) u108 108),Z777⟩,⟨(R u30 (R u21 Z1103 21) 30),(R u121 Z3138 121),(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩⟩,⟨⟨Z187,(R u30 Z1620 30),(R (R Z3976 u8 8) u72 72),Z187⟩,⟨Z647,(R u37 Z2285 37),(R (R Z6910 u44 44) u108 108),Z647⟩,⟨(R u82 (R u65 Z866 65) 82),(R u37 (R u21 Z2720 21) 37),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1195 u85 85),Z3245,(R Z1195 u85 85),(R Z1195 u85 85)⟩⟩,⟨⟨(R Z295 u72 72),Z1763,(R (R (R Z4036 u8 8) u56 56) u72 72),(R Z295 u72 72)⟩,⟨(R u30 Z688 30),Z2389,(R (R Z7160 u54 54) u118 118),(R u30 Z688 30)⟩,⟨(R u91 Z980 91),(R Z2910 u104 104),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1251 u72 72),Z3301,(R Z1251 u72 72),(R Z1251 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R (R Z1356 u89 89) u94 94),Z3310,(R u1 Z6 1)⟩,⟨(R (R (R (R Z323 u5 5) u8 8) u39 39) u135 135),(R (R (R Z1865 u99 99) u104 104) u108 108),Z4248,(R (R (R (R Z323 u5 5) u8 8) u39 39) u135 135)⟩,⟨Z699,(R Z2434 u103 103),(R (R Z7254 u54 54) u118 118),Z699⟩,⟨Z1006,(R u57 Z2947 57),Z1006,Z1006⟩⟩,⟨⟨(R u1 Z37 1),(R u91 Z1427 91),Z3707,(R u1 Z37 1)⟩,⟨Z506,(R u57 Z2070 57),Z4724,Z506⟩,⟨Z752,(R Z2588 u118 118),(R (R (R (R Z7471 u44 44) u54 54) u108 108) u118 118),Z752⟩,⟨Z1033,(R (R Z3073 u44 44) u59 59),Z1033,Z1033⟩⟩,⟨⟨(R u1 Z89 1),(R u27 Z1571 27),Z3835,(R u1 Z89 1)⟩,⟨(R Z589 u44 44),Z2170,Z6783,(R Z589 u44 44)⟩,⟨(R (R Z803 u8 8) u144 144),Z2679,(R (R (R (R Z7820 u44 44) u54 54) u108 108) u118 118),(R (R Z803 u8 8) u144 144)⟩,⟨(R u21 Z1150 21),(R u30 Z3168 30),(R u21 Z1150 21),(R u21 Z1150 21)⟩⟩,⟨⟨(R Z192 u72 72),Z1657,(R (R Z3996 u8 8) u72 72),(R Z192 u72 72)⟩,⟨Z672,(R u101 Z2316 101),Z6977,Z672⟩,⟨(R u82 Z931 82),(R (R (R Z2827 u39 39) u56 56) u183 183),(R u82 Z931 82),(R u82 Z931 82)⟩,⟨(R (R (R Z1224 u8 8) u56 56) u152 152),Z3267,(R (R (R Z1224 u8 8) u56 56) u152 152),(R (R (R Z1224 u8 8) u56 56) u152 152)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R u91 (R Z1393 u89 89) 91) u123 123),Z3432,(R u65 Z19 65)⟩,⟨(R Z352 u103 103),(R (R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39) u165 165),Z4468,(R Z352 u103 103)⟩,⟨Z708,(R (R Z2483 u104 104) u108 108),(R (R Z7290 u54 54) u118 118),Z708⟩,⟨(R Z1011 u18 18),(R u57 Z2952 57),(R Z1011 u18 18),(R Z1011 u18 18)⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R Z1495 u85 85) u89 89) u94 94),Z3724,(R u1 Z44 1)⟩,⟨(R u27 Z522 27),Z2135,(R (R (R Z4861 u8 8) u36 36) u72 72),(R u27 Z522 27)⟩,⟨Z761,(R u35 Z2606 35),(R (R (R (R Z7670 u44 44) u54 54) u108 108) u118 118),Z761⟩,⟨(R u21 Z1055 21),(R Z3100 u123 123),(R u21 Z1055 21),(R u21 Z1055 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u91 Z1585 91),Z3861,(R u65 Z116 65)⟩,⟨Z605,(R (R Z2219 u108 108) u123 123),(R (R Z6826 u54 54) u118 118),Z605⟩,⟨Z815,Z2688,(R (R (R (R Z7830 u44 44) u54 54) u108 108) u118 118),Z815⟩,⟨(R u21 Z1162 21),Z3196,(R u21 Z1162 21),(R u21 Z1162 21)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z1704 65) 101),(R (R (R Z4012 u8 8) u36 36) u72 72),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u30 Z679 30),(R (R Z2353 u38 38) u174 174),(R (R Z7020 u44 44) u108 108),(R u30 Z679 30)⟩,⟨(R u82 Z935 82),Z2850,(R u82 Z935 82),(R u82 Z935 82)⟩,⟨Z1236,Z3276,Z1236,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u27 Z1402 27),Z3512,(R u65 Z25 65)⟩,⟨(R u65 Z441 65),(R u101 Z1898 101),(R Z4540 u56 56),(R u65 Z441 65)⟩,⟨Z724,(R u121 Z2516 121),(R (R Z7359 u54 54) u118 118),Z724⟩,⟨Z1022,(R u121 Z2974 121),Z1022,Z1022⟩⟩,⟨⟨(R u65 Z65 65),(R u30 Z1507 30),Z3783,(R u65 Z65 65)⟩,⟨(R u91 Z557 91),Z2152,Z6726,(R u91 Z557 91)⟩,⟨Z768,(R (R Z2641 u99 99) u123 123),(R (R Z7682 u54 54) u118 118),Z768⟩,⟨Z1095,(R u57 Z3106 57),Z1095,Z1095⟩⟩,⟨⟨Z141,(R u91 Z1596 91),Z3880,Z141⟩,⟨(R (R Z640 u5 5) u141 141),(R u37 Z2278 37),(R (R Z6875 u54 54) u118 118),(R (R Z640 u5 5) u141 141)⟩,⟨(R Z827 u72 72),Z2693,(R (R Z7846 u54 54) u118 118),(R Z827 u72 72)⟩,⟨Z1184,Z3211,Z1184,Z1184⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134),Z1760,(R (R Z4024 u8 8) u72 72),(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134)⟩,⟨(R u30 Z685 30),Z2377,(R (R Z7115 u54 54) u118 118),(R u30 Z685 30)⟩,⟨(R u91 Z967 91),Z2892,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1248 u72 72),Z3292,(R Z1248 u72 72),(R Z1248 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u91 Z1423 91),Z3575,(R u65 Z32 65)⟩,⟨Z497,(R u101 Z1936 101),Z4668,Z497⟩,⟨Z728,(R u82 Z2571 82),(R (R Z7389 u54 54) u118 118),Z728⟩,⟨(R u82 Z1028 82),(R u121 Z2979 121),(R u82 Z1028 82),(R u82 Z1028 82)⟩⟩,⟨⟨(R u82 (R u65 Z69 65) 82),(R u27 Z1559 27),Z3789,(R u82 (R u65 Z69 65) 82)⟩,⟨Z576,(R Z2164 u108 108),(R (R Z6757 u44 44) u108 108),Z576⟩,⟨Z787,Z2649,(R (R Z7756 u54 54) u118 118),Z787⟩,⟨(R u30 Z1109 30),(R u121 Z3144 121),(R u30 Z1109 30),(R u30 Z1109 30)⟩⟩,⟨⟨(R Z188 u72 72),(R u30 Z1622 30),(R (R Z3980 u8 8) u72 72),(R Z188 u72 72)⟩,⟨Z665,(R u37 Z2291 37),Z6917,Z665⟩,⟨(R u82 Z920 82),(R u101 Z2738 101),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1199,(R Z3259 u123 123),Z1199,Z1199⟩⟩,⟨⟨(R Z296 u72 72),(R (R (R (R u35 (R Z1786 u33 33) 35) u36 36) u39 39) u163 163),(R (R Z4040 u8 8) u72 72),(R Z296 u72 72)⟩,⟨Z689,Z2392,(R (R Z7167 u54 54) u118 118),Z689⟩,⟨Z985,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z985,Z985⟩,⟨(R Z1252 u72 72),Z3303,(R Z1252 u72 72),(R Z1252 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R u27 (R Z1377 u25 25) 27) u59 59),Z3315,(R u1 Z9 1)⟩,⟨(R (R Z348 u72 72) u103 103),(R (R (R Z1866 u99 99) u104 104) u108 108),Z4372,(R (R Z348 u72 72) u103 103)⟩,⟨Z702,(R u40 Z2437 40),(R (R (R (R Z7275 u44 44) u54 54) u108 108) u118 118),Z702⟩,⟨Z1007,(R u57 Z2948 57),Z1007,Z1007⟩⟩,⟨⟨(R u1 Z39 1),(R u91 Z1428 91),Z3712,(R u1 Z39 1)⟩,⟨Z507,Z2112,(R (R (R Z4803 u8 8) u36 36) u72 72),Z507⟩,⟨Z755,Z2594,(R (R Z7476 u54 54) u118 118),Z755⟩,⟨Z1034,(R Z3074 u59 59),Z1034,Z1034⟩⟩,⟨⟨(R u35 (R u1 Z92 1) 35),(R u27 Z1572 27),Z3841,(R u35 (R u1 Z92 1) 35)⟩,⟨Z593,(R u35 Z2181 35),(R (R Z6786 u44 44) u108 108),Z593⟩,⟨Z809,Z2680,(R (R Z7822 u44 44) u108 108),Z809⟩,⟨(R u21 Z1151 21),(R u30 Z3174 30),(R u21 Z1151 21),(R u21 Z1151 21)⟩⟩,⟨⟨(R Z193 u72 72),(R Z1658 u94 94),(R (R Z4000 u8 8) u72 72),(R Z193 u72 72)⟩,⟨Z673,(R u101 Z2317 101),(R (R Z6994 u44 44) u108 108),Z673⟩,⟨(R u82 Z932 82),(R (R (R Z2829 u39 39) u56 56) u183 183),(R u82 Z932 82),(R u82 Z932 82)⟩,⟨(R (R (R Z1225 u8 8) u56 56) u152 152),Z3270,(R (R (R Z1225 u8 8) u56 56) u152 152),(R (R (R Z1225 u8 8) u56 56) u152 152)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u27 Z1397 27),Z3439,(R u65 Z21 65)⟩,⟨(R u1 Z411 1),(R u101 Z1890 101),Z4508,(R u1 Z411 1)⟩,⟨Z710,(R (R Z2486 u104 104) u108 108),Z7301,Z710⟩,⟨(R Z1013 u18 18),(R u57 Z2954 57),(R Z1013 u18 18),(R Z1013 u18 18)⟩⟩,⟨⟨(R u65 Z62 65),(R (R Z1496 u89 89) u94 94),Z3775,(R u65 Z62 65)⟩,⟨(R u27 Z531 27),(R Z2140 u44 44),Z6715,(R u27 Z531 27)⟩,⟨Z764,(R u35 Z2613 35),(R (R Z7672 u44 44) u108 108),Z764⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u149 149),(R (R Z3101 u108 108) u123 123),(R (R u21 (R Z1063 u5 5) 21) u149 149),(R (R u21 (R Z1063 u5 5) 21) u149 149)⟩⟩,⟨⟨(R u65 Z117 65),(R u91 Z1586 91),Z3862,(R u65 Z117 65)⟩,⟨Z608,(R (R (R Z2220 u99 99) u108 108) u123 123),(R (R Z6845 u54 54) u118 118),Z608⟩,⟨Z816,Z2690,(R (R Z7834 u54 54) u118 118),Z816⟩,⟨(R u21 Z1164 21),(R (R Z3208 u94 94) u118 118),(R u21 Z1164 21),(R u21 Z1164 21)⟩⟩,⟨⟨Z247,Z1712,(R (R Z4016 u8 8) u72 72),Z247⟩,⟨(R u30 Z681 30),Z2367,(R (R Z7021 u44 44) u108 108),(R u30 Z681 30)⟩,⟨(R u27 Z941 27),(R Z2855 u103 103),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1238,Z3277,Z1238,Z1238⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u27 Z1403 27),Z3515,(R u65 Z26 65)⟩,⟨Z459,(R u101 Z1899 101),(R (R Z4576 u36 36) u56 56),Z459⟩,⟨Z725,Z2537,Z7360,Z725⟩,⟨Z1025,(R u121 Z2976 121),Z1025,Z1025⟩⟩,⟨⟨(R u65 Z66 65),(R u30 Z1510 30),Z3784,(R u65 Z66 65)⟩,⟨Z565,Z2160,Z6727,Z565⟩,⟨Z770,(R (R Z2644 u99 99) u123 123),(R (R Z7685 u54 54) u118 118),Z770⟩,⟨(R u30 (R u21 Z1097 21) 30),(R u57 Z3118 57),(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩⟩,⟨⟨(R (R (R Z163 u8 8) u36 36) u132 132),(R u91 Z1597 91),Z3881,(R (R (R Z163 u8 8) u36 36) u132 132)⟩,⟨(R (R Z642 u5 5) u141 141),(R u37 Z2281 37),(R (R Z6878 u54 54) u118 118),(R (R Z642 u5 5) u141 141)⟩,⟨(R Z828 u72 72),(R u37 Z2714 37),(R (R Z7849 u54 54) u118 118),(R Z828 u72 72)⟩,⟨Z1193,(R Z3233 u59 59),Z1193,Z1193⟩⟩,⟨⟨(R (R (R Z272 u5 5) u38 38) u134 134),Z1761,(R (R Z4028 u8 8) u72 72),(R (R (R Z272 u5 5) u38 38) u134 134)⟩,⟨Z686,Z2382,(R (R Z7134 u54 54) u118 118),Z686⟩,⟨(R u91 Z971 91),Z2894,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1249,Z3294,Z1249,Z1249⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u91 Z1424 91),Z3579,(R u65 Z33 65)⟩,⟨Z498,(R u101 Z1938 101),Z4688,Z498⟩,⟨Z733,(R u82 Z2577 82),(R (R Z7392 u54 54) u118 118),Z733⟩,⟨(R u82 Z1029 82),(R u121 Z2981 121),(R u82 Z1029 82),(R u82 Z1029 82)⟩⟩,⟨⟨(R u65 Z70 65),(R u27 Z1560 27),Z3792,(R u65 Z70 65)⟩,⟨Z577,(R Z2165 u108 108),(R (R Z6761 u54 54) u118 118),Z577⟩,⟨Z796,Z2651,(R (R Z7760 u54 54) u118 118),Z796⟩,⟨(R u82 Z1133 82),(R u121 Z3149 121),(R u82 Z1133 82),(R u82 Z1133 82)⟩⟩,⟨⟨(R Z189 u72 72),Z1631,(R (R Z3984 u8 8) u72 72),(R Z189 u72 72)⟩,⟨Z666,(R u101 Z2304 101),Z6926,Z666⟩,⟨(R u82 Z924 82),(R u101 Z2740 101),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1201,(R Z3260 u123 123),Z1201,Z1201⟩⟩,⟨⟨Z298,(R (R (R (R u35 (R Z1787 u33 33) 35) u36 36) u39 39) u163 163),(R (R Z4044 u8 8) u72 72),Z298⟩,⟨(R u30 Z690 30),Z2401,(R (R Z7170 u54 54) u118 118),(R u30 Z690 30)⟩,⟨Z989,(R u121 Z2931 121),Z989,Z989⟩,⟨(R Z1253 u72 72),Z3304,(R Z1253 u72 72),(R Z1253 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u91 Z1379 91),Z3339,(R u1 Z15 1)⟩,⟨(R (R Z349 u72 72) u103 103),(R (R Z1867 u99 99) u104 104),Z4416,(R (R Z349 u72 72) u103 103)⟩,⟨Z704,Z2439,(R (R Z7277 u44 44) u108 108),Z704⟩,⟨Z1008,(R u57 Z2949 57),Z1008,Z1008⟩⟩,⟨⟨(R u1 Z40 1),(R u91 Z1429 91),Z3716,(R u1 Z40 1)⟩,⟨Z510,Z2117,(R (R (R Z4816 u8 8) u36 36) u72 72),Z510⟩,⟨Z758,(R u35 Z2597 35),(R (R Z7487 u54 54) u118 118),Z758⟩,⟨Z1035,(R (R Z3075 u44 44) u59 59),Z1035,Z1035⟩⟩,⟨⟨(R u35 (R u1 Z101 1) 35),(R u91 Z1580 91),Z3858,(R u35 (R u1 Z101 1) 35)⟩,⟨Z596,(R (R Z2193 u44 44) u59 59),Z6787,Z596⟩,⟨Z810,Z2685,(R (R (R (R Z7824 u44 44) u54 54) u108 108) u118 118),Z810⟩,⟨(R u21 Z1152 21),(R u30 Z3177 30),(R u21 Z1152 21),(R u21 Z1152 21)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z1692 65) 101),(R (R Z4004 u8 8) u72 72),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u30 Z674 30),Z2329,(R (R Z7016 u44 44) u108 108),(R u30 Z674 30)⟩,⟨(R u82 Z933 82),Z2837,(R u82 Z933 82),(R u82 Z933 82)⟩,⟨(R (R (R Z1227 u8 8) u56 56) u152 152),Z3271,(R (R (R Z1227 u8 8) u56 56) u152 152),(R (R (R Z1227 u8 8) u56 56) u152 152)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u27 Z1398 27),Z3463,(R u65 Z22 65)⟩,⟨(R u1 Z417 1),(R u101 Z1891 101),Z4512,(R u1 Z417 1)⟩,⟨Z712,(R (R Z2487 u104 104) u108 108),(R (R Z7304 u54 54) u118 118),Z712⟩,⟨Z1014,(R u57 Z2956 57),Z1014,Z1014⟩⟩,⟨⟨(R u65 Z63 65),(R u30 Z1501 30),Z3776,(R u65 Z63 65)⟩,⟨(R u91 Z544 91),(R Z2141 u44 44),(R (R Z6724 u44 44) u108 108),(R u91 Z544 91)⟩,⟨Z765,(R Z2616 u59 59),(R (R Z7675 u54 54) u118 118),Z765⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u149 149),(R (R Z3103 u108 108) u123 123),(R (R u21 (R Z1065 u5 5) 21) u149 149),(R (R u21 (R Z1065 u5 5) 21) u149 149)⟩⟩,⟨⟨(R u65 Z125 65),(R u91 Z1591 91),Z3864,(R u65 Z125 65)⟩,⟨(R Z614 u108 108),(R (R Z2222 u99 99) u123 123),(R (R (R (R Z6866 u44 44) u54 54) u108 108) u118 118),(R Z614 u108 108)⟩,⟨Z819,Z2691,(R (R Z7837 u54 54) u118 118),Z819⟩,⟨Z1180,(R (R Z3209 u94 94) u118 118),Z1180,Z1180⟩⟩,⟨⟨(R (R (R (R Z269 u5 5) u8 8) u38 38) u134 134),(R (R (R (R Z1734 u33 33) u36 36) u38 38) u162 162),(R (R Z4020 u8 8) u72 72),(R (R (R (R Z269 u5 5) u8 8) u38 38) u134 134)⟩,⟨Z682,Z2371,(R (R Z7050 u54 54) u118 118),Z682⟩,⟨(R u27 Z945 27),(R Z2858 u103 103),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1242,Z3283,Z1242,Z1242⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u27 Z1404 27),Z3564,(R u65 Z27 65)⟩,⟨Z463,(R u101 Z1901 101),Z4644,Z463⟩,⟨Z726,Z2541,(R (R (R (R Z7380 u44 44) u54 54) u108 108) u118 118),Z726⟩,⟨(R u82 Z1026 82),(R u121 Z2977 121),(R u82 Z1026 82),(R u82 Z1026 82)⟩⟩,⟨⟨(R u82 (R u65 Z67 65) 82),(R u30 Z1512 30),Z3786,(R u82 (R u65 Z67 65) 82)⟩,⟨Z566,Z2161,(R (R Z6728 u54 54) u118 118),Z566⟩,⟨Z773,(R (R Z2646 u99 99) u123 123),(R (R (R (R Z7751 u44 44) u54 54) u108 108) u118 118),Z773⟩,⟨(R u21 Z1098 21),(R u121 Z3132 121),(R u21 Z1098 21),(R u21 Z1098 21)⟩⟩,⟨⟨(R (R (R Z164 u8 8) u36 36) u132 132),Z1606,Z3883,(R (R (R Z164 u8 8) u36 36) u132 132)⟩,⟨(R (R Z643 u5 5) u141 141),(R u37 Z2284 37),(R (R Z6881 u54 54) u118 118),(R (R Z643 u5 5) u141 141)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u37 (R u21 Z2716 21) 37),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1194,(R Z3234 u59 59),Z1194,Z1194⟩⟩,⟨⟨(R Z294 u72 72),Z1762,(R (R Z4032 u8 8) u72 72),(R Z294 u72 72)⟩,⟨(R u30 Z687 30),Z2388,(R (R (R (R Z7155 u44 44) u54 54) u108 108) u118 118),(R u30 Z687 30)⟩,⟨(R u91 Z973 91),Z2903,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1250 u72 72),Z3299,(R Z1250 u72 72),(R Z1250 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u91 Z1425 91),Z3619,(R u65 Z34 65)⟩,⟨Z501,(R u101 Z1940 101),Z4704,Z501⟩,⟨Z747,(R u82 Z2583 82),(R (R Z7395 u54 54) u118 118),Z747⟩,⟨(R u82 Z1031 82),(R u121 Z2982 121),(R u82 Z1031 82),(R u82 Z1031 82)⟩⟩,⟨⟨(R u82 (R u65 Z71 65) 82),(R u27 Z1566 27),Z3830,(R u82 (R u65 Z71 65) 82)⟩,⟨Z582,Z2168,(R (R Z6772 u44 44) u108 108),Z582⟩,⟨(R (R Z799 u8 8) u144 144),Z2656,(R (R Z7763 u54 54) u118 118),(R (R Z799 u8 8) u144 144)⟩,⟨(R (R (R Z1145 u85 85) u94 94) u118 118),Z3155,(R (R (R Z1145 u85 85) u94 94) u118 118),(R (R (R Z1145 u85 85) u94 94) u118 118)⟩⟩,⟨⟨(R Z190 u72 72),(R Z1654 u94 94),(R (R Z3988 u8 8) u72 72),(R Z190 u72 72)⟩,⟨Z669,(R u101 Z2311 101),(R (R Z6939 u44 44) u108 108),Z669⟩,⟨(R u82 Z927 82),Z2806,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1202,Z3264,Z1202,Z1202⟩⟩,⟨⟨Z300,(R (R (R (R u35 (R Z1788 u33 33) 35) u36 36) u39 39) u163 163),(R (R Z4048 u8 8) u72 72),Z300⟩,⟨(R u30 Z691 30),Z2418,(R (R Z7199 u54 54) u118 118),(R u30 Z691 30)⟩,⟨Z995,(R u121 Z2933 121),Z995,Z995⟩,⟨(R (R Z1331 u18 18) u25 25),Z3305,(R (R Z1331 u18 18) u25 25),(R (R Z1331 u18 18) u25 25)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10603 ok10603)
