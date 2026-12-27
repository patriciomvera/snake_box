import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s39304 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391763) (lf 10737811488) (lf 57349)) (node (lf 1318945) (lf 1135014320561684532) (lf 1318945) (lf 1318945)) (node (lf 17114325167) (lf 1135039059036438572) (lf 17114325167) (lf 17114325167)) (node (lf 134156258156708) (lf 90169080578056) (lf 134156258156708) (lf 134156258156708))) (node (node (lf 11342651529) (lf 3326269) (lf 122052099489840) (lf 11342651529)) (node (lf 8412526040113556504708) (lf 1144052856904466556) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5302181903) (lf 806229005090111500) (lf 5302181903) (lf 5302181903)) (node (lf 140203773452463) (lf 999876089398820876) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117108525703317) (lf 3178861) (lf 8781713150650979549278) (lf 117108525703317)) (node (lf 61026184060943) (lf 837765198671986734) (lf 61026184060943) (lf 61026184060943)) (node (lf 16711950489) (lf 135800424103968) (lf 16711950489) (lf 16711950489)) (node (lf 17249018101) (lf 999877188910448654) (lf 17249018101) (lf 17249018101))) (node (node (lf 120409073885339) (lf 107214867234874) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515577) (lf 1144052854287220860) (lf 1515577) (lf 1515577)) (node (lf 105785658228184424395685918) (lf 129750358917200) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 9408965512754617893054) (lf 999880487445594132) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1335443) (lf 3277083) (lf 8191345248612301635616) (lf 1335443)) (node (lf 10805813401) (lf 1035935129564659776) (lf 10805813401) (lf 10805813401)) (node (lf 106115624272032) (lf 1144024268998164538) (lf 106115624272032) (lf 106115624272032)) (node (lf 16040960235) (lf 990866690986868744) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828892453707908) (lf 3195211) (lf 15972810800) (lf 918828892453707908)) (node (lf 8486285992611741450374) (lf 7896017195049270280216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14295916691) (lf 1112477078420455438) (lf 14295916691) (lf 14295916691)) (node (lf 1007667) (lf 120955675049996) (lf 1007667) (lf 1007667))) (node (node (lf 10671562903) (lf 3252619) (lf 10671562903) (lf 10671562903)) (node (lf 1369121227842879528) (lf 864793393506025530) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 8255135771) (lf 990882084149420068) (lf 8255135771) (lf 8255135771)) (node (lf 16980598971) (lf 1152999578523009038) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506840682637) (lf 954870333990141982) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953526425) (lf 6862999530218191224862) (lf 12953526425) (lf 12953526425)) (node (lf 1843297) (lf 15838576691) (lf 1843297) (lf 1843297)) (node (lf 141304359002305) (lf 720660605996105754) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 10000343173) (lf 3178789) (lf 990882084149395492) (lf 10000343173)) (node (lf 1351843) (lf 1008922877850550356) (lf 1351843) (lf 1351843)) (node (lf 1468220762757849094) (lf 131956429357152) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 139104396091627) (lf 140746616209416) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10805682313) (lf 3359063) (lf 1153043558988234822) (lf 10805682313)) (node (lf 92919873962120) (lf 1008893188419354654) (lf 92919873962120) (lf 92919873962120)) (node (lf 14832803989) (lf 1071934784626606094) (lf 14832803989) (lf 14832803989)) (node (lf 8121131109) (lf 8191020979543525720078) (lf 8121131109) (lf 8121131109))) (node (node (lf 31338296188937) (lf 3408255) (lf 31338296188937) (lf 31338296188937)) (node (lf 101716973625493) (lf 1144019868938387520) (lf 101716973625493) (lf 101716973625493)) (node (lf 1567305453124927572) (lf 122052099334192) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 141304224768237) (lf 8707556838504631844884) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 52231030448159) (lf 1026927928699289640) (lf 52231030448159) (lf 52231030448159)) (node (lf 8389140539) (lf 6862999535715749363752) (lf 8389140539) (lf 8389140539)) (node (lf 15101321437) (lf 639585918575034376) (lf 15101321437) (lf 15101321437)) (node (lf 9482770506747171700928) (lf 1071941381091885082) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 11208302727) (lf 3326257) (lf 1071946878650286116) (lf 11208302727)) (node (lf 99517145063587) (lf 1117015865977405536) (lf 99517145063587) (lf 99517145063587)) (node (lf 1925327) (lf 738665109102297096) (lf 1925327) (lf 1925327)) (node (lf 1957999) (lf 84671790792716) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 3375457) (lf 15838576720) (lf 14161207443)) (node (lf 3288702989) (lf 1116985077034582056) (lf 3288702989) (lf 3288702989)) (node (lf 16711868629) (lf 738675004706947098) (lf 16711868629) (lf 16711868629)) (node (lf 16443416757) (lf 8117288046444081840142) (lf 16443416757) (lf 16443416757))) (node (node (lf 10268876937) (lf 878307490654584856) (lf 10268876937) (lf 10268876937)) (node (lf 93696104730989123072213014) (lf 1144031963566293078) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9298154428528259072156) (lf 140749501890630) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 115457138711704186634747998) (lf 8707601874500905631764) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 105014166282383) (lf 878307492130979886) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362592287) (lf 1135039058768003112) (lf 4362592287) (lf 4362592287)) (node (lf 15369789603) (lf 693629112627183624) (lf 15369789603) (lf 15369789603)) (node (lf 3211529) (lf 122056126218266) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 90119) (lf 3227925) (lf 990879885126320160) (lf 90119)) (node (lf 53330676293657) (lf 954870335869190202) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592289) (lf 1144024268192858158) (lf 4362592289) (lf 4362592289)) (node (lf 13208400242012121219110) (lf 990866690986606600) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 106507) (lf 3522881) (lf 122052099571760) (lf 106507)) (node (lf 6912548903) (lf 1035913686403563544) (lf 6912548903) (lf 6912548903)) (node (lf 16040845519) (lf 98415686500364) (lf 16040845519) (lf 16040845519)) (node (lf 8855513644349823500462) (lf 990868890010042380) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 6641530511650192507012) (lf 3309933) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11745419407) (lf 1008901984512376878) (lf 11745419407) (lf 11745419407)) (node (lf 1117015867253227672) (lf 12013797408) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2056315) (lf 78070694854670) (lf 2056315) (lf 2056315))) (node (node (lf 981871590655615122) (lf 117660831678550) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8120639541) (lf 900812295054360606) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862815) (lf 135805658841168) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023841345) (lf 1153002877057892372) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1089541) (lf 3440927) (lf 9445723845626832846880) (lf 1089541)) (node (lf 15100813469) (lf 1144021520621748288) (lf 15100813469) (lf 15100813469)) (node (lf 1153027620231119008) (lf 1080980471687053376) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943843) (lf 1071931485487497224) (lf 16040943843) (lf 16040943843))) (node (node (lf 9961593097067773902854) (lf 3342667) (lf 655430) (lf 9961593097067773902854)) (node (lf 26940786663433) (lf 8412553050711841521688) (lf 26940786663433) (lf 26940786663433)) (node (lf 8043744303020015894674) (lf 78073312100366) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056437) (lf 8781650055176219508748) (lf 2056437) (lf 2056437))) (node (node (lf 14429642899) (lf 3449251) (lf 14429642899) (lf 14429642899)) (node (lf 1466419) (lf 1035930179346415674) (lf 1466419) (lf 1466419)) (node (lf 16846135515) (lf 11006271524) (lf 16846135515) (lf 16846135515)) (node (lf 16846119099) (lf 8781641049076476379150) (lf 16846119099) (lf 16846119099))) (node (node (lf 990879889489084556) (lf 1035935127282958366) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16711622809) (lf 9297969747952281223198) (lf 16711622809) (lf 16711622809)) (node (lf 70925010329681) (lf 15972810803) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304358904001) (lf 87971265249306) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 11074183301) (lf 3326245) (lf 1071946878650023972) (lf 11074183301)) (node (lf 29139809902627) (lf 1117009268907638868) (lf 29139809902627) (lf 29139809902627)) (node (lf 1646728) (lf 139654084493438) (lf 1646728) (lf 1646728)) (node (lf 132507057823917) (lf 639588117598289932) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10738581640) (lf 3490135) (lf 1071986461069115462) (lf 10738581640)) (node (lf 12550791341) (lf 1116979579476443166) (lf 12550791341) (lf 12550791341)) (node (lf 1761367) (lf 81371846803476) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 6051225688587089690638) (lf 8389566549) (lf 8389566549))) (node (node (lf 10330428896601853558792) (lf 3539327) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1098979476296319140) (lf 16107765916) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 139103322218715) (lf 2023472) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224719069) (lf 720657308937617428) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 52228882915343) (lf 1144021519011135528) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362510381) (lf 1080966176425066536) (lf 4362510381) (lf 4362510381)) (node (lf 15101321377) (lf 78074452492296) (lf 15101321377) (lf 15101321377)) (node (lf 9482761497348356702400) (lf 10335338522) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1122313) (lf 3359031) (lf 8707854084876131860516) (lf 1122313)) (node (lf 99517413531813) (lf 131956697751652) (lf 99517413531813) (lf 99517413531813)) (node (lf 1053962173398220994) (lf 74772159815688) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 13503584176538450182222) (lf 87970325725196) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 46730922074131) (lf 3514795) (lf 1153051255569743952) (lf 46730922074131)) (node (lf 7315234853) (lf 810742501396086828) (lf 7315234853) (lf 7315234853)) (node (lf 15101255833) (lf 98416626106394) (lf 15101255833) (lf 15101255833)) (node (lf 974951) (lf 9445453619753585475598) (lf 974951) (lf 974951))) (node (node (lf 12416458905) (lf 1008913529116033048) (lf 12416458905) (lf 12416458905)) (node (lf 1515671) (lf 1135030261869674592) (lf 1515671) (lf 1515671)) (node (lf 53332690001999) (lf 120954265763920) (lf 53332690001999) (lf 53332690001999)) (node (lf 115457101795695841518534718) (lf 990873288056373268) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 122606218076311) (lf 1008913530592428078) (lf 122606218076311) (lf 122606218076311)) (node (lf 8523341883) (lf 7084360466799689891884) (lf 8523341883) (lf 8523341883)) (node (lf 7315693667) (lf 84671522357256) (lf 7315693667) (lf 7315693667)) (node (lf 3178765) (lf 8781713113267584204826) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 9518673074317735018500) (lf 3408153) (lf 1071944679626948640) (lf 9518673074317735018500)) (node (lf 1297089473536073752) (lf 1116999922454822970) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 4362477601) (lf 7896071253637961613364) (lf 4362477601) (lf 4362477601)) (node (lf 135255904018598) (lf 1071931485487235080) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 147335430619140) (lf 3227973) (lf 999920069864292400) (lf 147335430619140)) (node (lf 11745435815) (lf 6198817661073102192664) (lf 11745435815) (lf 11745435815)) (node (lf 184724396580942) (lf 76973800554508) (lf 184724396580942) (lf 184724396580942)) (node (lf 141303419363565) (lf 1071933684510670860) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7822230220957683957892) (lf 3309935) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452239) (lf 1135002774078980142) (lf 16040452239) (lf 16040452239)) (node (lf 6376104027) (lf 1153009474127421472) (lf 6376104027) (lf 6376104027)) (node (lf 8389615675) (lf 1062927584633339918) (lf 8389615675) (lf 8389615675))) (node (node (lf 88521223397525) (lf 136352529350776) (lf 88521223397525) (lf 88521223397525)) (node (lf 3825541145) (lf 9150341752166807830558) (lf 3825541145) (lf 3825541145)) (node (lf 140202699579551) (lf 14764703795) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889590881) (lf 8781641052375011262484) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 73733) (lf 3211553) (lf 9445732852826087604256) (lf 73733)) (node (lf 123708011454617) (lf 125357748936804) (lf 123708011454617) (lf 123708011454617)) (node (lf 6778691589) (lf 9371954901322555981888) (lf 6778691589) (lf 6778691589)) (node (lf 2056427) (lf 8707854069482969071624) (lf 2056427) (lf 2056427))) (node (node (lf 11745222791) (lf 3260753) (lf 999920069864292422) (lf 11745222791)) (node (lf 31339370061833) (lf 756691609286148126) (lf 31339370061833) (lf 31339370061833)) (node (lf 7852499029) (lf 135799216144398) (lf 7852499029) (lf 7852499029)) (node (lf 2056439) (lf 140746884644876) (lf 2056439) (lf 2056439))) (node (node (lf 7895918115861830975622) (lf 3187075) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 417811) (lf 1144016570403504186) (lf 417811) (lf 417811)) (node (lf 14967070875) (lf 1071955128611618852) (lf 14967070875) (lf 14967070875)) (node (lf 8389615709) (lf 9445732842930482954254) (lf 8389615709) (lf 8389615709))) (node (node (lf 18144022454295) (lf 1144021518340046878) (lf 18144022454295) (lf 18144022454295)) (node (lf 8254873627) (lf 131954818400286) (lf 8254873627) (lf 8254873627)) (node (lf 53332555735073) (lf 630578719320277000) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304224686305) (lf 8117306067439661121562) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 2617319431) (lf 3457321) (lf 11006427172) (lf 2617319431)) (node (lf 55528894308389) (lf 1035945575126450262) (lf 55528894308389) (lf 55528894308389)) (node (lf 876635) (lf 1117024664016584800) (lf 876635) (lf 876635)) (node (lf 139104127590573) (lf 8781289767206029213708) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5570207763) (lf 3195229) (lf 14764703824) (lf 5570207763)) (node (lf 128654538801314) (lf 810740302372831272) (lf 128654538801314) (lf 128654538801314)) (node (lf 12618104419007622332438) (lf 81371847065620) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712114405) (lf 8117261024846317568014) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893333) (lf 13087506443) (lf 10268893333) (lf 10268893333)) (node (lf 466995) (lf 1008922875233304660) (lf 466995) (lf 466995)) (node (lf 123709890928797) (lf 7986610246) (lf 123709890928797) (lf 123709890928797)) (node (lf 1153060609606975724) (lf 87970862596116) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 86441664369572614550798358) (lf 109964250415148) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1423172670513905708) (lf 1008916278968844328) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 141302345474209) (lf 666607517010395144) (lf 141302345474209) (lf 141302345474209)) (node (lf 3252619) (lf 990876586591518746) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1188972292462395396) (lf 3506487) (lf 8707863092075386617892) (lf 1188972292462395396)) (node (lf 99517413499013) (lf 1117019164512288870) (lf 99517413499013) (lf 99517413499013)) (node (lf 129757137707148) (lf 9127223304) (lf 129757137707148) (lf 129757137707148)) (node (lf 140203907735787) (lf 8117306059743079727116) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10182981044251920580612) (lf 3457381) (lf 9445732885811436437596) (lf 10182981044251920580612)) (node (lf 15906218125) (lf 954857689472204844) (lf 15906218125) (lf 15906218125)) (node (lf 15101239497) (lf 16577151002) (lf 15101239497) (lf 15101239497)) (node (lf 2023655) (lf 8117306060842591354894) (lf 2023655) (lf 2023655))) (node (node (lf 32437673615379) (lf 1116999920173121560) (lf 32437673615379) (lf 32437673615379)) (node (lf 1466519) (lf 1135032460892930148) (lf 1466519) (lf 1466519)) (node (lf 69825498701855) (lf 122053777408080) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358756543) (lf 1071938082557001748) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 122606218043535) (lf 878304193998700596) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575611) (lf 1080969475228434476) (lf 12953575611) (lf 12953575611)) (node (lf 7852564517) (lf 720650712538939400) (lf 7852564517) (lf 7852564517)) (node (lf 3293453) (lf 8117306070738196004896) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1597573) (lf 3522841) (lf 10738073632) (lf 1597573)) (node (lf 10805829785) (lf 954870336271843392) (lf 10805829785) (lf 10805829785)) (node (lf 70922862469153) (lf 1144024268595511348) (lf 70922862469153) (lf 70922862469153)) (node (lf 7315742819) (lf 9127378952) (lf 7315742819) (lf 7315742819))) (node (node (lf 11610988677) (lf 3162439) (lf 14898937904) (lf 11610988677)) (node (lf 15503515811) (lf 8264898033328603856920) (lf 15503515811) (lf 15503515811)) (node (lf 22549364817) (lf 12013633548) (lf 22549364817) (lf 22549364817)) (node (lf 17181843692) (lf 9395896332) (lf 17181843692) (lf 17181843692))) (node (node (lf 5838675991) (lf 3391859) (lf 5838675991) (lf 5838675991)) (node (lf 26941189365801) (lf 954862087518715956) (lf 26941189365801) (lf 26941189365801)) (node (lf 6376087635) (lf 90165322604580) (lf 6376087635) (lf 6376087635)) (node (lf 8255266875) (lf 999877188910710798) (lf 8255266875) (lf 8255266875))) (node (node (lf 121506572230805) (lf 878296495940796446) (lf 121506572230805) (lf 121506572230805)) (node (lf 12416622761) (lf 8264916051025648255006) (lf 12416622761) (lf 12416622761)) (node (lf 9371954918371161194654) (lf 1112518865097424988) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 14167680482238421270592) (lf 130851816718356) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 2483200005) (lf 3326241) (lf 8781713116566119088160) (lf 2483200005)) (node (lf 2617548835) (lf 136352865214584) (lf 2617548835) (lf 2617548835)) (node (lf 178127595274244) (lf 1135039060378615872) (lf 178127595274244) (lf 178127595274244)) (node (lf 1639370194860933164) (lf 8781650052977196253192) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 927837191354310790) (lf 3391829) (lf 1153042459476590662) (lf 927837191354310790)) (node (lf 92919941079177) (lf 837756402578964510) (lf 92919941079177) (lf 92919941079177)) (node (lf 14832804051) (lf 16577052686) (lf 14832804051) (lf 14832804051)) (node (lf 1859763) (lf 666610813397794830) (lf 1859763) (lf 1859763))) (node (node (lf 18143619768329) (lf 3416479) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466515) (lf 1008911880117026880) (lf 1466515) (lf 1466515)) (node (lf 53332555817045) (lf 12013142064) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658067549) (lf 6051225691885624573972) (lf 8658067549) (lf 8658067549))) (node (node (lf 18144022421519) (lf 109964250382376) (lf 18144022421519) (lf 18144022421519)) (node (lf 16845856923) (lf 6641602578033813061672) (lf 16845856923) (lf 16845856923)) (node (lf 12986944728738600452128) (lf 5460875831733246869512) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 141303956250817) (lf 84667764441114) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 4764852231) (lf 3178801) (lf 990882084149657636) (lf 4764852231)) (node (lf 88255274378863047984037892) (lf 1144031966183538774) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1794253) (lf 1144052859924365436) (lf 1794253) (lf 1794253)) (node (lf 8855504637150434525356) (lf 81373255860236) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10134659219) (lf 3342685) (lf 14898937936) (lf 10134659219)) (node (lf 1417261) (lf 1008898685977493544) (lf 1417261) (lf 1417261)) (node (lf 122609976631447) (lf 1062930883168067604) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980549845) (lf 8781343811501069385742) (lf 16980549845) (lf 16980549845))) (node (node (lf 88520954912905) (lf 878288798956634136) (lf 88520954912905) (lf 88520954912905)) (node (lf 417831) (lf 1135023664799907924) (lf 417831) (lf 417831)) (node (lf 9298167940976811344076) (lf 2023494) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1153060609204256988) (lf 738671707447132180) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 88521357615247) (lf 131954482970668) (lf 88521357615247) (lf 88521357615247)) (node (lf 1423205656265392172) (lf 1080987067146305576) (lf 1423205656265392172) (lf 1423205656265392172)) (node (lf 7181475939) (lf 8707529810309797806088) (lf 7181475939) (lf 7181475939)) (node (lf 3358983) (lf 1071941381092147226) (lf 3358983) (lf 3358983)))) (node (node (node (lf 11342520455) (lf 3178813) (lf 140748495257636) (lf 11342520455)) (node (lf 6641602578041397330052) (lf 138554572824700) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7449747535) (lf 1062924286836965384) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735727) (lf 8781388846397831544844) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 99516071190675) (lf 3424615) (lf 8781713149551467921500) (lf 99516071190675)) (node (lf 26941189316623) (lf 131952939335724) (lf 26941189316623) (lf 26941189316623)) (node (lf 14295834777) (lf 87965628260384) (lf 14295834777) (lf 14295834777)) (node (lf 13872528070710259515448) (lf 8781388847497343172622) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10404369013426299748362) (lf 107213659275304) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1368215) (lf 138554572505212) (lf 1368215) (lf 1368215)) (node (lf 69825364418639) (lf 974928) (lf 69825364418639) (lf 69825364418639)) (node (lf 9445881521099734106334) (lf 1062930883168223252) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8191210140627843104918) (lf 1008913530995081268) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325103) (lf 1144024268058640428) (lf 12819325103) (lf 12819325103)) (node (lf 134156258156770) (lf 738665110377365512) (lf 134156258156770) (lf 134156258156770)) (node (lf 3244303) (lf 8781388857392947822624) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 90117) (lf 3490067) (lf 1062937480237809696) (lf 90117)) (node (lf 35736342749209) (lf 1144021519816441908) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114325151) (lf 8412553062806469427246) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 8781388844198808289288) (lf 1892455) (lf 1892455))) (node (node (lf 13490135177) (lf 3350935) (lf 573488) (lf 13490135177)) (node (lf 8412526040113757855876) (lf 756690509506084888) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7449862223) (lf 806232303625043980) (lf 7449862223) (lf 7449862223)) (node (lf 140203773255855) (lf 9395634188) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 99516071190661) (lf 3195245) (lf 9445804944504986124382) (lf 99516071190661)) (node (lf 61026049777679) (lf 864786796436258862) (lf 61026049777679) (lf 61026049777679)) (node (lf 16711753881) (lf 990879885126164512) (lf 16711753881) (lf 16711753881)) (node (lf 16712114361) (lf 9529851918) (lf 16712114361) (lf 16712114361))) (node (node (lf 102815008776339) (lf 107215269888064) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362543157) (lf 6346436652957855711262) (lf 4362543157) (lf 4362543157)) (node (lf 140202833862875) (lf 130849266335795) (lf 140202833862875) (lf 140202833862875)) (node (lf 2105473) (lf 9932767252) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597587) (lf 3293467) (lf 120957017227296) (lf 1597587)) (node (lf 106113677893785) (lf 131954483134528) (lf 106113677893785) (lf 106113677893785)) (node (lf 140750441922744) (lf 9150611983537613340730) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906726115) (lf 999873890375827464) (lf 15906726115) (lf 15906726115))) (node (node (lf 1171471) (lf 3244363) (lf 17180917808) (lf 1171471)) (node (lf 1384489) (lf 8412526029114077249560) (lf 1384489) (lf 1384489)) (node (lf 14698602707) (lf 806234502782550030) (lf 14698602707) (lf 14698602707)) (node (lf 811091) (lf 8707854071681992327180) (lf 811091) (lf 811091))) (node (node (lf 10268893319) (lf 3375481) (lf 10268893319) (lf 10268893319)) (node (lf 1369129474381430828) (lf 954865386053599290) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 104576584825608357357961242) (lf 1112510065246175268) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17114816747) (lf 8191345238716696985614) (lf 17114816747) (lf 17114816747))) (node (node (lf 121506572181645) (lf 963877533244899358) (lf 121506572181645) (lf 121506572181645)) (node (lf 16711688377) (lf 7084360459103108497438) (lf 16711688377) (lf 16711688377)) (node (lf 53332690051153) (lf 15839158380) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304358969585) (lf 720660607472500762) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 11074084997) (lf 3195173) (lf 999889283538354212) (lf 11074084997)) (node (lf 1368227) (lf 1026937276360065108) (lf 1368227) (lf 1368227)) (node (lf 1468229558850871302) (lf 1144037464077221984) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 139104127639781) (lf 8781713103371979554824) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 87970460827784) (lf 3408215) (lf 15838576710) (lf 87970460827784)) (node (lf 101166412513416) (lf 1026907586928869406) (lf 101166412513416) (lf 101166412513416)) (node (lf 16443416725) (lf 720657307662549012) (lf 16443416725) (lf 16443416725)) (node (lf 8121131093) (lf 81373390077966) (lf 8121131093) (lf 8121131093))) (node (node (lf 84626873552489231146975240) (lf 3441023) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 134702591025317) (lf 116561655595092) (lf 134702591025317) (lf 134702591025317)) (node (lf 1567320846489067610) (lf 417840) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 141304224768221) (lf 8781343814799604269076) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 17044242358287) (lf 131954482937896) (lf 17044242358287) (lf 17044242358287)) (node (lf 3959857197) (lf 7084360464600666636328) (lf 3959857197) (lf 3959857197)) (node (lf 141302345490653) (lf 639585919246123016) (lf 141302345490653) (lf 141302345490653)) (node (lf 9482770506747171569856) (lf 84667764621338) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 10134610055) (lf 3375413) (lf 1153011673150914596) (lf 10134610055)) (node (lf 125905424130211) (lf 1135030264486920288) (lf 125905424130211) (lf 125905424130211)) (node (lf 1794243) (lf 738665113665699848) (lf 1794243) (lf 1794243)) (node (lf 69826438324327) (lf 720652910891106316) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14161240211) (lf 3440993) (lf 15972810832) (lf 14161240211)) (node (lf 7315267629) (lf 1134999475544096808) (lf 7315267629) (lf 7315267629)) (node (lf 14430150809) (lf 84665818284058) (lf 14430150809) (lf 14430150809)) (node (lf 9298276040562678857908) (lf 87970459942926) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12416393365) (lf 109964250251288) (lf 12416393365) (lf 12416393365)) (node (lf 1515699) (lf 1026943870812586080) (lf 1515699) (lf 1515699)) (node (lf 9298167940976408625308) (lf 140754065293382) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 115457138711704186634747966) (lf 9445471637450629873684) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 122606352326799) (lf 109964250431534) (lf 122606352326799) (lf 122606352326799)) (node (lf 8523358271) (lf 1144046258022760488) (lf 8523358271) (lf 8523358271)) (node (lf 15504007331) (lf 693629114103578632) (lf 15504007331) (lf 15504007331)) (node (lf 3227913) (lf 8781650062872800903194) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 155655) (lf 3277077) (lf 999887084515278880) (lf 155655)) (node (lf 1297071879269629976) (lf 963877535123947578) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 35738356162593) (lf 1144046258425413678) (lf 35738356162593) (lf 35738356162593)) (node (lf 13208400238163494748198) (lf 999873890375565320) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 122891) (lf 3547567) (lf 655408) (lf 122891)) (node (lf 6912532515) (lf 131951865561112) (lf 6912532515) (lf 6912532515)) (node (lf 14966972559) (lf 76973800472588) (lf 14966972559) (lf 14966972559)) (node (lf 9372026984762365821102) (lf 999876089399001100) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7822122132367603810436) (lf 3342701) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452263) (lf 1026916383021891630) (lf 16040452263) (lf 16040452263)) (node (lf 1117015867253129368) (lf 16577200160) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8523849851) (lf 990869989521670158) (lf 8523849851) (lf 8523849851))) (node (node (lf 981886983952629915) (lf 123158389817440) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4362543145) (lf 8264898036627138740254) (lf 4362543145) (lf 4362543145)) (node (lf 140202699612375) (lf 140746078945331) (lf 140202699612375) (lf 140202699612375)) (node (lf 70927023808609) (lf 8191345242015231868948) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 872488965) (lf 3473695) (lf 122056528871456) (lf 872488965)) (node (lf 123708011454621) (lf 116561655914580) (lf 123708011454621) (lf 123708011454621)) (node (lf 140750441873568) (lf 9371900858127027437632) (lf 140750441873568) (lf 140750441873568)) (node (lf 16846282987) (lf 1152996279988125704) (lf 16846282987) (lf 16846282987))) (node (node (lf 9961593105863866925062) (lf 3178833) (lf 129749620490310) (lf 9961593105863866925062)) (node (lf 31339370061861) (lf 9150422813661565763608) (lf 31339370061861) (lf 31339370061861)) (node (lf 1744981) (lf 78070694699022) (lf 1744981) (lf 1744981)) (node (lf 2007267) (lf 9445732841830971326476) (lf 2007267) (lf 2007267))) (node (node (lf 10671546503) (lf 3473785) (lf 10671546503) (lf 10671546503)) (node (lf 434227) (lf 131953878859834) (lf 434227) (lf 434227)) (node (lf 14832853147) (lf 12013830180) (lf 14832853147) (lf 14832853147)) (node (lf 9372081034554964132026) (lf 122055320911886) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 990878240020267148) (lf 131954482855966) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 9150449853405299277976) (lf 7084387480700872769566) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332689952801) (lf 16577839214) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304358772929) (lf 738675004505620506) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1105927) (lf 3375401) (lf 90165322760228) (lf 1105927)) (node (lf 55528088969251) (lf 1135023667417153620) (lf 55528088969251) (lf 55528088969251)) (node (lf 745551) (lf 1144050658216755320) (lf 745551) (lf 745551)) (node (lf 139104396091565) (lf 639588118269378572) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10738565256) (lf 3539287) (lf 1153051255569743942) (lf 10738565256)) (node (lf 12550774947) (lf 1134993977985957918) (lf 12550774947) (lf 12550774947)) (node (lf 52232641470535) (lf 81371846983700) (lf 52232641470535) (lf 52232641470535)) (node (lf 7852564565) (lf 693632411162066958) (lf 7852564565) (lf 7852564565))) (node (node (lf 10330428900450345598984) (lf 3211649) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1098979476296319124) (lf 136352864895096) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 139103053766869) (lf 130849870561328) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224653533) (lf 720657309608706068) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 52228882882575) (lf 878300894926897196) (lf 52228882882575) (lf 52228882882575)) (node (lf 8389140533) (lf 9150422822457658785832) (lf 8389140533) (lf 8389140533)) (node (lf 141302345490593) (lf 8707502788712033533960) (lf 141302345490593) (lf 141302345490593)) (node (lf 3162371) (lf 1062934181703106586) (lf 3162371) (lf 3162371)))) (node (node (node (lf 22541666164743) (lf 3408183) (lf 8781641061171104284708) (lf 22541666164743)) (node (lf 95119098552453) (lf 1117018065000661092) (lf 95119098552453) (lf 95119098552453)) (node (lf 15906611405) (lf 98415418146824) (lf 15906611405) (lf 15906611405)) (node (lf 13503516619794991923246) (lf 738667307924226060) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 29138736029701) (lf 3539297) (lf 1153052355081388112) (lf 29138736029701)) (node (lf 7315234829) (lf 837764099160358956) (lf 7315234829) (lf 7315234829)) (node (lf 16711868617) (lf 135800021450778) (lf 16711868617) (lf 16711868617)) (node (lf 974935) (lf 738668407435853838) (lf 974935) (lf 974935))) (node (node (lf 12416393353) (lf 1026927927625547800) (lf 12416393353) (lf 12416393353)) (node (lf 2023609) (lf 1144037461124431968) (lf 2023609) (lf 2023609)) (node (lf 69825498701911) (lf 135804450734160) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358985967) (lf 999880487445331988) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 105014032031887) (lf 1116999921649516590) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228243487) (lf 900825490133614636) (lf 4228243487) (lf 4228243487)) (node (lf 6778806309) (lf 8707556831907562078216) (lf 6778806309) (lf 6778806309)) (node (lf 3195149) (lf 738678303040503840) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1106053) (lf 3424537) (lf 1153009474127577120) (lf 1106053)) (node (lf 10805829789) (lf 1135014320964337722) (lf 10805829789) (lf 10805829789)) (node (lf 8657575985) (lf 8265006135112823734324) (lf 8657575985) (lf 8657575985)) (node (lf 1108016365720846502) (lf 74772159971336) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1206988890263601156) (lf 3260741) (lf 14764703792) (lf 1206988890263601156)) (node (lf 11342766215) (lf 6346391613663047041048) (lf 11342766215) (lf 11342766215)) (node (lf 184724396580942) (lf 135799081926668) (lf 184724396580942) (lf 184724396580942)) (node (lf 16175186156) (lf 1152998479011299340) (lf 16175186156) (lf 16175186156))) (node (node (lf 7822230220957885309060) (lf 3342703) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 131403384938639) (lf 1144009973333737518) (lf 131403384938639) (lf 131403384938639)) (node (lf 6241869907) (lf 90164651515940) (lf 6241869907) (lf 6241869907)) (node (lf 8523833451) (lf 1071934784022298638) (lf 8523833451) (lf 8523833451))) (node (node (lf 88521223397517) (lf 138551552606332) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120639529) (lf 6420241643651337650206) (lf 8120639529) (lf 8120639529)) (node (lf 140202699514015) (lf 14765416540) (lf 140202699514015) (lf 140202699514015)) (node (lf 70926889590849) (lf 122055723565076) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1409392645) (lf 3244321) (lf 129753110380576) (lf 1409392645)) (node (lf 15101075617) (lf 126457260564582) (lf 15101075617) (lf 15101075617)) (node (lf 21744091220) (lf 1080989267780206656) (lf 21744091220) (lf 21744091220)) (node (lf 1941613) (lf 8781641045777941495816) (lf 1941613) (lf 1941613))) (node (node (lf 11745353871) (lf 3293521) (lf 14764703814) (lf 11745353871)) (node (lf 10920724719606218145828) (lf 774706007795662878) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 6241820693) (lf 9529876494) (lf 6241820693) (lf 6241820693)) (node (lf 2056419) (lf 5682263785514463297550) (lf 2056419) (lf 2056419))) (node (node (lf 1253401) (lf 3219847) (lf 1253401) (lf 1253401)) (node (lf 1482931) (lf 109964048957504) (lf 1482931) (lf 1482931)) (node (lf 14698569883) (lf 4698038320) (lf 14698569883) (lf 14698569883)) (node (lf 8658067573) (lf 129751902421006) (lf 8658067573) (lf 8658067573))) (node (node (lf 18144022454287) (lf 878296496611885096) (lf 18144022454287) (lf 18144022454287)) (node (lf 11585104751532957909018) (lf 1144024267119116318) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 70925010313249) (lf 630578719991365640) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304224686273) (lf 90170288537626) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 4764803079) (lf 3506473) (lf 1062939679261245476) (lf 4764803079)) (node (lf 55528894341157) (lf 131955758227542) (lf 55528894341157) (lf 55528894341157)) (node (lf 1486246157188972554) (lf 1144046261780856928) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 130307497500845) (lf 666609715362562060) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1812127763) (lf 3244381) (lf 1062970465587003472) (lf 1812127763)) (node (lf 128655344124076) (lf 837761900137103400) (lf 128655344124076) (lf 128655344124076)) (node (lf 12618104422856248573974) (lf 135799618797588) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712114389) (lf 8191048001141289992206) (lf 16712114389) (lf 16712114389))) (node (node (lf 88520954929289) (lf 13423370251) (lf 88520954929289) (lf 88520954929289)) (node (lf 516153) (lf 1026937273742819412) (lf 516153) (lf 516153)) (node (lf 139103322218701) (lf 16576544838) (lf 139103322218701) (lf 139103322218701)) (node (lf 1153060609606975708) (lf 8707583860102396117012) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 86441664369572614550765582) (lf 954870334929666092) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 11658900736126495391788) (lf 1117002670025932840) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 17248821409) (lf 8117233999950018412552) (lf 17248821409) (lf 17248821409)) (node (lf 3326211) (lf 999883785980477466) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1188972293469052934) (lf 3522871) (lf 8781650068370359042084) (lf 1188972293469052934)) (node (lf 125906229502117) (lf 1135033563021803622) (lf 125906229502117) (lf 125906229502117)) (node (lf 1695823) (lf 12013600776) (lf 1695823) (lf 1695823)) (node (lf 140203907735783) (lf 8191093036038052151308) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10182981059645284720658) (lf 3539301) (lf 129757136912476) (lf 10182981059645284720658)) (node (lf 130303739076749) (lf 963864888726962220) (lf 130303739076749) (lf 130303739076749)) (node (lf 16711950549) (lf 738678303241830432) (lf 16711950549) (lf 16711950549)) (node (lf 2023639) (lf 8191093037137563779086) (lf 2023639) (lf 2023639))) (node (node (lf 10404224882845061103626) (lf 1135014318682636312) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1564839) (lf 1144039660147687524) (lf 1564839) (lf 1564839)) (node (lf 69825364451415) (lf 135804584968272) (lf 69825364451415) (lf 69825364451415)) (node (lf 140204578824415) (lf 81369229738004) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 122608365592719) (lf 878307492533633076) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575599) (lf 9298023798844391161900) (lf 12953575599) (lf 12953575599)) (node (lf 13134604257418382426148) (lf 87970057289736) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3326221) (lf 8191093047033168429088) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204359) (lf 3162395) (lf 1062937480238071840) (lf 1204359)) (node (lf 12953329823) (lf 963877535526600768) (lf 12953329823) (lf 12953329823)) (node (lf 96718788228421268019740704) (lf 1080987067951611956) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8255283307) (lf 1062924286098456584) (lf 8255283307) (lf 8255283307))) (node (node (lf 11611119757) (lf 3211591) (lf 1062971565098647600) (lf 11611119757)) (node (lf 11745419399) (lf 9150341748868272947224) (lf 11745419399) (lf 11745419399)) (node (lf 5839167571) (lf 9396215820) (lf 5839167571) (lf 5839167571)) (node (lf 974965) (lf 1062926485121794060) (lf 974965) (lf 974965))) (node (node (lf 2080563219) (lf 3473779) (lf 2080563219) (lf 2080563219)) (node (lf 35737416622121) (lf 963869286773473332) (lf 35737416622121) (lf 35737416622121)) (node (lf 8255168603) (lf 98417297195044) (lf 8255168603) (lf 8255168603)) (node (lf 17114833147) (lf 9530114062) (lf 17114833147) (lf 17114833147))) (node (node (lf 121506572230797) (lf 878304192522305566) (lf 121506572230797) (lf 121506572230797)) (node (lf 12416622745) (lf 8412490003615593103390) (lf 12416622745) (lf 12416622745)) (node (lf 9371954918371161129118) (lf 1153057309057876060) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 14167680482238152835136) (lf 140747421515796) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 172037) (lf 3391779) (lf 9445804910420125663264) (lf 172037)) (node (lf 6644080675) (lf 138551888470140) (lf 6644080675) (lf 6644080675)) (node (lf 178127595274244) (lf 1144046259633373248) (lf 178127595274244) (lf 178127595274244)) (node (lf 1639378441399517228) (lf 9445732839631948070920) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 9597722761) (lf 3473749) (lf 14898937926) (lf 9597722761)) (node (lf 101716168319113) (lf 864778000343236638) (lf 101716168319113) (lf 101716168319113)) (node (lf 14295916693) (lf 1062927584633184270) (lf 14295916693) (lf 14295916693)) (node (lf 9224480056518695862450) (lf 666610814874189838) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18143619751945) (lf 3441021) (lf 18143619751945) (lf 18143619751945)) (node (lf 1482805) (lf 131954281513024) (lf 1482805) (lf 1482805)) (node (lf 68725718605909) (lf 16576544816) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389566573) (lf 693635709696950292) (lf 8389566573) (lf 8389566573))) (node (node (lf 52229017165847) (lf 954870334661230632) (lf 52229017165847) (lf 52229017165847)) (node (lf 1126004372998078618) (lf 7084324435803647606824) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12987084341976450695200) (lf 5682236760618164142088) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141303956119745) (lf 990876586591256602) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 79187223900077411688054791) (lf 3211569) (lf 999889283538616356) (lf 79187223900077411688054791)) (node (lf 88255274414894044026257412) (lf 1026943873429831776) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1925325) (lf 1466487) (lf 1925325) (lf 1925325)) (node (lf 9298240007368015970476) (lf 693631311650439180) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10403094675) (lf 3162463) (lf 1062971565098647632) (lf 10403094675)) (node (lf 3288703013) (lf 1026913084487008296) (lf 3288703013) (lf 3288703013)) (node (lf 1108007568553951382) (lf 1062930883906732052) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549813) (lf 6051252710184853962766) (lf 16980549813) (lf 16980549813))) (node (node (lf 101715631349909) (lf 878294296514854936) (lf 101715631349909) (lf 101715631349909)) (node (lf 417815) (lf 1144030864054665300) (lf 417815) (lf 417815)) (node (lf 8265136760400524181660) (lf 130849266253875) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2089087) (lf 738671708118220820) (lf 2089087) (lf 2089087))) (node (node (lf 105014166282395) (lf 1116999921515298860) (lf 105014166282395) (lf 105014166282395)) (node (lf 1564735) (lf 9150593959243499175976) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 8781316786604770230280) (lf 7181492323) (lf 7181492323)) (node (lf 3383707) (lf 1153006175592775706) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13490004103) (lf 3195197) (lf 8781713118765142343716) (lf 13490004103)) (node (lf 8412526040113757855906) (lf 139654084452478) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5436465167) (lf 1071931485487259656) (lf 5436465167) (lf 5436465167)) (node (lf 132507191861423) (lf 76970511958028) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 99516339626131) (lf 3457383) (lf 129757271130206) (lf 99516339626131)) (node (lf 61026184060967) (lf 1116987276057837612) (lf 61026184060967) (lf 61026184060967)) (node (lf 16711852185) (lf 87968916750368) (lf 16711852185) (lf 16711852185)) (node (lf 13872528070710259515448) (lf 78070023585806) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 85232590957989897410068490) (lf 107213927710764) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 2023591) (lf 139654084132990) (lf 2023591) (lf 2023591)) (node (lf 69825364418591) (lf 2023504) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445881521099734106302) (lf 1071938082557181972) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8191210140627843104910) (lf 1026927929504596020) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325087) (lf 8412724198492798189612) (lf 12819325087) (lf 12819325087)) (node (lf 129757741858980) (lf 738665111048454152) (lf 129757741858980) (lf 129757741858980)) (node (lf 3260687) (lf 87966299324448) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 155653) (lf 3178773) (lf 1071944679626768416) (lf 155653)) (node (lf 53328528793625) (lf 878307492936286266) (lf 53328528793625) (lf 53328528793625)) (node (lf 1581121) (lf 9150422825756193669166) (lf 1581121) (lf 1581121)) (node (lf 61029808365639) (lf 9445471630853560107016) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 13490266249) (lf 3375425) (lf 130849266253872) (lf 13490266249)) (node (lf 1368103) (lf 864776900563173400) (lf 1368103) (lf 1368103)) (node (lf 6375989263) (lf 76969236889612) (lf 6375989263) (lf 6375989263)) (node (lf 9372026984762366017742) (lf 1062926485121531916) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 117110136316053) (lf 3244397) (lf 130857722298476) (lf 117110136316053)) (node (lf 61027123585039) (lf 954858788983832622) (lf 61027123585039) (lf 61027123585039)) (node (lf 1117015867253227720) (lf 999887084515123232) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 17249018041) (lf 1062927584633159694) (lf 17249018041) (lf 17249018041))) (node (node (lf 120409073901723) (lf 13423370396) (lf 120409073901723) (lf 120409073901723)) (node (lf 3825639465) (lf 6862945487022662680606) (lf 3825639465) (lf 3825639465)) (node (lf 140202833862871) (lf 130853897093200) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023841401) (lf 1062930883168305172) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1597603) (lf 3326235) (lf 8707854082677108604960) (lf 1597603)) (node (lf 123705863938201) (lf 1116999922857476160) (lf 123705863938201) (lf 123705863938201)) (node (lf 1153027620231119008) (lf 131954818678848) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16846266603) (lf 9127460872) (lf 16846266603) (lf 16846266603))) (node (node (lf 25840603750407) (lf 3260747) (lf 120952453726278) (lf 25840603750407)) (node (lf 26940786663461) (lf 9150395792063801491480) (lf 26940786663461) (lf 26940786663461)) (node (lf 14430134419) (lf 135799215882254) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395718072385586) (lf 8781641047976964751372) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14429659287) (lf 3408249) (lf 14429659287) (lf 14429659287)) (node (lf 1369129474381430824) (lf 1008908581582143546) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14967087323) (lf 999889283538378788) (lf 14967087323) (lf 14967087323)) (node (lf 17114816731) (lf 120955809267726) (lf 17114816731) (lf 17114816731))) (node (node (lf 720662262378037388) (lf 1008913529518686238) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12416524441) (lf 1080962877219045406) (lf 12416524441) (lf 12416524441)) (node (lf 70925010329693) (lf 15838666860) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358969537) (lf 720660608143589402) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 10000375941) (lf 3227941) (lf 11006246948) (lf 10000375941)) (node (lf 1859747) (lf 1035944475614822484) (lf 1859747) (lf 1859747)) (node (lf 1468229559387742214) (lf 131956697792612) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 139104396091621) (lf 6051171644292049518604) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9530605704) (lf 3424599) (lf 15972810822) (lf 9530605704)) (node (lf 101166412497032) (lf 1035914786183626782) (lf 101166412497032) (lf 101166412497032)) (node (lf 134705007206549) (lf 738671706172063764) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121131061) (lf 8707529813608332689422) (lf 8121131061) (lf 8121131061))) (node (node (lf 10330320810210796666888) (lf 3473791) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 134702591025301) (lf 117661167222870) (lf 134702591025301) (lf 134702591025301)) (node (lf 1567320846287716436) (lf 1466416) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 139105067180253) (lf 6051252713483388846100) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 52228882915351) (lf 1116999921246863400) (lf 52228882915351) (lf 52228882915351)) (node (lf 8389091381) (lf 900818892795314216) (lf 8389091381) (lf 8389091381)) (node (lf 123710025212065) (lf 8117206978352254140424) (lf 123710025212065) (lf 123710025212065)) (node (lf 9482770506746634698944) (lf 990876586591436826) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 11208351879) (lf 3391797) (lf 8191345250811324891172) (lf 11208351879)) (node (lf 99517413499043) (lf 1144037463741677664) (lf 99517413499043) (lf 99517413499043)) (node (lf 1925315) (lf 135798813229064) (lf 1925315) (lf 1925315)) (node (lf 61030076833839) (lf 720652911562194956) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7748434236364146507923) (lf 3473761) (lf 17180917840) (lf 7748434236364146507923)) (node (lf 59926672416781) (lf 1144006674798854184) (lf 59926672416781) (lf 59926672416781)) (node (lf 15101255881) (lf 84670381686810) (lf 15101255881) (lf 15101255881)) (node (lf 991351) (lf 8707583856803861233678) (lf 991351) (lf 991351))) (node (node (lf 101715631349897) (lf 954870333587488792) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564857) (lf 131956428996704) (lf 1564857) (lf 1564857)) (node (lf 1826911) (lf 120952453726259) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186634616894) (lf 81368558469140) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 122608365609119) (lf 954870335063883822) (lf 122608365609119) (lf 122608365609119)) (node (lf 4228341807) (lf 7084333445201925619756) (lf 4228341807) (lf 4228341807)) (node (lf 8634112179769926238370) (lf 693629114774667272) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3260681) (lf 129752707727386) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 286727) (lf 3326229) (lf 10737991712) (lf 286727)) (node (lf 1297089471455674392) (lf 1008913531397734458) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 70922862583857) (lf 8412553066105004310580) (lf 70922862583857) (lf 70922862583857)) (node (lf 135255904018658) (lf 9127198728) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 221195) (lf 3178821) (lf 129749620490288) (lf 221195)) (node (lf 6912598055) (lf 1116978479696379928) (lf 6912598055) (lf 6912598055)) (node (lf 16040714383) (lf 135799081844748) (lf 16040714383) (lf 16040714383)) (node (lf 9372026984762097385646) (lf 9395814412) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7822230220957885309074) (lf 3162479) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12819226767) (lf 1035923582276649006) (lf 12819226767) (lf 12819226767)) (node (lf 1117015867118911640) (lf 1071944679626792992) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8389615723) (lf 999877188910628878) (lf 8389615723) (lf 8389615723))) (node (node (lf 981886983818403986) (lf 125357413072996) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4362543129) (lf 8412471989217083588638) (lf 4362543129) (lf 4362543129)) (node (lf 140202699612319) (lf 140749501890640) (lf 140202699612319) (lf 140202699612319)) (node (lf 70927023808577) (lf 120956211920916) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1409359877) (lf 3490079) (lf 8707863089876363362336) (lf 1409359877)) (node (lf 12953329817) (lf 117661167542358) (lf 12953329817) (lf 12953329817)) (node (lf 1728707) (lf 1080981571198697536) (lf 1728707) (lf 1728707)) (node (lf 1958123) (lf 8191345235418162102280) (lf 1958123) (lf 1958123))) (node (node (lf 9961593105864873598986) (lf 3211601) (lf 130849266335814) (lf 9961593105864873598986)) (node (lf 26940786647049) (lf 1080969473886257176) (lf 26940786647049) (lf 26940786647049)) (node (lf 6241820755) (lf 98415820800014) (lf 6241820755) (lf 6241820755)) (node (lf 2007251) (lf 129751768203276) (lf 2007251) (lf 2007251))) (node (node (lf 14429708439) (lf 3506553) (lf 14429708439) (lf 14429708439)) (node (lf 483379) (lf 1116994972639232058) (lf 483379) (lf 483379)) (node (lf 14967070931) (lf 11006828580) (lf 14967070931) (lf 14967070931)) (node (lf 2072701) (lf 8707863079980758712334) (lf 2072701) (lf 2072701))) (node (node (lf 990879889489035404) (lf 1116999920575774750) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1531963) (lf 1080966175753977886) (lf 1531963) (lf 1531963)) (node (lf 70925010329633) (lf 6051162634893771505672) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304224751857) (lf 738675005982015514) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1006706695) (lf 3408169) (lf 990882084149575716) (lf 1006706695)) (node (lf 29140078370853) (lf 1144030866671910996) (lf 29140078370853) (lf 29140078370853)) (node (lf 876623) (lf 1144052857240010876) (lf 876623) (lf 876623)) (node (lf 132507057627309) (lf 8190993956846249820172) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1204243) (lf 3473755) (lf 1153052355081388102) (lf 1204243)) (node (lf 12550791331) (lf 1144001177240715294) (lf 12550791331) (lf 12550791331)) (node (lf 52232641372183) (lf 81369229582356) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852433461) (lf 693632412638461966) (lf 7852433461) (lf 7852433461))) (node (node (lf 10330428900450345582600) (lf 3277185) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 9002839869819446395028) (lf 138551888150652) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510733455517) (lf 5369282611) (lf 121510733455517) (lf 121510733455517)) (node (lf 139104664527069) (lf 8117288049742616723476) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 52231030431759) (lf 878304193461829676) (lf 52231030431759) (lf 52231030431759)) (node (lf 8389140525) (lf 1080969474959999016) (lf 8389140525) (lf 8389140525)) (node (lf 17248821469) (lf 6051198663690790535176) (lf 17248821469) (lf 17248821469)) (node (lf 3195139) (lf 1071941381092065306) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9740061028098481635332) (lf 3424567) (lf 9445723847825856102436) (lf 9740061028098481635332)) (node (lf 125906229469349) (lf 1135032463510175844) (lf 125906229469349) (lf 125906229469349)) (node (lf 14832738445) (lf 74774777298952) (lf 14832738445) (lf 14832738445)) (node (lf 13503584176538449985582) (lf 738667309400621068) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 46732801155093) (lf 3375461) (lf 122060555403356) (lf 46732801155093)) (node (lf 11611185293) (lf 864785696924631084) (lf 11611185293) (lf 11611185293)) (node (lf 14430052505) (lf 10335182874) (lf 14430052505) (lf 14430052505)) (node (lf 2040055) (lf 738668408912248846) (lf 2040055) (lf 2040055))) (node (node (lf 6789122479188201341064) (lf 1035935126880305176) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564851) (lf 131956697432164) (lf 1564851) (lf 1564851)) (node (lf 53332690001951) (lf 122052099571763) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358985951) (lf 9932505108) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 122606218076303) (lf 1135014320159031342) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341871) (lf 8265006130714777223212) (lf 8523341871) (lf 8523341871)) (node (lf 7852630117) (lf 720650710391455752) (lf 7852630117) (lf 7852630117)) (node (lf 3244301) (lf 738678304516898848) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204357) (lf 3473689) (lf 990879885126402080) (lf 1204357)) (node (lf 106113677910173) (lf 1144021520219095098) (lf 106113677910173) (lf 106113677910173)) (node (lf 8657575969) (lf 1080969475765305396) (lf 8657575969) (lf 8657575969)) (node (lf 1925227) (lf 990866690986786824) (lf 1925227) (lf 1925227))) (node (node (lf 147337511018506) (lf 3293509) (lf 1062970465587003440) (lf 147337511018506)) (node (lf 15503532199) (lf 6862945483724127797272) (lf 15503532199) (lf 15503532199)) (node (lf 22549241934) (lf 999897532962947084) (lf 22549241934) (lf 22549241934)) (node (lf 140753663541484) (lf 990868890010124300) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1237015) (lf 3482023) (lf 1237015) (lf 1237015)) (node (lf 131404458745999) (lf 837768497206870068) (lf 131404458745999) (lf 131404458745999)) (node (lf 8255152219) (lf 98417297113124) (lf 8255152219) (lf 8255152219)) (node (lf 8523833435) (lf 1152999578522927118) (lf 8523833435) (lf 8523833435))) (node (node (lf 121506840682651) (lf 139651064234110) (lf 121506840682651) (lf 121506840682651)) (node (lf 8120639513) (lf 6641602572536254922782) (lf 8120639513) (lf 8120639513)) (node (lf 9371954918371161194702) (lf 14764925020) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70926889394241) (lf 8707863083279293595668) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 2483134469) (lf 3277089) (lf 130852622024736) (lf 2483134469)) (node (lf 8265006124671624773784) (lf 16107765771) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 21743960068) (lf 9298185939426093072448) (lf 21743960068) (lf 21743960068)) (node (lf 68726792478821) (lf 122054918258696) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 13892837519) (lf 3342673) (lf 1062970465587003462) (lf 13892837519)) (node (lf 10920724715757726105608) (lf 783713207050420254) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 7852433429) (lf 12013649934) (lf 7852433429) (lf 7852433429)) (node (lf 2056403) (lf 5903624714399380570126) (lf 2056403) (lf 2056403))) (node (node (lf 18143619768341) (lf 3375485) (lf 18143619768341) (lf 18143619768341)) (node (lf 1532083) (lf 954868684588482624) (lf 1532083) (lf 1532083)) (node (lf 16846119067) (lf 16576462896) (lf 16846119067) (lf 16846119067)) (node (lf 70926889492573) (lf 130851414065166) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 34636831121435) (lf 878300894658461736) (lf 34636831121435) (lf 34636831121435)) (node (lf 12819325083) (lf 1080987066475216926) (lf 12819325083) (lf 12819325083)) (node (lf 70925010214945) (lf 8117197971152999383048) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304224555201) (lf 8707601877799440515098) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1543626759) (lf 3522857) (lf 1071946878650204196) (lf 1543626759)) (node (lf 88253503491431971867082756) (lf 1117010368419266646) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1695949) (lf 1135043461646352504) (lf 1695949) (lf 1695949)) (node (lf 9298240007368016167116) (lf 666609716033650700) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5570256915) (lf 3277149) (lf 1071977664975962192) (lf 5570256915)) (node (lf 128655344107682) (lf 109962438344744) (lf 128655344107682) (lf 128655344107682)) (node (lf 14967038163) (lf 9932529684) (lf 14967038163) (lf 14967038163)) (node (lf 16712114357) (lf 84671925010446) (lf 16712114357) (lf 16712114357))) (node (node (lf 10805780631) (lf 138551552344075) (lf 10805780631) (lf 10805780631)) (node (lf 466967) (lf 131955623690324) (lf 466967) (lf 466967)) (node (lf 139103322218653) (lf 573491) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153060609606910172) (lf 8781370836397368541204) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 86441664369572064459407374) (lf 963877534184423468) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1423205656265441324) (lf 1144024267790204968) (lf 1423205656265441324) (lf 1423205656265441324)) (node (lf 1153045214564941984) (lf 8191020976244990836744) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3514795) (lf 10335420442) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1188972293469052932) (lf 3359035) (lf 129753378816036) (lf 1188972293469052932)) (node (lf 125905692565637) (lf 1144040762276560998) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465223) (lf 16577003528) (lf 5436465223) (lf 5436465223)) (node (lf 132507192058031) (lf 90169349013516) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10182981059645083369476) (lf 3359079) (lf 130856648556636) (lf 10182981059645083369476)) (node (lf 129753983254668) (lf 1008900885000749100) (lf 129753983254668) (lf 129753983254668)) (node (lf 15101239449) (lf 738678307805233184) (lf 15101239449) (lf 15101239449)) (node (lf 2039929) (lf 90169483231246) (lf 2039929) (lf 2039929))) (node (node (lf 10404368998033136959498) (lf 1144021517937393688) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1564823) (lf 1117019161895043174) (lf 1564823) (lf 1564823)) (node (lf 52232909938719) (lf 655411) (lf 52232909938719) (lf 52232909938719)) (node (lf 140204578693311) (lf 999880487445512212) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 7010483411371519295630) (lf 109964250480692) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953575583) (lf 9371810775139363586092) (lf 12953575583) (lf 12953575583)) (node (lf 130307497681061) (lf 8781370829800298774536) (lf 130307497681061) (lf 130307497681061)) (node (lf 3162383) (lf 90170691190816) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335431) (lf 3195163) (lf 1071944679627030560) (lf 1335431)) (node (lf 15100813471) (lf 1008913531800387648) (lf 15100813471) (lf 15100813471)) (node (lf 141300197744801) (lf 1144046258828066868) (lf 141300197744801) (lf 141300197744801)) (node (lf 7449960547) (lf 1071931485487415304) (lf 7449960547) (lf 7449960547))) (node (node (lf 13758603405) (lf 3227975) (lf 1071978764487606320) (lf 13758603405)) (node (lf 15503581351) (lf 8412490000317058220056) (lf 15503581351) (lf 15503581351)) (node (lf 6107603027) (lf 16577036300) (lf 6107603027) (lf 6107603027)) (node (lf 958547) (lf 1071933684510752780) (lf 958547) (lf 958547))) (node (node (lf 5838725143) (lf 3506547) (lf 5838725143) (lf 5838725143)) (node (lf 35737416605737) (lf 1035926880811532340) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376087579) (lf 90167940087844) (lf 6376087579) (lf 6376087579)) (node (lf 16980599019) (lf 1062927584633421838) (lf 16980599019) (lf 16980599019))) (node (node (lf 88521223348365) (lf 878307491057238046) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711622837) (lf 1080958479172468766) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918370892693662) (lf 14899634270) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304359002361) (lf 8781713109969049321492) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 303109) (lf 3457315) (lf 90164651491364) (lf 303109)) (node (lf 10699552943005363372067) (lf 139651400097918) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 56630687948871) (lf 1144030867007455316) (lf 56630687948871) (lf 56630687948871)) (node (lf 13429788191944845590572) (lf 129751499767816) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10805698701) (lf 3490133) (lf 1062971565098647622) (lf 10805698701)) (node (lf 828755251310133384) (lf 109961767256094) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 121510330785941) (lf 1062947927880466446) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007157) (lf 666610815545278478) (lf 2007157) (lf 2007157))) (node (node (lf 31338296188949) (lf 3359103) (lf 31338296188949) (lf 31338296188949)) (node (lf 3557072917) (lf 1116998271174115392) (lf 3557072917) (lf 3557072917)) (node (lf 68725987057749) (lf 120952453488688) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389501021) (lf 693635711844433940) (lf 8389501021) (lf 8389501021))) (node (node (lf 34636831121423) (lf 963877533915988008) (lf 34636831121423) (lf 34636831121423)) (node (lf 4362559541) (lf 900814494748737576) (lf 4362559541) (lf 4362559541)) (node (lf 12987084341976450596896) (lf 6051171642093026263048) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 141303419248833) (lf 999883785980215322) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 9597689991) (lf 3244337) (lf 11006509092) (lf 9597689991)) (node (lf 88255274414894044227608580) (lf 1035951072684589152) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1695939) (lf 806222407751811080) (lf 1695939) (lf 1695939)) (node (lf 9298226494919463764140) (lf 693631313126834188) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14161191059) (lf 3277151) (lf 1071978764487606352) (lf 14161191059)) (node (lf 26941055082509) (lf 1035920283741765672) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101255893) (lf 1153057304226037780) (lf 15101255893) (lf 15101255893)) (node (lf 16443547861) (lf 720654010402734094) (lf 16443547861) (lf 16443547861))) (node (node (lf 10805780629) (lf 878300893584719896) (lf 10805780629) (lf 10805780629)) (node (lf 516119) (lf 1008923974744932438) (lf 516119) (lf 516119)) (node (lf 9298167940976811344028) (lf 130849870561350) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70927023726687) (lf 8117306064141126238228) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 122606352326811) (lf 1135014320024813612) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362592315) (lf 1080989266169593896) (lf 4362592315) (lf 4362592315)) (node (lf 6913024035) (lf 9445399573259522048008) (lf 6913024035) (lf 6913024035)) (node (lf 3424519) (lf 120956614574106) (lf 3424519) (lf 3424519)))) (node (node (node (lf 110512261111943) (lf 3277117) (lf 5369282608) (lf 110512261111943)) (node (lf 8412490009117514285188) (lf 1135043458626453624) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6375989319) (lf 1071931486091722760) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485231) (lf 76971183046668) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117110136283283) (lf 3506535) (lf 130856782774366) (lf 117110136283283)) (node (lf 34637904994319) (lf 1135001674567352364) (lf 34637904994319) (lf 34637904994319)) (node (lf 16711950537) (lf 87966299349024) (lf 16711950537) (lf 16711950537)) (node (lf 1693419988264583224) (lf 78070694674446) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 102815008792731) (lf 107214061928494) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023575) (lf 1135043456009207928) (lf 2023575) (lf 2023575)) (node (lf 105784551419033653416149022) (lf 129749620490291) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9445881521099733975230) (lf 1153002877057810452) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8191210140627843072142) (lf 131954483036212) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325179) (lf 1080987067414741036) (lf 17114325179) (lf 17114325179)) (node (lf 134155788370084) (lf 8117306057544056471560) (lf 134155788370084) (lf 134155788370084)) (node (lf 3293455) (lf 990879885126139936) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 286725) (lf 3195157) (lf 87966299504672) (lf 286725)) (node (lf 53330676293663) (lf 109964250529850) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362592305) (lf 1080969475362652206) (lf 4362592305) (lf 4362592305)) (node (lf 61029808136231) (lf 74772159791112) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7379454317793297612932) (lf 3440961) (lf 120952453726256) (lf 7379454317793297612932)) (node (lf 3154452519) (lf 109961633005592) (lf 3154452519) (lf 3154452519)) (node (lf 7449731087) (lf 76970511982604) (lf 7449731087) (lf 7449731087)) (node (lf 9372026984762366017710) (lf 76971183226892) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117110136348821) (lf 3260781) (lf 117110136348821) (lf 117110136348821)) (node (lf 11142328850567594819598) (lf 963865988238589998) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1008923978503880856) (lf 10737836064) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 1153058410315284664) (lf 1071934784022118414) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 837756402579759250) (lf 116561320050772) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825639449) (lf 7084306415907579953182) (lf 3825639449) (lf 3825639449)) (node (lf 140202833862863) (lf 130849870561360) (lf 140202833862863) (lf 140202833862863)) (node (lf 70927023841377) (lf 1071938082557263892) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 873787397950718084) (lf 3359007) (lf 8781641058972081029152) (lf 873787397950718084)) (node (lf 12953329821) (lf 1135014321366990912) (lf 12953329821) (lf 12953329821)) (node (lf 140750441922720) (lf 1144024269400817728) (lf 140750441922720) (lf 140750441922720)) (node (lf 1941739) (lf 1062924286098538504) (lf 1941739) (lf 1941739))) (node (node (lf 9961448981879698046982) (lf 3293515) (lf 122052099571782) (lf 9961448981879698046982)) (node (lf 22542605918217) (lf 7896044216647034552344) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698569875) (lf 78070023610382) (lf 14698569875) (lf 14698569875)) (node (lf 2023669) (lf 122055186694156) (lf 2023669) (lf 2023669))) (node (node (lf 10671546515) (lf 3424633) (lf 10671546515) (lf 10671546515)) (node (lf 1369129474381414440) (lf 1026922980091658298) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14832853203) (lf 1112511164757819428) (lf 14832853203) (lf 14832853203)) (node (lf 17114816699) (lf 8707854072781503954958) (lf 17114816699) (lf 17114816699))) (node (node (lf 990879889489084564) (lf 1026927928028200990) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 16711622825) (lf 9150395795362336374814) (lf 16711622825) (lf 16711622825)) (node (lf 53332690051105) (lf 16577822828) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304358904033) (lf 8117288053041151606810) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 11074117765) (lf 3309861) (lf 1062939679261065252) (lf 11074117765)) (node (lf 1351717) (lf 131955624009812) (lf 1351717) (lf 1351717)) (node (lf 12027736550504854511622) (lf 1144039663100477540) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 132507057823949) (lf 639588116121894924) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10738581644) (lf 3473751) (lf 17180917830) (lf 10738581644)) (node (lf 11745468579) (lf 131951999811614) (lf 11745468579) (lf 11745468579)) (node (lf 1098999269653364884) (lf 81367283400724) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389566565) (lf 8781316789903305113614) (lf 8389566565) (lf 8389566565))) (node (node (lf 10330428900450345598996) (lf 3506559) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 828761849185206420) (lf 123158725361760) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1567320846489067604) (lf 974896) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 141304224719085) (lf 720657307461222420) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 34636696870927) (lf 1135014319756378152) (lf 34636696870927) (lf 34636696870927)) (node (lf 8389091373) (lf 1080962877890134056) (lf 8389091373) (lf 8389091373)) (node (lf 17248821471) (lf 8190993954647226564616) (lf 17248821471) (lf 17248821471)) (node (lf 9482770504547611443392) (lf 999883785980395546) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 747680011046158471) (lf 3424565) (lf 120957285662756) (lf 747680011046158471)) (node (lf 125906229436579) (lf 1035953271707844708) (lf 125906229436579) (lf 125906229436579)) (node (lf 1925339) (lf 74771488727048) (lf 1925339) (lf 1925339)) (node (lf 69826438291503) (lf 8117288045344570212364) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1220629) (lf 3490145) (lf 1071986461069115472) (lf 1220629)) (node (lf 3020201997) (lf 783720903631814700) (lf 3020201997) (lf 3020201997)) (node (lf 16711950551) (lf 84667764465690) (lf 16711950551) (lf 16711950551)) (node (lf 1040503) (lf 8781370833098833657870) (lf 1040503) (lf 1040503))) (node (node (lf 10805780617) (lf 963877532842246168) (lf 10805780617) (lf 10805780617)) (node (lf 1515687) (lf 1117015863360159840) (lf 1515687) (lf 1515687)) (node (lf 53332690034719) (lf 120958292295760) (lf 53332690034719) (lf 53332690034719)) (node (lf 115457138711701987074490430) (lf 81369229557780) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 87421577519247) (lf 963877534318641198) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341791) (lf 1080959579623637036) (lf 4228341791) (lf 4228341791)) (node (lf 1876069) (lf 8117261021547782684680) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 130852219371546) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 286739) (lf 3375385) (lf 1062937480237989920) (lf 286739)) (node (lf 1297089473536073758) (lf 131954483085370) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 4362543153) (lf 9150422829054728552500) (lf 4362543153) (lf 4362543153)) (node (lf 135255434215590) (lf 1062924286098276360) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 1155085) (lf 3195205) (lf 130849266335792) (lf 1155085)) (node (lf 11342766243) (lf 1134992878205894680) (lf 11342766243) (lf 11342766243)) (node (lf 130856783569038) (lf 98415686582284) (lf 130856783569038) (lf 130856783569038)) (node (lf 9372022478413690945710) (lf 1062926485121712140) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7822230218758660702340) (lf 3285391) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040583343) (lf 1116988375569465390) (lf 16040583343) (lf 16040583343)) (node (lf 1794139) (lf 1071944680231256096) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 9530032142) (lf 8389615707) (lf 8389615707))) (node (node (lf 981886983952621714) (lf 16107724956) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8120705081) (lf 1080956280149180446) (lf 8120705081) (lf 8120705081)) (node (lf 140202699579599) (lf 140746079264848) (lf 140202699579599) (lf 140202699579599)) (node (lf 70927023611969) (lf 8707854076080038838292) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 2483101701) (lf 3178785) (lf 8781650066171335786528) (lf 2483101701)) (node (lf 15100813465) (lf 123158725681248) (lf 15100813465) (lf 15100813465)) (node (lf 1859779) (lf 1080987068756918336) (lf 1859779) (lf 1859779)) (node (lf 1925347) (lf 120955406614536) (lf 1925347) (lf 1925347))) (node (node (lf 81605370723245044522893318) (lf 3244369) (lf 140746078945350) (lf 81605370723245044522893318)) (node (lf 31338833158153) (lf 1144024266716463128) (lf 31338833158153) (lf 31338833158153)) (node (lf 5704933397) (lf 78073312182286) (lf 5704933397) (lf 5704933397)) (node (lf 2007219) (lf 130851279847436) (lf 2007219) (lf 2007219))) (node (node (lf 14429642887) (lf 3539321) (lf 14429642887) (lf 14429642887)) (node (lf 417827) (lf 1135009371148746810) (lf 417827) (lf 417827)) (node (lf 16846151899) (lf 16577232932) (lf 16846151899) (lf 16846151899)) (node (lf 8389615725) (lf 8781650056275731136526) (lf 8389615725) (lf 8389615725))) (node (node (lf 1302559) (lf 1135014319085289502) (lf 1302559) (lf 1302559)) (node (lf 4228341787) (lf 1080969474288910366) (lf 4228341787) (lf 4228341787)) (node (lf 70925010313297) (lf 630578717843881992) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224751809) (lf 738675006653104154) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1543577607) (lf 3424553) (lf 999889283538534436) (lf 1543577607)) (node (lf 55528357437477) (lf 1008923977362178134) (lf 55528357437477) (lf 55528357437477)) (node (lf 647179) (lf 9150621006130030886998) (lf 647179) (lf 647179)) (node (lf 139104127590605) (lf 78074720927756) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1812111379) (lf 3178845) (lf 999920069864292432) (lf 1812111379)) (node (lf 102266259734690) (lf 783718704608559144) (lf 102266259734690) (lf 102266259734690)) (node (lf 12618104422856248672278) (lf 98416223453204) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980582645) (lf 693632413309550606) (lf 16980582645) (lf 16980582645))) (node (node (lf 84122774184073) (lf 3309953) (lf 84122774184073) (lf 84122774184073)) (node (lf 1098977826827436180) (lf 139651399778430) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 139103053766813) (lf 12013142086) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345131228) (lf 8191075026037589147668) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 86440483642843358226989070) (lf 878307491996762156) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 8389042221) (lf 954873083440300072) (lf 8389042221) (lf 8389042221)) (node (lf 15101304993) (lf 666607514862911496) (lf 15101304993) (lf 15101304993)) (node (lf 3227907) (lf 1153006175592693786) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1188963496369373188) (lf 3473719) (lf 122056797306916) (lf 1188963496369373188)) (node (lf 125905424130181) (lf 1144039662764933220) (lf 125905424130181) (lf 125905424130181)) (node (lf 15906480269) (lf 990866690986631176) (lf 15906480269) (lf 15906480269)) (node (lf 13503584176538181550126) (lf 738667310071709708) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10182836929063844724740) (lf 3391845) (lf 8781650099156684619868) (lf 10182836929063844724740)) (node (lf 15906218149) (lf 109962706780204) (lf 15906218149) (lf 15906218149)) (node (lf 16711868569) (lf 12013748250) (lf 16711868569) (lf 16711868569)) (node (lf 2089207) (lf 738668409583337486) (lf 2089207) (lf 2089207))) (node (node (lf 1269787) (lf 131954482806808) (lf 1269787) (lf 1269787)) (node (lf 1466535) (lf 1117018062383415396) (lf 1466535) (lf 1466535)) (node (lf 69825498701903) (lf 122057803939920) (lf 69825498701903) (lf 69825498701903)) (node (lf 141304358887647) (lf 1062930883168043028) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 122608365592731) (lf 1144021519413788718) (lf 122608365592731) (lf 122608365592731)) (node (lf 8523341855) (lf 8412580083304722071596) (lf 8523341855) (lf 8523341855)) (node (lf 7315693605) (lf 720650711867850760) (lf 7315693605) (lf 7315693605)) (node (lf 3260685) (lf 738678305187987488) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1335429) (lf 3490073) (lf 999887084515360800) (lf 1335429)) (node (lf 123705863954589) (lf 109964250579008) (lf 123705863954589) (lf 123705863954589)) (node (lf 35737953509409) (lf 9371810779537410097204) (lf 35737953509409) (lf 35737953509409)) (node (lf 7449976939) (lf 999873890375745544) (lf 7449976939) (lf 7449976939))) (node (node (lf 1206988890263601156) (lf 3342661) (lf 1071977664975962160) (lf 1206988890263601156)) (node (lf 11745419427) (lf 900812294651707416) (lf 11745419427) (lf 11745419427)) (node (lf 184724396580942) (lf 9395658764) (lf 184724396580942) (lf 184724396580942)) (node (lf 17181843694) (lf 999876089399083020) (lf 17181843694) (lf 17181843694))) (node (node (lf 2080579607) (lf 3359091) (lf 2080579607) (lf 2080579607)) (node (lf 1071961176664227982) (lf 864790094971142196) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241869851) (lf 90167940005924) (lf 6241869851) (lf 6241869851)) (node (lf 8523833403) (lf 990869989521752078) (lf 8523833403) (lf 8523833403))) (node (node (lf 86322065875085) (lf 878294296917508126) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526453) (lf 7084324430306089467934) (lf 12953526453) (lf 12953526453)) (node (lf 8265145767599913156766) (lf 16577691740) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70926620958785) (lf 129752305074196) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 106501) (lf 3293473) (lf 140748226822176) (lf 106501)) (node (lf 1335331) (lf 16107765955) (lf 1335331) (lf 1335331)) (node (lf 21744091140) (lf 1117024661869101120) (lf 21744091140) (lf 21744091140)) (node (lf 68726792429613) (lf 8707863076682223829000) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 13892968591) (lf 3375445) (lf 1071977664975962182) (lf 13892968591)) (node (lf 10920724719606218145800) (lf 810734804814692382) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12544308438262509879316) (lf 9530433550) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056371) (lf 6051198666989325418510) (lf 2056371) (lf 2056371))) (node (node (lf 13745439023113) (lf 3391869) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466531) (lf 963875883843240000) (lf 1466531) (lf 1466531)) (node (lf 1810525) (lf 5369126960) (lf 1810525) (lf 1810525)) (node (lf 8658067565) (lf 140747018862606) (lf 8658067565) (lf 8658067565))) (node (node (lf 52229017165851) (lf 878307491728326696) (lf 52229017165851) (lf 52229017165851)) (node (lf 138001528610971) (lf 1135039058096914462) (lf 138001528610971) (lf 138001528610971)) (node (lf 12987084341976450695248) (lf 76974940848136) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 141303956250849) (lf 84667093352474) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 2617368583) (lf 3440943) (lf 1153011673150832676) (lf 2617368583)) (node (lf 88255274414894044227608610) (lf 1135024766928781398) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1679555) (lf 1144050660901109880) (lf 1679555) (lf 1679555)) (node (lf 9298240007368016167084) (lf 8117234002149041668108) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 82814444134824463330082835) (lf 3293533) (lf 1153042459476590672) (lf 82814444134824463330082835)) (node (lf 128655344124066) (lf 954855490448949288) (lf 128655344124066) (lf 128655344124066)) (node (lf 14967038103) (lf 12013699092) (lf 14967038103) (lf 14967038103)) (node (lf 16980549861) (lf 8707556835206096961550) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893321) (lf 107212853936152) (lf 10268893321) (lf 10268893321)) (node (lf 516147) (lf 1117009266290393172) (lf 516147) (lf 516147)) (node (lf 139103053717661) (lf 974918) (lf 139103053717661) (lf 139103053717661)) (node (lf 1139548161054703836) (lf 738671705970737172) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88521357615255) (lf 1026927928967725100) (lf 88521357615255) (lf 88521357615255)) (node (lf 1423205655862738988) (lf 8486511172588747358248) (lf 1423205655862738988) (lf 1423205655862738988)) (node (lf 6913040483) (lf 81372987424776) (lf 6913040483) (lf 6913040483)) (node (lf 3547567) (lf 1062934181703188506) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10268778631) (lf 3440955) (lf 130852890460196) (lf 10268778631)) (node (lf 125906229436549) (lf 136355549569144) (lf 125906229436549) (lf 125906229436549)) (node (lf 6376005711) (lf 1062924286098300936) (lf 6376005711) (lf 6376005711)) (node (lf 140203907735759) (lf 8707601870102859120652) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10182981059645284720644) (lf 3408231) (lf 140752253354076) (lf 10182981059645284720644)) (node (lf 1433647) (lf 1026915283510263852) (lf 1433647) (lf 1433647)) (node (lf 16711852233) (lf 87964353167392) (lf 16711852233) (lf 16711852233)) (node (lf 1693423836756623476) (lf 8707601871202370748430) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 10404369013426501148682) (lf 107212988186654) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 2023615) (lf 136355549249656) (lf 2023615) (lf 2023615)) (node (lf 69825364451359) (lf 1466448) (lf 69825364451359) (lf 69825364451359)) (node (lf 140203773386943) (lf 9932685332) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8191075032088930599054) (lf 954870335466537012) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114341567) (lf 1008916279237279788) (lf 17114341567) (lf 17114341567)) (node (lf 134706081079461) (lf 738665108900970504) (lf 134706081079461) (lf 134706081079461)) (node (lf 3211535) (lf 8707601881097975398432) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1597575) (lf 3244315) (lf 1153009474127659040) (lf 1597575)) (node (lf 123708011454623) (lf 1026927930309902400) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197695649) (lf 1080969476167958586) (lf 141300197695649) (lf 141300197695649)) (node (lf 8255299691) (lf 1152996279988043784) (lf 8255299691) (lf 8255299691))) (node (node (lf 13758734477) (lf 3162443) (lf 15838576688) (lf 13758734477)) (node (lf 15503515783) (lf 6862972505321892069400) (lf 15503515783) (lf 15503515783)) (node (lf 14430150867) (lf 1071955127001006092) (lf 14430150867) (lf 14430150867)) (node (lf 958515) (lf 1152998479011381260) (lf 958515) (lf 958515))) (node (node (lf 10268893331) (lf 3539315) (lf 10268893331) (lf 10268893331)) (node (lf 11215908654132681343016) (lf 1144013271868620852) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6107586587) (lf 135800692539428) (lf 6107586587) (lf 6107586587)) (node (lf 16980599003) (lf 1071934784022380558) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506840682645) (lf 109964250300446) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953526441) (lf 9371720695450234617886) (lf 12953526441) (lf 12953526441)) (node (lf 9371950412022486253726) (lf 16577708126) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304359002353) (lf 9445795896623801139220) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 9463472261) (lf 3522851) (lf 90165322580004) (lf 9463472261)) (node (lf 11208532131) (lf 963886881576763476) (lf 11208532131) (lf 11208532131)) (node (lf 1468229559387799623) (lf 1144031966519083094) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1639378441399468076) (lf 130851011411976) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 10805698697) (lf 3539285) (lf 1071978764487606342) (lf 10805698697)) (node (lf 101166412513444) (lf 963857192145567774) (lf 101166412513444) (lf 101166412513444)) (node (lf 16443482325) (lf 1062927585371848718) (lf 16443482325) (lf 16443482325)) (node (lf 8389599349) (lf 8117234003248553295886) (lf 8389599349) (lf 8389599349))) (node (node (lf 31337759285257) (lf 3383707) (lf 31337759285257) (lf 31337759285257)) (node (lf 93091568007182266614972436) (lf 1135012669683630144) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12839492374438441861204) (lf 120954265763888) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852675792889672658419804) (lf 84672327663636) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 52229017165839) (lf 1008913530189774888) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362559533) (lf 6862972514117985091624) (lf 4362559533) (lf 4362559533)) (node (lf 12987084341976316379168) (lf 639585917098639368) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 9482770506747171700960) (lf 10335158298) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 10134560903) (lf 3309873) (lf 1062939679261327396) (lf 10134560903)) (node (lf 95119098552483) (lf 131956429316192) (lf 95119098552483) (lf 95119098552483)) (node (lf 1794255) (lf 693629112828510216) (lf 1794255) (lf 1794255)) (node (lf 9298240007367613317292) (lf 693631313797922828) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10403111059) (lf 3318163) (lf 1153043558988234832) (lf 10403111059)) (node (lf 59926672416805) (lf 131952670900264) (lf 59926672416805) (lf 59926672416805)) (node (lf 14430150857) (lf 720660606197432346) (lf 14430150857) (lf 14430150857)) (node (lf 16443547829) (lf 720654011073822734) (lf 16443547829) (lf 16443547829))) (node (node (lf 101715094446217) (lf 878304192119652376) (lf 101715094446217) (lf 101715094446217)) (node (lf 319511) (lf 131955757908054) (lf 319511) (lf 319511)) (node (lf 9298167940976811278492) (lf 135805658841158) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 69827243663455) (lf 90169885884436) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 122606352326807) (lf 1144021519279570988) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362592303) (lf 1117024660258488360) (lf 4362592303) (lf 4362592303)) (node (lf 15504023779) (lf 6051225685288554807304) (lf 15504023779) (lf 15504023779)) (node (lf 3178761) (lf 8781641055673546145818) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13490004101) (lf 3309885) (lf 120952453644336) (lf 13490004101)) (node (lf 8412526037914533249156) (lf 1144050657881211000) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7449731143) (lf 806222408020246540) (lf 7449731143) (lf 7449731143)) (node (lf 140203773452495) (lf 990868890009862156) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 99516339658901) (lf 3539303) (lf 140752387571806) (lf 99516339658901)) (node (lf 61027123601455) (lf 1144008873822109740) (lf 61027123601455) (lf 61027123601455)) (node (lf 15101141145) (lf 87968916832288) (lf 15101141145) (lf 15101141145)) (node (lf 1693423836756623416) (lf 990869989521489934) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 102814874558611) (lf 107214464581684) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076653869361316282518) (lf 1144050655263965304) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105785658228184424664121374) (lf 129754385449040) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445881518900173848766) (lf 990873288056635412) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 8191210140077751713934) (lf 1116999922052169780) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 1080989266438029356) (lf 12819226783) (lf 12819226783)) (node (lf 1099008066820260004) (lf 8191093033839028895752) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3326223) (lf 999887084515098656) (lf 3326223) (lf 3326223)))))))
set_option maxRecDepth 524288 in
private def p39304 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24cc456878308e601a406485c9250e3c2c944c5af09314a1e23681a10a4a166c2ad855f0ee61d4636c8750a50749f405e844d24c618ec4818933115a12642da900ca4fb1134931863b1212237c3f8847b089e49f404a8e48a4fb1134931863b1212237c3f889031266216c239844f250649f405f80951b614a1606d8758a4fb032c02e927d01714a0e22692630c76241c487887d120624cc42d847908e6495c748841325030c8c17b80b9003a49ea93fc4c10215495e0159256a4fb0bdc939c4130645498e23c847b21923c44209927d017a11e4864847b1e22104c239927d24e611dc85e8783084e403c2da926d143a2fb485a809f0a4a498a93ec4731d1e49d4499885b06460bdc05c801d00ba386c01580930fe2237c43f927b87aa49e61d692778c5a0b5a93ace8f089e1fac04a527388ee42f42d0926d0b8242d2938c0db24df14c40c4526d8896150c46a890f116212628a5c44f0896452a935c09b17e549a622692652179499e226900f24cb0b8c31d52638b3630bc930d20b0d29497e0158092a4bb0ab424c832724b7486c45952598b82166a92bc44d2465495622785a10aba12ac8ea525388b21154928c6f30dde1652927c1f3080202e2926c44f0896115c925c175019a49261208026a48f002c038524583c6488a921c0930fe2237c48487370c7549060158070a47f403c9178e629f47078c0f68fa2a47b484406791d89043243c41042c584820bd208dc17702f2046c16281d2a477090416b523983c6166a91bc76f0b3548d6120827ca3bb2404484893111be206c3f891dca46748a4049523188ee42ea917c73d05d6446631d9119012948b620e841f06fd48ae19c8337004d48a688c863aa44f0ab412a52258e7a1512911c311017148861518326a43f1cb431d521d8f9219e43e1521b91be217a90cc1e30b2d485e45a88d90926112c2a051d5806e475290ac015242711bc050514188d64502908c08900660242884c2892211483e2d884988b3b237c48445998b3a117c2cc520d88c2119c2cb520b8cee19c423451818dde0ff48c0477d8dde1df2904c7210ea10e9e1d382c2a40f0ccc07f839b06951fd63fa89310fbd48161b4836503fd480e2e2855e915322a42295201911e22b28ffc03723fb024c8fdc49323f31fcc44188b4a3ef024c3f6807123eb24843f151a9a35224f28f9c7f723e324cc48151ef8a16141c3d186d30e0d47b626081a4a3d70fdc3d48428a3d30da41b281f4a3cf24fc49e47078dda0e9c38351e58a3a07240ba422b8456109a8f1c227084d47860678174a3bf474404951dd812200140ba51db8fee223e499888ea3b305d48ebd11d0fd1475604891d3886a47463f98883112d473e1bc81f4a39b227449087f8a3971ba48844875927e21d28e4c2950c1d471e3768706a2fb1bb48be51c582ce08d28e1c4b90d7547060ae8108a37f1bb41d3917ca37b100434451938dae464a8ddc39f23730fdc21151b78dca1b0c88986fd118346a446051b583a20b161b082c5105146ce377871b0ef146c649291af927222e28d6d19b029146ae19983970db60d2a8c1c6f1230521a61b086fd10d246a649f8922a3330e4c372919890a3245442851a7872e108a8d2c64b0ea9468e4948926a34341141708e74a33f1b5c3a9519d8296466e3ea892c869f0ccc1a75199856e1bf48cbc851122a24aa8cac333072e0d2a8c9c6450ea107ee432892483ef07dc1ba81faa3231fac8c7c93310611d3e36b86450bf21acc3a748898db61d4a3ebc7d71111204e4948812a31b039c0a3518b918e23ee48a88faa3131bb4368918306ce1c1a8c3c6ed0daa0e743834917927220423edc7db122e1a928c2c8651021460e2ef860e90cb24e443251818e4e1df28bfc7db10d20d82427c8871252213a47ac93f11e9449e1b09127101d45f63678706902f0e4415b814b10a2245440a47d58faa205a8bdc3350dde1c9c35d434986660d221a6c333069945e647a893f101d45de12782b2a2eb23d449f884aa2e724fc46051718e361dea8b7c62722db0904168516b886a459c0785169847e0a828b3c8931787243c40547598a5606221a3c333068d1d563ac86a90ea922161c783891785180636c87568bf70f7c20d8361224e2212215c5fb0d561802213c42b06ca109a62acc3718aa1e2462b516583ba458e06d8188a2c31b742fc515f874a0b0a8aec90522b72484448515986e6108a269c6eb09a5455e1b0915590ae0b16494886c85830b041b382c4a2a700d416e809322a30c848a7c7eb1266216a8a6c0930fa31fb43e88891086d452e04a854322931fbc8a3c90f11a945162f7803d086d450e14c82970d1145063138468a27f1884234513d85e2196289dc895108f237c42351398a5a1aea89bc301015544d6313913385e2196a898c53108d1445e01a911701270224049512f807a0ab402980708157022c055512d874210a2895c4cf0d4a230c894c939123122664988898a24f24fc434512580b202aa891c7e9224324c43fa511f82a60dfa88ec9311035446e40e89330fed446648488df0fe1445e12c87ed222b248442248e791d2239a889c49b099d44461fe87270775443e24680b884df098c1378026a21b0f84103841a8c270a74309510b89b604942864c4f8dd21bac62751098bae1822883c25f04d6009a37bc6e50ded2a961c1838d1549) (ReplayFast.packedGroup 6 0x429a970c47908ee42fa48bc0c70196017403485371b6203ac239844f08964b848078e8f082202543f887e90fd6237c498893310be206c4188323064e0bdc05c81af03da082c0d28fcb0722039c0ba91d501a6035436484b7029222e648b88b8a5c3031c065845b1b624b84926805d1b62488c0d781ed034a3fb4020924b9f92113431c8457089e112c2f790511d1a02543f489311036492a911c47324454b8606380cb00ba11cc227844d089611e47439007012a10443f887e911be24c4484885f103618e419185ef05ee412c05c81af03da09047e182d7075a05da926c0c701960174239844d20223a4420891dd0fe21fa446f89311212217c40d8639064617bc17b90550172010c0d781ed249a3f3296fc1dd24dd4b7606780ee81d703ac85452db8266042a96cc53103154b5e12282d6a46f172c91b52d58eee166a969d22f21854b463b7868aa59f25dc10d8982a59b1b3c3ab52cb855a4142964c0471f894b1e23492c5885e1aea961c62d25754b0670e82ad20a94afe099806ca57b386c86482ad0c5a414c95dc2ed22d94ae612082cea56f090413c52b590364782959d11d120121ee499887aa5630e8421052af8b4a150a956c39f08454aae227844b1202242449888df10361fc40ba8005012d4aa61a0810ea3c3113c22591e09fdb113c4848fed11be39743f88094a4db12ac2a25269808e499e1209296a4c70bb41674dc1921e21f26d8c2e305c23a3a42bc8830fe503ae226847b08f24a0c6d888571e2218ec48488df0fe2241c48788d5120624cc3f089011262206c23d80eb1dba47746e08e48a4b300c421a4dc188f611dc78681dd1d9a11e478981af08e6113c2258175019a001400580cf1d7618b40ce804524c63c2c2a29259095637040ac810aa4c70674292846d10ce11a410d8f150826260a92cc44b0a8a2246255810b026601ba075c47b120e243c46a92591e16242446f87f123ba392423b8f0d082221f448289211122240c4998831035e082c10783d90b6a3c544338ebb01da03ac21a51dd889e025242bcdb1035e11dc227844b10ae078c0ec92691f8e02f48ee8e8a90cf149423681a30b864a8242bc47b08f24a0c23b844f10ae49a448488df0fe2219c70b80bb012a3a2a433c85708ee402c9348907121e235492c90b1082211ec23c9283120624cc42d832710fa20c485e8db1035e495c1568e8b209e011c4334fc585da0282433c20b07b204cc09d833b1eea068c260811290af219c42b4def921e20d242bc47b08f24a0c6d881af03da498c6f78fc510ae02ec6f1514b90b60c8a42bc44d10ae18ec05d8e1a90af104423c847b089e112c4808903120e24c4499890f103620c442d887d02ee05d41058323064e0f641d780cf01a60a1c1c283070292204c42b4fc5882236c40d7847b08f24a0c227844d24ce452c31d8fed1cba48bc7e2514b9d1e42d42d8914aa4cf113c22692671cba44647e55267889e11342258fed0c763a3c70d923d012a3de43f887e90fd6010446f8931126621fc40d883107b205d4105833b019a04cc260810e9fdb113c22589011f4724c440d817706220eb4162c62d05ae0b141694def9b6206bc227844b24ce37bc7d180bb23ba398a433c86724da3fb2953c93311a13fb623d8479250636c40d781ed24c6113c22592671f46240448189311266206c3f0817702ea0c441d68005001601c431682d7055a09047f648679b6207b493a847b08f24a0c0d79263089a219c31d90c2a54b18b4345486788da06bc4808903120e24c4499890f1062216c43e92a308220c8c193828705620ab410583d507b204ec09c832d07ca1a6e34d892910ae0c1a34dc86d10ce0d8434d833ea547206c29281af08e6113c2258fa306224a640bb52a18982156a94cc3ad24ff18b416b802508d149d603480caa4c711e4227844d0896432480892a31f9a18ec20891dd1202240c74889311266206c41881750416033406781331ef6068c022927e9b6311ec6d88f0ea4b3112c9524db188f611e4941925908ee11cc227844d24c602fc93a8e1b251a385491780bd1b6123e647c8929128549d623c847b2506498c05e90c324ae3a32931c47b08f24a0c92c847708e611342259275011e02ec94c92631c364a3431d92a11c294a6623b90bb201a4a64936c44d08f611e4941926d254e18ea936d0b50b6249b2953c44b120e243c46a90b3254b16c42a1526da4da42d2951c479089a112c86490b70c764a862d8929f920e451c2a15299a01a104423d84792506496493a8473089a11b42929299219a432c31d89031266216c19182f7253b02e400f929b8c5a11a294cc47308221134945876f219218ec48189071266243c42d887d06460c9c17b82a3055a02e482a8013003a4a5c19d83d8a52f0bb413c52958b8e166a949c5250b3549d6239923f082249d4499885b06460bdc948c0b9251f01740655275889a240c31d9274a51b385c70e8e1f250f14943b79286a47f11dc23c8473089e1134809900b202248fc3b7900925171494943c5c30b354a0e94182e31e214a0e16c82db05c6414c864927d862218b48b652639dba398c05d8deea4b31134931863b08f649f49418413250e370492c80c11db9496623d84771e1a241c48788d5120624cc4a58473089616d43cc875b24b2150c78552598a4a4962943c47b08ee3c3423c8f131206)) (q (ReplayFast.packedGroup 6 0x12147874fcb806e113c2ac84ab23a6025a48bc0f5118b24844044837903624c4446480b925223122b7c24104fd15a6217862f08d11316318862f0d7503ae075872d122e13148558fcb05c61cdc857880b214e121478480bd214e11b43968569219606bc8038411090a3c242368fc30176384c91f8f73034649542d08d5b106e237c42f8327055a15ba91fc13b23c242f61058b99903624c4417456988da432c23990a7090a3c2405d8e13200e1044971846d1aa63f0c0db83110172018c2b485a11ab620c441b893311be207442f91e1064e3dcc15681a30adf4b24825456988da15bc04d855f1582149c2b484db157d15be5cb8b99173a15bc3d48b9e901742bc23685250b8615642af81a1033642f42e1852508e63c2424390ad250e1dbc4058594a17b42bc2e1846d0a4a157c0d090070822066c7e181a31ee615642558473217a06bc8f0881b126220bc105813b0176384a85ec19b1f86068c7b980cf0342401c6a780bb2516384c888813b005a03c4404892110ba0c8c17b80b90136007416744c581d6131485e90c2a4070c4495250bd8e7a42ca7bac76f2529131623b847b122e03ac396846d098a068470e80bd1e1938762929202898b245c236847b08f24a0c23b80eb0e5a131480590bd0e6e430470e81af247e104423d84771e1a11b47ba91e1103624c4417820b027602ec70b4e1d88ee1cdc860900b08da1cb470e923f9f8e432e0cd852b219317342af4e1d88ee11ec786873721824b8c236872d1c3a3dd67ba81a30b9a49527e7c211116a20e644188389c3b11cc05d8e170822113c226844b019e04ec0168e1d12422024077833b078a0cf40bc904f1036011c498890110b218e419183270bce0bdc15190cb04fd387642e881f0c5a48fa262c91708da11e423d80eb0e5a11cc29284c51e223c4c39b8f150b863586943876f0abe15642ca819b101704b40fa83f52495131623d84792506245c075872d101606bc0f981ed098a1cdc209900f219216d41888d5b106e237c42f832701764af2262c52508da11cc70e928d084e404c6b08d631f9e104494e8f7d034615844c184c5097a4a8e7478468a53b478440d8931105e082c09d80bb1c3d4a3629285c30ede15642ca86f3093e138425f87c308420d8c1b38e8f08d210bc307905386221a3a747c62b0c521aea70ec52508da43348088fcd0b8610442af81a31ef6478440d8931105e082c09d80bb1c39202e075872d122e11ec23c928310161cdc86485251d1d202e292880b1d1f11b423983112539202e239847908ee02ec946852508da433480885c30822157c2ac81a3033612ac7bd8fcd0276033c01680f11012202c490890f10ba1f9419182f70172012c037491781d6113c22689171d1e4b4c8594fcba1561cf48524e8f9d1e1cf47444d5b8822083a48bc0eb122e356c7e590a91b621cb4227847b08ee3c3474590bd0e6e43042e8905308ce14ac7e380950fe21fa446f893110be206c91f8f75033e49562608562a47f11cc227844b019e47840bc81af075a0f0419182f724630b5c865c01d0171414e396844f0896157c2ac819f032a12ac04a8f7520a63f1a7e5cdb10e5a113c22585250b8a157c2ac819f032a12ac7e58e871ee648c47e14fcb8a4a36c4239844f08f611e47e58f111c923c4c7668ebb0e6e025478a87e9246e24c40d792b49f9711e46d8844f0896432c39b8e8f1ef23f2c918c09520a700cc06787e90fda24c4490881b1012414a865c47303c602fc2928565089e112c91f928d012a00ac3f487ed1262248440d880924624a1c7be90cb1f9d48c6227844b1ef63f34865c0cf20a705e41e280f49ab748c448b90a908f211ec6d884731ab63c4474790c903c602fc01b92871c36024c86587f10fe6104c46f888310be21fc44b8323064e10dc17b82a3055a179c05c9053249b004c00e8d5c9ab711e423d85c508b203ac39684730e6e356c7898f15246e1dbc109821b0b2a1574925c4e10f85356e075873708f2116423981e3017e356c91fce93246e3a426adc47308f21594075873703c64a346d8844f089a02543f888df1212217c43f86390bce356c191832705ee0a8c15680b9002600746ae92c1250e415a6aec45b04fe0cec1e883ad05ad356e6d8844f012a1fac49987e10fd224c440d87f3110622d423985c508b2078c2cd80eb0e6e159422d872d081e0f042038d5d017200740258d5b250e358424c9255032a444416b4d5b8056356c911c2a900e1357622780950fd224c440d87f3110622d43f888df10be159417b832105520c446adc47908f61164100844f0896356c6ae811b1f9a12640ca9254922f245c9184e63872e108248bd0a9122e398c065900f1b623a3c23d8f1101d61cb402e92229cc703ac39b8479122e36c43968473018e032c02e8e63244614947498e910b864a1c2af855923db07b48f652238822149423991dd0fe21fac46f893310be20c419182f7017206bc0f6820f0b4249548f685589cc711e491f8e63202247743f4893125452bbe00e82d6922f48c485480c7122e032c02e84591b6203ac3968473089e2bbc8078e8f0822025492a87f10fd6237c499885f10620c8c10782f71fdb06bc05c4aef88f2031c48b80cb00ba36c49269223035e07b47f6924b008601fc17a8aeea49701746d8924a922f245c918d23121514b8e97090ad0906) (q (ReplayFast.packedGroup 6 0x3244208847f089a112c1718d81035e07b40d4914b0e7a18ec4808903120e24244988933121e237c40d883110fa23543f8926d25a5452e6b48d651d2a45547e84d8181d611d423f88671b0211cc1889290905b23a44164d81889e113486a922f1d393246227844d203640549178e6490cf03ac240847d08ea11cc22688670b4232446c091ed21be436c78c90170e6e104c171863b1206241c499890f1062216c43e914b035e083a8f6c5c110cd47767ec92851f0d36062e688669923031c2d08d810b8611d4239923f082247b474d82e1192247728f6c47508fe16846c085c3247e10442408473089a0b8c8f681af03da4a0c39b863b120624cc4188d5aa3db109c948831121d61a5439b8b3b0aaa30e26c0c48108fa11d42398e9721b63c6480b82e508224aac648c7f10fd6237c499885f10620c8c10782f7035e4a42433c0eb08fe120423e847508e6113443384271922360478c8f1f1e3a3b7c79082e308221cdc31d8901120e24c4487881b10fa48a40d7847d08ea120478c852508fe3c7c6568cb108da11cc1ea83ad251a47b4767528d88fa11d42408f190a4a11fc78f846d08e6478475e862d0346260c23452298a4a166c1ea846d075a18b493f84690cf2288a6c0cc91084e11f423a8473089a360486f90db202e1cdc20982e30c7624044818907126224cc487881b10b621f48a581af08fa11fc23a90dd08e6113c22583d507b20cec914852b1fa647840ba8f81019a01140d181110a962cfa914c3ad08da4bb28f6c19b167e260c0c6855b08d2038c36c8e8ea2970f6419d92969b033244213847f08ea3604873901b0822452c8b5c2d905b649f482f514b88ea11fc873852508da11cc227844b229606bc0f68fd722d61cb48f683d502ee447443c51ed875a4bb28b5c47508da157c2ac81a309563e14067916b0176389a8a5c59b23da19e433e8a2308d136062928c91084e11341718d81229618ec48189071266243c42d887d2451498623f84751fb247847c35229882211b497492eb0d2947b62cd80b9003e4984974514b88da11d439687370abe15640d1819b09563e247ed80cf22d602ec7154d8188ea4062648c48108ea11346c08c911c963c748f68f209b0311f423a844d1d2e437c86d82e50e6e48a49554c9188fe120423a84730a4a48fc2088c911afb35f46c08e9b05c247743f888df10be0c8c17b9291035e07b48aa8fd69923104423f848108ea1134171914b035e07b494187370c7624044818907121224c4499890f11be206c42d887d0fe2477419383231922397c6b0c28708fe1204227844b07aa0f64196838507ca05d40698d60a5073a7c6c78d8b22aa3f6a8a5c2e3082211fc23a8473089a4a442cd82f725061cdc31d89031266452a941c42721d6363433c9282a47f113480d901f1cca47b617187370c76242446f87f123b9219e075847f090211f423a847310ce35f46bf90db1b023c74873901b0a4a4a1c0d781f303da3f5c8aa8e9b08da4a343a183bb25d94556208844f08960b848ee87f10fd21fac46f89311266217c40d883106460c9c0ba817704160a1c1f280d3072235861b09155060d219e075847f090211f423a8473089a0b8c6b0863b1202241c498890f103621f48f6846d247e32c46568f191e3e3b7c2929287082206bc4338ebd23c20f5476783ad033606342af802301c61d24951523fa47e4b9a94bc4110176388c191832705ee0a8c15680b920b6004c00e9296a47f11b422682e30c76241c487887d120624cc42d8831120224c440d847f08ea149497292c125d648fa976c31124fd4bae208832305ee11cc94cd29907a948fe2088473089e112c19380bb1c520ab4830804725d606bc0f68fd9247e05d41ec820b1f0e033419d813303460422975d28b0f3e1e84974cbf101362cea960c47f08ea11cc80e9287035e07b47d2886723c23d2a8f6c44d05c6358431d890911be1fc4075848108ea4aac8f691dd1c954aae23e847523ba3a5a8f6c0eb05c611346b0863b1212237c3f892c1120624cc42d847508e647b49438743035e07cc0f692ab082247741918c8f05ee0eec16252d3889e112c8ee8e5f23c205d41ec820b1caa033419d813302194aae73292ab1f494b0623f847523ba3a728f6c2e301d611fc23a92c123d93586075847f090211f423a84730e5a4b4c23692e91e323c7c2928d60a5d34b4c39680eb25ca4b9e23e847521b14b96236847f08ea11cc292928d0abe156480e81a303363e1c7ec80cf095611fc23a80bb1c5245ae01d813b22d54b4e075848108ea3c6c07592d30e5a0b8c23f847d08ea43648f6c4730a4a157c2ac928d1d3a11cc80e841123ba1fc446f885f06460bdc8f69290a5a7120423a8f1b08fa11d486c92c188ea3a6423f847508e64b4c94381af03da11d4171844f089a112c01b80930fe2237c484885f10fe18e42f385ef20323f5482e8411247a0c8c1938f8305ee0a8c96052d385c611cc227844d0896407420891dd0fe2237c484885f10fe18e419183270bce17bc17b82a320c24a440d781ed1fb248f47c392c1809209046ae52bd921e1f9295ad2a711594a960f69270a53b240c49988aca52b0bdc191528da50e07cc946528397e20bd4188862d04820b5c948868b03da4442403c7e100eb24cc403407380ea0004039525586ea10823f1c3270fc6248442e50cba176) (ReplayFast.packedGroup 6 0x23426bec7e10fd724cc3f54d71885a11a26b6c3352221358650e8a290f16289246ac8d5121e224a6aec7250ef9324639e863a9233453c1914909861a0dfa404c3f5101207f21ddc33507f60eea481c36903f121f6188910e90c31134225873d123118ae359862b0c1e1a3a42fc5b30a85206e19a83ba90130da421043e588220c8a075c6310d7501b6075806d07c9113e20983d487cb11d42408f1a86870bb408dc24105a901b61f280bd07ca03ac23e8475068601b40d781e303b23f4c08d8e97089e112c04a8fa30fd11fce31682d28ad3220c430406d87ca02fc07584750686046c23e844f089a01b46d98e231c4e15a49178e208ad311cc05f844f089a4a1c7158737223101b607583e500da1fcc23a8343023611cc22788091d3602543f888df10be21fc19182f7017200742b4927a901303ac1f2806d0fe611d41a1811b08e611342b4881a8fe711d423e90d908ea0d0c08d8473089e1714292928710123a6c01580950fe21fcc46f888310be21fc44b8323064e0bdc15182ad0172417c009801d24f61cb421b8fcb0bce3572404c475023611cc2268809103718ec48189071266243c42d887d250120260298475023611cc227872d0e6e3a7c01580950fe21fac46f893310be21fc3f08fcb229a01c4191912f0bce0a8c17b9063249a02e2036c3e5017e03ac23a83430236113c226806d101236cc710922f1c4d202607583e5068611d408d80bf00da15a487080eb08ea495c74c456988ea15a439e90e08ad311d4868406d882611f423a847300da388c9438e2a82370b8c8b5406d880e103c209840508fa11d422785691d2e436c86f92570056174404a872d07821fa43f587ed126224cc490881b0fc220240368fd3032a14ac2ae8759046a12ac06680db026603c47c0406d88ea11f46b88d6d00a60804240844f0896046c0bc82a9019e01b46b08f808ad3014c203840f08260804240847d08ea11cc227844b0b8a149494390e91d3e363c6c592570056025439683c10fe61fa43f58883126224cc44b881b0fc210d403884ab0552157408d81951fb50d0e226847508fe439c1718e9d08e611f486e81e3017e38a401580930fe2237c48486390bce1fb449088090fd624cc3f087e91262206c43f885f24ae1cdc875844f245e4354945876d0ee214942e285970e5a36246c28c9106460c9c17b82a3055a02e48308013003a0194031827f1aba0dfc1a185590ad2127c35d4c9188fa11fc23a90dd0b8a014c6c18d8704021204227844b080a103c1e084070796324408d81790552033c0368f871ac304cc0cf823499233f640ca8759046a4774066813301dd31b62e092a0927b17042af4919a53e18ea433c3110df718b491d469b92321a921f2c0eb08fe120423e847508e61134225886719221a6c86790dd21b63c6480b873d05c6104431d89011206241c4988933121e206c418885b10fa23541ec83d50a8a0cec255893d035e0f946588d611f010f9623e847509020f9478c469b81d61a6c37d4b3fa4d62cfa37dc47521c11a6e648886701d611fc2408475089a112c17186fb082235f40d7869b1e2e3c7c39e863b1202240c48389311266243c40d883110fa23541ec83d50a8a150c19d84ab0b663c843b78c6d19623af46b0c0ed041532c6022819701b60442636c3ad08fe120423a8f1f196206bc239844f08963b3c0ba91e1019a3af4022862d021e360409083ff03e91a6e6be81ed035e10441718475089a112c8aa914b0c7624044818907126224cc487881b1062216c43e88d507aa48a42a283e588220f641ea847f090211d41918327041603b405d83e518da35846f243e5870a0f94143832b02720ab434d5229875a1044188862d05a602ec1768e2120b247b61568326a2ab1044171847f08ea113c226844b21aa3f6439e863b1202240c48389311266243c40d883110fa2354930817507b2151402280cd067612ac0878133041535f620882e308fe120423a8473089a112c6be8cb11e2e3c7c39e863b1206241c499890f10b621f446a83d50a860eb42d085b31e421dbc2cd8467252a360634782d7048a090c3074d7d88e61044171847f08ea11346c08d7d08ea452e39e90d09b0311cc05d841105c6113486a8e290e7a18ec48189071266243c42d887d06460c9c1ea82f7055a0eb405c9061003a498a6bec63b120e243c43e8d7c908b007413e46fb85c6324443380eb08fe120423a844f089a112c80a8edf203a1cf431d890112062414483893112662484487881b0fc2211443e88d50df606bc0f68fa523c205dc0ba85451e960eb4066800f000a12ac02283110c5a0b4c05d82ed1be23fbc156809b04aa0cec08846fb81d611d423f901d09023b7c23986fb1afb0f5449ec3ad124f0c4431692308df703ac23a847f203a104c80f876f080e103c67f8867202a324423e8473089615142a184ab0b42166c23385310a5e35f42de88e311c224a449f8927127a1d9c5c08b7b0f5a1d5c5bf86bd0df535f623a8fa5080e103c2408edf017637c4029847f203a33f467f847d089e112c0d380451afa0f5c08d817906760aa40668005257e043a6bec3ad0622026c1694c9190ce03ac23e8475089e113464890cf1d2e48bc86d4c9190ce03ac2408475089e11346488e4b1e2e48bc78e4c9181d611d424088671922104423f84731afa03ac23a88670902)))) (q (q (ReplayFast.packedGroup 6 0x6bc054539da72a08349cdcdef0ff544660b09118a72b12149ca5399836647840545397819e03c29cac1bf01514e4e06d938f808213049c7539180824e3e0b0810aa71b1354254538b80b212040d993898152448c04853878c2e18e29c2c62122614e0e026806ea7031f44048537f827601ba9bec62d22614dee16882d505220fe418b537788de4dda9bcc46f05e6011c050537785e202829bad1d125054dce16e8092a6e309142f240978392025a9b7d31722494db624281c901594dae08486e102154da68bf880f02954d9e260810ca6cb17442af53638c4a188c35d535188d64d429b0c10902161b841a4535f8dbe0d3a9aec0cf12194d6e12285fca6b309e413e85f706954d5e22182f70c061a22089c11304a94d568a586bb0c4a11a29a9c31105ad4d4632c865d0e961a5a9a7c535077206329a6c2a300e14cae242932aa6970374254532fa65e44a29a4d12125fa44929a3c443268b47348925343a60e01ba089c33b021b044c00a810ca6830bbc13e533f8a5214ac40d533388d617dc2fa9332a67b1d1435d533b8a661aea99cc31122dd4cde47b88cd0be535c63a68745229635c435d533583b24afa999d14b0abe156c3a291c2a6630b74897932f9afa497a996c4b312514cae0e480a8a6530bbc32c5327896603c2992c46b26471d2c32a5321896610d298fc7f70fd6025298ec39906954c6e1cc86e106954c662e987c8a62f448c04953158f921f1c38d8780a627084c05c531187fa1c9c3c0530f8d362042438c5f311be21c2986c45508c21962985c8fb10794b3624392cc88a72084229530980a61f4c44b8434a60f49b421a53058916166a981c51d115220940ba53018a2e05e288fc5110a8105960b2911ea5ff226444652fd85ee45ba97dc3f910354be636c8752a31f08dc8c74111808a044297bc76f0b294bd639483baa5e70dfc978c1270256009a977d12101514bb641087fb01514bae0678174a5d31fdc05452e78b9e157a884c5e922114b9631a8544a5c70cec6585131891244c2970c2f701554b5e39a863aa5ab49b421b52d38faa052a966c04d226d4b0634d88f6a57f06448b152bd8d1e1664955c6032547132422352a18a2222a294fc51702ed4a5e0198092a52b18ec2288542a51b064488c528b8a622452943c1cb10e54a0e259843a82b701240ad52818a2e20fa93ec517247b033c0bc523780560242901c51d012d479602680a8a3ab0b9492f514d809a02aa88cc0db0215444e04980010155442e5b2856d16bd442611e883c929f0c04892494d8392243449fc00b015124e630b83010cd924de2468926926708f443849318e4e206a315c6b10c5524a604491d49243023491e491f806e453248ec6f32215025e0198096923711d424a4915891248da487c48925a9243604691e491e31ba4884460b8dd2182a304c6e90c110ece19683b2899f1bac26748ef8dd6444a37fc6e50dfd1be637286f88dfb1b9437e44d18dd613423b2c6e70ec91d9e37387668ec31b9c3b047698dce1da23b1c6e70ec505ee046817a82e702340b94179811a05e20bbc08d02ed05d60468174815b022c056433f86560cfa053c08b014d02be04580ae8153022c05440918112024204ac0890129222e445911891d31234901488b88ea4b82441c489250d2006445880090ab222c42a48199116206241dc92910751f3649487cc8fa7220c3e9488191062202424c883109120964418824901b220c40647ff91061ffa436c93310d900464998010908724cc42140d791d2035a464c8e9119122f647488bc847b245411e48df922a23c234dc9390d351f7649c87dc8fb324e43ec48db927224da466c93911dd016e49f805a904f24fc41348a791be253a43fc8df10fd2296487894c8f9f24843e7489d9242227241fc931107d1f2e49887ca914724c448648a19262236a352c91f0d49227e48e86a490e3246c3524523919a148a229c8a508a521be451845290db2284229486b914e114a41fc89f08a50d864388360907b21bc1b0483b90da0d82401c86b06c108f641e823c900320fc11e47dd907608f206bc80301ad1f6640080d680b71f6402d47cd8fba016a008c7cd00211f4e3e980108f9f1f3c00847cb8f960042892c481011644928e4c6f1239145c63779170a3771ea48dd4885872622123bcc6ef0ef12a961c78aa48f031bbc3c0477b8dde1dea254c42d09511dfe377877e81cb0ce4072434b86660d2a307c6f10c1d184e37886128c1b1bc430646118de218422f2c42f0bc9136e37984daa3b31eb48df516f85de45ba627c6e5189d237648788dc812f022406791d9012d49ee01082cb0319056e1bf815b06820422936c88f0fc1452e294914aa493010c924526b88aa117c2ad491191be2442931c75d0cd9486624585250b8a4862930c72105a9495e02f806106fd493624485250b8a165a8bad175056548fe8ae8638a3bb00dc8ee84948fcf220c3f3522f899204cc2835229832a1d628eec8ad0fd602428c7c2f705a145ae39e8542a253014c920428386c21a94894886a84f70a0c00b827a874310841cb83a1021145560f3837ea297149c35d5111a222480a88cd2e308fa11fc86e487386c2222c43950eb8f8a4b343e3481d9266207241ac21100e64af441a4fcb85da49f27d1c39f0841362631792d69b070dfc03283090171360610888d1a31e) (q (ReplayFast.packedGroup 6 0x1ebc3d087b30d0a1a2c17b807f0a1153362318021003a005c0988296a81b0124086810b066650329a2d257010d01fe37886030a4e14ac292846708c6132426d8371025e04a48a5824505aa009c48e82d90052026403f9344a99711f47965345a68a532c3f48092a9974484a658f2b224a42eaa65c8992242532c787847d087d532e242914d26da37a29a2cea71c9e3a342429345087d5326294852b08be0c4449392f5017a0b12493c23528e6249aa5ec61708f220fa977d2ef0fd1521ea43905ca9730b9431d54b3835e165a49fc93f02e952be28b8174a91f1faca415487a9723fd4a5994af20ce521ca47906ea90f521c7af94af20ce12cc28885a3296652f2a63d211297f45242a054b9a97e16c4a5c54c5a966530e04491dca97f521c7af94b3297e419ca60d42d115a223c99054bfa966521c7af846d1cea47ec90854bd8a8252b68a394959162125aa43d4b3295a41bca4a8495115a1fac95394831cea11bc236819720ea419c7d9948729771cf428b8542a95b52b4a5cd4af20cd52b6a5694870a2222b43f592a72906150c73a846f0e7a41d2a5bc51108ee21b2a4ad4af20ce52b445692a70fd6521ca418e7508de41d421594951f66023428b886d0a861cd431a90790b8e2d8aa4ad4af20ce523c7fa94ad115a223c9908f5f115644849528ef5296e5252a47d4ad11564484a43948f035e078c77a80a9296f016482854b5a0ba52ce23a9050a96316842ae54af88da39d4044905d20a211d48ee456380b2110a2aec55d08b2158aa56d487092552ae22d82d6a9531c841dd54a78eba15faa52c0590881528e93e80f5078a1512a50c51725d5527e178949d8c4e0b52a4dc8d50a89526644088d8a92f10d446a8540a92b02a49ca81af24e241baa49c02105a9523ea47906708da11ac82e8e7520ea124c01b88ad0fd652461758092a91f1164a478fb3257e3d7c990915b115e5242a47d48f115a5246249905ca91f145c04684590fd64a9c43694831cea11bc83a861720ee245483c87350a85521e22c85a30b6216bc8378ff520f2125445688ab0fd62074447912126423d7ca4792bf122a3ecc83b808d0a2e520c41f8e750c2e521aa47c1af03c6077477a8fb3291b02a428b948b801605d2a44c0530881521e2379074a90b480421a5483806e0242427c38b109d520614482b4a8ff461c13c465f8d821bda32bc65708b6197a309c6750c2523ae40c88ea852f009c915829706fd213e15b884f083551f608b820502951c7638e871f08d151ee1f68762a8f306ec09a820ca8ef11b40d0855aa8eb1b1437e547387e2206aa38c70b0ec551be3cf84010cf245c28cdc6c3028e466c37c546d81da051a1ddc17d077551ae22688af092951a623d8495286a02aaa33c6210cb5519638d877ca55f1444957540f8116072428e940f0151518e2929461891211a2a2fd42712351e062018780a8531734a14545da5821822a2dc83f120218ea906d20d0b2a100c3bd545982724e9aa2bd43d04f94fee029851127f54f869f09162919b0acc46685f2a8ab1494a115453832a5146295855a919b2334426544f8b864bdaa26c045034602829bfc02d26fd512e2989449832e458aa23d237288b47e4a165443a856124aa20c16902aa0dfa97bc48925ed50fe97787dea2cb06448b2543d846e0042a1dc7cf0fd950e63a585d10abe119c32a543788f650c424954358ffe22d2a19c83f115550c6455912123c94ba606792e8a85f06cc054542d8b62124a424c849121550ae3f388b48fb300443ec8802a8531d2c2ac5427913a22baa12d1f90121508e2458596a84322cc24a541fa3f2024aa0ec51710d94c0e0679302a60b078c982541b864202b4a0cd12110b1505e89093fca82b006c04354138a6207f2a08c2ed048245b401380b3053604ac033540f8ffe22a29fbc6df27ed4d4e3169352a81b03641bf540b801a01c296ac03125a950262f394078e5a1972a02c721103521ae16f861710d64f5212cd13b04b1500e01380fb05014bfe97f8436a5ab44bc2f792d4a803177c35d53d98a5e4f62435c59d10d54ffe01e85ef08754ff602c848101512246018889108694fee28a8513006211040378119086a10dc22084430962175c89553f9a30e1422636c525034631b29fbc27306914fd618080aca7e704d414153efa7de10d289bc487226d4fc6259932127df23549de53ed87121be29f5c893112e2f0c3f380f181e2002c03753e9895610d29f3c0cf27690ff639383fd0ef54f96473889ea7c7013401d937f24da4c829f0c3fb03194c8601d9320a73b06fc2d3939ca7bf4ef49eed39527b71ffc46c53d98c6211a29ebc1b323c94ba604680590366004497453d58bde4e1a9e9c5c10ab14f462358658a79f04cc04353cd82d6055c1bf52c78e8a4d8c96353cb8a4a45029e4c483107d4f1e8a38540a78b0e6c1a553c3901a23629e0c1af121202e29dfc313062a0dfa9a0c241268124261848908a77b169c88f53bb8332036c0c653b98fd648da7f6c2f71fda082a9dbc267004d4ed60db93b38a3a05d2954c5cd0ab1058e0b192a8888b110c222847d099d4ec618a9290a75f018c032837ea2ab07ac8aa53ad8a3e14849d5c4b7275322f444f48bb8936175c25b85f311be22ea9d3c49b099e12dc8d788c2a74b2e6410653a38a2e06cc9768174a743050443988caa73f) (ReplayFast.packedGroup 6 0xbdc6ce53818bf20bbc2fe4ba58e962e92924c2e502554536231924880ff22ac24a407d80fa1c0403f494da23a4484242894ca223208445850818fd6177e456849480ff177c295852900fe06842a78e17058a089c90e4e179ada51cc3e145df80fa01fc2a78691174a1b4411387c88a9b1a44a3342cb872a03b48cd407d88be119c295852900fe067c0d082cb0a9a177c16383a71c2e01f240fd115103d385e2a7819f0342385a73bc2ad1bad385e292852b05ee54145d28de38bce1aaa493c33d04b50e9e37986ed0a1101f62ef82c700fe0684233807d0bce0bdc22f852b0a52067c16583a70d5700dc9c043a78a561494a8241298252009a03ec5df058e01fc0d084671cee0b5417a82d90a9e067c35582f708be14ac29482cb00fa0e9c13f8029124e4dc434086750f8a101429585252a0a14ac292850f01261fc43f4921b2242420489294db08f645340568de30392385a840c3231e05249e17b819f299a452a1d3c30b08ce0e9c8a5836305850e9e1859371074e533a03ec5df058e01fc0d084671cee0b5417a854f033e1aac03e89269cef0cdc122914a924f0904021827e8d5746541a5839d243901f615d82a308be118c233852b0a5201fc0cf81a10596010c2ef824105aa0b642a682c7061e0bdc2a7852500fa1ae49b892570d0219d401387c5019a1014a708525124e3e4c01980930fe2486c35587e922421fc490d831f224a4202493c52b124e3cfc01b80930fd244744868ec2924f14ac2878033124e024c3f491211daa44947e449278066024c04b87f124361aae18f8f0280fb149c292846322960dc491584db00fa141a163c2c729a1177e22f84670a5614a403f819f03420b2c2a7854d0a4e149419a8d6d103651cc3e2837506ee0d94187869122960d2c34780c5048a177c16884db05ea539428342cb86224c4c009801d00ba01941689277066a35b440d91110d1e0d94348918305ea183c161827f0d560d2a03fc5290a56117c03f8311058e5324493874b174a4bd4a1c94d0858f119c22f86f10dde1a3a13ac3110a56119c16882d3003a4bd4887412b85c20b9c823409985c60b6c73b407f80fe14ac2928463013209d409583fb05964bc40ff412b84ea026403f941b0a56149423194f703fe0df4095812729a20b1c013427580fe14ac292846725ea0b541698337048a0c3c0ff837d29bd0266295807f08ce005c04c92f505a9026613a809900fe149429580172a0607fc1be837108ce4bd493b868126e2537e8a5941b8e9212fc2ae42758a4a01fc29580172a0607fc1be83712872452c2ef845f0bce0b6423382750d120bdca6f874b05e215742558029083a506a13ac27529fd0266292807f0a56005ca8181ff06fa0dc4233845f013209d4a1c914b0bbe1a14a7fc691085550e63a486dd0ab9026622c94ff28720262a82ce6129c2033c72c550387fe0fec93b550187be0c6c143884ea9ff1a4404c54fd897e452aa7dc56b11dd53e68f388e08133026417a8043018953de1bb83ff29a153d623d80ac883b010402280c4815f016424080ae80ff01fc2ae84bf083953ce23d8494a9e3480424a54ef807610d2a76c49500765212a72c043010a15ba5d2c46708b21a4432a441d80fe08d4295852928e6107420f8459174a1a44a3382f105de442ca68830b05ee5392a75c6c527d95396062869122161164a3382d908ce19542f3855d0a56149415f85fd0d7213041bf92570956539426f93450052506e21d888d112e448442b80932836449474654e582620334a6e94e19cc2393ca6a8ea6a9bb00dc8efd1df0869536e7e18e871ee6429c04b8f08a217119c22f8cf18de21bbc3424ba580fe157411a846708be536c5d287a90d1e0bdc26082350a5614a4a398405299a442c67854d7805e46860268070a2171494287846729ae442c06094dd05b20b5412082e923415376a6e83231e0642647b680971d05537642d88590fd64484a0d912526da42eaa0dce4f252e3b0a885c52529ae119c22c80c5259210ac9b8914b18ea35246978d9f19720ab417181c9090a506a678c52b0a4a119c7f28cf11f7e3f5476a914b05c611ec122937106460b5442c910b22420304055804d1bd1442e16c85e72216538c48f8e5ea99b14ac2928d9c974b08d4a6d94dd00fe14ac2949473083a107c292846708be1efc34486ef05ee0c2ca7094cd05aa53941a18ba50bca452c19c833329d236766778cb51b3a2edc66b54e9809204225d2c23529ba119c22f868905ee107c20e87bf0dde5334a7282d90bce09cc2ae84ab174a000448f8439111a4484a73ce8d224a393a885cf031f7e442c0678f6ca217247ca6a8e80974b08d4295852928e610145d28f0328d2422a5d2c52529c601b41918ba510b24484055910b1e3153963df86ef05ea030404c846729ca452c21585e4a9cb118c1b880672455476e8ed9124a9c70c8c0369421a4365082a70d4dd0f7e1bbc295852928e6149c292846708c6136c1b8812f0252452c12282d50bca009ca6fc27501320bd2a6ec46708be1e943dc8684a9b708d4295852928e601fc37894d1299e19d42ae84f7169153665658ab7078a2ae2a6bcf9721f63ccc5dbc0cf29a92eb6191941922492e965db8ba5078a2eb2a6ad36d29a7446c48654d1a4ee362419b914aa99f1a0433a87be80ff08d4295852928e6119c22f854b0e92))) (q (ReplayFast.packedGroup 6 0xcac90884b3122d4dd601b9375242157f62d78496922f245c3f655fb88f6022c198832f009a00c424a87d311694a160cc9284a44f0cbc1959226abf30cb4195873d07ad57de196832b08220f42afac053174957ce23a951ea7ab0b7c9ea55f18a4a4f4aaf7c5a72bdb1444a6352a38c064a8c2cb55eb8602454a8e8d1d1252d57a6aa4837ea223570488893e69afb35f403955e781f2009a2a4c54908d1579641d88e30b754f4631393d0ab8311dcae055e38a22150a962c42d25895786236944d0346011406d852b1962042c2b086db07360bb41a455df8afe1764aeec49b0e264eaaaedc1972bb3036c44855d78a861854a0355d585e6197290bc44b092520362d88031096604ec90b87e7101a03c2ae9c1972549574601795cf855a552aae6d5692249572e288847d107d57262c4877ca2cb14c48b254ad8a8211dca5654518c4e0b42a18c47b286250b297ac46d28a106160c292f484b3096421b55c7855a5532ae2c2d905a1570e9908146ab8316ac24955bf88f650b2adec48501514f2628893c8a7db04649f688c109a51a36244860c8d0f1a342308686ab77036c0c355b989ae165a33ec67d0d0611a29e2c56d029904163708105278956de1c986f8ab6b0e5413a55b387261bfaacec3e92b3956c609681feab5f1afc37c55ad872e56ae36d8348ab5303fc0d255a788021dfaad2c7892b471c2c3b25551890e5542ad0d43526d9567e3a2953e8e2f1c5c3b2559d8e2e15c43b2559b80aa015c41d559987ea1092acbc39d069556564a08768ab270e7436a8348ab2312049ab558f81260f5cac6cdc10fdd562e3708107232956268f3884aab0f1b842ac486fa2b621ba8dcc3a30f4a46e28a7c327229e0252ac2c29d062d560e3b881e50b3556063688706aaff5294455557d815a5064191557ba4b60c8aabcc4130e721e62abbc32107160c8aabac2db07c955ce0cd80a0aae30b8404a5373806a4dcaab7c2ad05ba0c9aab6c0d3022e05d2a7bc04f29ed52fe2d094beaad70b6ca94556985ee4b0aab3d2cd0602559269cc4851a715596a0c8320aac71aec747842f28c55586232868ea917104ca45555fa8561262aa5c0532a9555761bc82bcaa97552c48d555b87360d1aaa8d551015555661d68342a56b4ad42a1555788ca009aa19d4330921555602a81b90151554e36a9206a87f50fc037484580262112aa8c7fd122219b2aa7c47f2a3d553623d804d092a552ea158070a9171ce41ea40a78366083c418882f103a448405680a70896522aaa4c0df03ae0622aa3c399068d55162988f7589123dd2aa1c2b9047e09e2aa0d149012954fe2fb85f50d7554f62d18477092d54ee1c4833eaa730cb41f38872aa6f0a24a9ac5d70c1554ce23c8496aa6308a49bc54a589025292a97c5f70bea452a08dc2ef023554b630b861f10e154ae4a18764a6af0164890889926ae02aaa94c411064d549e2d395258a2245aaa91c037086954862eb861b2582472aa52c89922420164a5280a9099252ca320c46b08ce19042b0551f80a6110aa8ec2e50125546e21a88d50a7d54668eb8090a97f52fc04a55178a4a50a62359428a8db0e1ca36414d823a23ba0a2c14d06aa0512a8ac70b0ec1540ea8181fcaa1700cca85545183365142a89c3790585544604083a502d9543e4a687e8aa1b07b40c754db85da536aa85c091210311d484055098b6a16b486d4ae9867a0b6c574550788da4b22a82d44300dd53fe48e8504a9ef01448bf54e588fe1102a70c021002e043aa6fd1970df9536e12082808adf15bc17a54cf867e2194a674b33884e2ccaa68c49b096d533e492947490d30aa443454cd8bae0a0aa65c0532155532624094caa837093c12883d8a6e311e424a41fb83f60cfa9a1c52b2493173ca3b514d8092043c010827e9d0b1204a524e1788f6124a69cc1c923c90b1e173809284eb1b0c37c41538b12100c3bf412b9dea17bc799412395d62ba41de8aec82430134a1f80708133492404c411182563a1203ec07d1c2e1d2409082750222152c69c85270a56149422f8153018a0c4405c81230ce90486295852525ea53dc16383110241054e0ac815300ee03948a642759c2e04443a5807d05ea09d40b380c49b3b35b434541118182385c2a58d390a4e14a429585250222206c1ba867589b64d0a088ce170e92044469c807d058e0c2c9b886f10d0219d46ce87c6a6e3385c3a4854f08b234e4964874b0182152c08884672836452c2159370824304840ff541b8de64d0e22485049c2f01f41168d39299214ac2948e17243a12fc1634d9d82aa48b2635cf0f03923f2262ecd6d0d1d047e091811f004d04463578335066e119c16a86b9270204425d2c03100dd04461b7807d0222059c8af4b8d88f602aa088c3350d5e0b1c18882f7066614ac29281110ade01246ce41118a4a14ac03e833708ce0cd416a86af058e2e94188816705ee118c088804b24560bd40228d9c822301f419b8467066a0b5435782c7174a14941b8852b06da0c440ff82f702662e3462e8c6b09560bd40d08d9d06660ce40884d3980fa0574a0d4c6b80624d0a62ed46918b92e366bf8c6b195a35bc6748d1b1a720ab40e485ef1719506e376870100fa0ea4295846708be055427d941b229650e46c48d6d0d161eb4a64c07d04421572a1cc30b061e0dfaa0dc701066a149429582c70622) (q (ReplayFast.packedGroup 6 0xb7c8ad946b247d592e2c887c2a83f010c15d941eac93008413c564188020fcc3e15327806204ec067932699230b8c648563fa0ba4f54871563ba4f205eaa2dc61728b522061ec863b1102242ab19c46d03464b22b10c46d2c33066c964560d89825782ab9c46d2ae557fe88e93e6abef10642d6820eab1b0cf41ec54558a4a31b423685c10916011c12082ed2592561ca2a859b2b7213546b680e50686119416780b1004d561e176824101664aec16786310775542e0468517285a53f6a5e88aaa79b066c2958560a76305ac9e691552761507e1a08278a777167431e53b7836e14742be4453811a147422993e6a6ab54e4352534d8eba30ea99dc0db032e042a99ac4b327794b9e295818a8d3f023434f52a58a6258ca913c5ef05be18e21fdc3f50841060e1fd818303f147762d3952711a2356a8ebc55f29fa15728e8c52b2775452620a820ea1e3117c22a856109e2157a818c277276d3556199833705012116025934d108934de0d69633035134968a480929a431164233865a8c8311ac32b86410cb9346683384b31ebd339e8e8932099c300dc66fd41f0929335623c8475202131be2c485910a1131a603181f109ae03640a8813098bf168c2d79030927711ac9aa493588aa586248bc47f29111f36b0995c08d4311dc34fc51d107d0d6e09d937f001603ba1acc5170a223f4a1abc51d036e05da1a8c339066a0632106c5ab0b6a43c202dcd5500b632ca0eacc5f244e338202dc05b05b200dc04987f1108e245c0ea820d18d2489c1778d1883ab016c16c803701261fc443f8cdf00b60b6401b80930fd622b4044832f06621fa43e5911d0fe221fc423835108d614dc6aa835b0d420d641ab869f065a0cac31981d504020f5c1e884130e7e24ec49a882718de33141778ce1244e246c3e64cc582f205cc28e81d298df0654690491786a2245c69b8cd506a3350c02d82d9065a0cac01b80930fe221fc8ee8c6f1aca475caff835119ce333439c83d102ba07640c88d8b080a174c11a4c6f80b60bbc637805b05de3644aff82d9006e024c3f588ad0fe2211c05f8c71244e54f466291651a4947766a181d580b60b6401b81d49a6706bc3ad857e80b7016cb104d218a564b9a688c0932b1a0f42634c0bf18d134161208cc29a071cb4b1f405b80b6179c6768d428a6b14d499d41d581261fc443f81d499db00dc21b889710ae338e170809283ab57dc683405b80b6075448b846b006e0b8404987f110fe58fc66fc2e1065a0cac39683d699870b5497d82d0922f11ac198832d006e245c67180910fd244740b98179035e143c28e8d410916561a48bc16f032a14ac681960d122d075602d8037198634dc0ea8cfc99870cc4196803719aa330c17080930fe21fa43f5887f223a22b4afb8cdf02f2112c24a4cc399aa0cb419580370a5633b417080930fe221fcafb8cc3122e0f44255841328523442676ccd5006e066495282e101261fc43f5887f115a57dc682847709293356198832d006e022404887e9223a335467181790896477266accf7006e02443f588ad2b8235040f69285198e542c699405b80b6335469b8d6506a2475caff872d19ce3334b1e933499ab016c6908d9123ae33b4aff8cd5266a1164233865d0e5a0d42690c0371a7a590469091652c760242ac7c7eb2b1d016e02d8d37041b33f4a41958d2bed016e1068d5500b6520c3f588ad093214f449456478b62356ab22c4352c87480424c4d21998e57fc69e4c6f98de475c67082dd26e61fc44239227017e317a637cd2105ba4dcc3f88847244e02fc637564199c6475c69e563f8c4e1972b1ec45908ce1972b1dc7eb1a82563e456953c86a30cb4195803706a1340e6719335198d016e196832b006e083402d8cf706a30b84ac7420d806e34f468181d585c257dcac6809280b7520c2d8805b0fde511c8a3844b0a85016eaff91d706b60d441ac83570112520c2d887ef0fd650ec6f79147115a150cb0f85110f9a016c414880f03aa05241065639a3f60242b1bc019004a09e2b1ac48b017158ce06d818eac631b7c1a4562f8d521acc2fe562d8de604b41bf562b872e5662b14c62705aa046c9ad52638906498ab13c6d70bf9589621b9623a40254f2b10cd5519655116a22948284b300f412c540f890a503a974c48125d14c260189308a503023494053ed8d8a4fb2889c47b2225587e23a942c812f147404b519b872a466a913c02f244d57e617595f8ab07172cac1561d8d821bf2ad2c2eb012901f62e8807c81af0cc406b4801865e200211ec32f04791f7619787dca50700ec94155438086550a38bc3e32b49158e240856287d30fa438b553b8d8a54eaa3ac38928e94e36296938c98db11b4636528b83ba4a2a91fd23f086d493e245924ea89b11b4a26411b8c4e046ab0dc6db240d5866230865aac2f4db488d817aac2b1254b09d201086d4e4e0cc9392ab0f189c2e2846b065a0cac9e5859b1ada260408d89f1033e0d3c3a69586ac2314ac0ca855eac1f1cb42b0560d8956173c2ad4917806e0cc419589172905582e1f98316ac13189c32d56078b4a529aafbc2e12bed076e0c881db2b760fc411a56038dbe17e26aacd5501160164a1d51d7a906475cb01511980824462b02c04102b24a32b01c331065a4c02a1dc331065e00dca1d9482a37b46f434256018b8a156aaffc0370662) (ReplayFast.packedGroup 6 0x754b2c4c79a89a31e445bc2d9243d075618388ad111e496425588b510723e5ca3583251a2e3fa40ea8f59209e57842d590f11f59075601888ad111e10dc2f492590d9612ac45791f51156226442191f128d614dc23a8cd9291257d430b86eb29a2126c09c88b7274e1a7c7af944d2bc20b640ea863b0e5e1f6a7f4c565006222b4447843724b21b2c45791f51156226429b8fe908ea5224a2c95f49fd331b47ac4d17806222b444784370bd2496436588b5107222bc8fa88b3243647c4a35813b26fe12bcafa80730096013c0288d131a2e0ac47f4904f0b56102c401869b0c361cbc9324fe9891610447f683e49f2f0c941839659006222b445788b51086223c8fa883924b212ac7f49101055a01cc0388133001a3e5c8d8d44d03460b6408951019ec257847da929918da41c27f4c8af23ea04ec03982ad20e93de696489091e83116c95d4d5585c654a2192d6591aaa0c921adc2ed06b535566aa830686b704ec03982a304f60cec1ad4d55806259f266dd6792a95336623a80532ccd1d7e0299674864b0c1c7e58f41064a4dc490790f8864b46c401888ad111e10dc2f39259095622d441c88af23ea22cc90d80471aaa3fa43af841105da090491a884505460c9417b92bb08ca116ca0180a08ebf091c66c8cdb0ebe3de27f4d1011f3a10442d590f1261e3fa26aad1b1006222b444784370bce22d441c88af23ea011c24582ed048248d44228d5505020a8c1cc954b216a3de42d88d5b18d24f028d8c8ad111e22bc8fa8031086e179cb434f419e824dc48824f41860e00c4456888f086e179c92c86cb095622d441c88af23ea14dcb3296871e821e0c20c85b50d2a109c6178c2509fa139427f8c37185a2ab41ca86fd236253427a0c2ed289a3e542d58f40ad0f04ecb40d67900e559962e08f9fa5ea51527a0cf951f3e43c42e692f51e8151e626a92f6a61f065c06d92db04214a662d590f09bff0aa499b4307860e37ca63bc08d2cc90c1e63b8e3d28d64a644568307254e47c46e68dff1bfa16c470d4dffa8d64a6445a883918da13046ff95e10b5643c46ef5299892a11d46fc4307807651ac45688b3116a47c440e887b111e486c41c8435264212ac6fe846d060e380c30b82e30c764c3c39b8dff1c0a4f9c2e692f51bbd455e20c875d0f310c1e23684ab18c2318c0518661091a0c4417184112a520f9414392991bfe16ac205947904220c1c09e9156a53314949879298a753126c9d494d098ef31dc7e5968126e238fab42c2e30e7a5a0e30b863aad0322cc90d88ad23e20b8ca9483e505460bdc9e986392cff179c91a567d915a223c21b85e71166486c17195292cf30a8c91ac04705da48d29e9c61525754c3e292872d27a5386e171873d252931e623681a30ac131de7e58e4308f24dc4456967d0002000c01d8dd905da513471896791c36187c2288dd905da513471885b126e222d441c88ab113222cc90d88ad254e11e463c8c770882110c30286650822356c192811d0a820844258849b07224c3c0a4567da6e222cc90d88ad111e207423c8047086e179c20882ed048209f415183252cfa0bdc6ec92bb289a185422d8e31259259e40cb808d1bd559f69908e3108da4b240cd8deb28aa4f9c71b567b81d21f2ab3cc86d296e143c28b8e371bd607b4a2453378bae4cdc30456778306032ab3ac475006222b445588af111e22648fa9259086e547ca4480710d960a2424d9520ace751ac73a567191f624aa350c08d0d4159be2f485ed0062246c23a954b115a22ac8f8888f10da226431d9259093a1c3ca8f966d8d3623dc478566b91ea59a649186fc8ebf00c49b888ad111e10dc21a86cb115e47d445588991166244423c95f52a3e522430286070be6050409c849b11da23cc439952d22e61f6c17f866d0ebe133ab33c0311236552c45688ab115e0aa4447889923ea10d421b951f29124dfc36591cb29a222f645e88fcac771f6c49141838176060aa74c021019a58ea0afc15f29d1060e0c18e98accb145ca5e5663a9fa1242b30c8950b3a18fa981c08d2605597e2f78ff481bf037c0135197a32e0ad2b2ec5ef2089596e073954784d2551a0c1c0bb030559660368494acaf0ccc19b86af0d7217e413f56558082053c06c810aaca7017443e440b88160704107418383063ab2b28c2bb05720dfa1e9c4130e6e0f4ab27c6170d3d53a61a094e887cb0b8c1f241839d06060c73a8e8d2c9b451423a94f0a9c7009c06c89089763053c06c813083072ec47344127824e060a878c1b71ab52ec67468475092a22cc5d882e321e14f3e01d8436a1e30bdc90d83e497633a3423a8495115622b48f892a7008601745d893cf2522443c22e846109163abc0428ea70c2e593431d869f0e5a3984120802705ae05fca9390f11d414f3e04281af1d1a11d424a88b5107222b440e804300d259349e785ab1d4e07b4730824129c6114430a82d7075a05daa71c08d1d1a11d424a88b5107222cc90d88ad23e2325c64d82470c7218ec43685ed0bd21c3c28f869b109a1044a9494e304160a1c1c882b4ac9b0b64120916d04f209f43179602a79f06bc6ad4bb19d1a11d424a88ab00ba4f3c948910f08c2122c3498eaf1d4e28d45d894bd0aee3124120931105ad4f3e23a8495008601740d782e3116a20e4459921b082254a415193cf041551ae8a2803d0bde))))) (q (q (q (ReplayFast.packedGroup 6 0x104440f82e304b200c44488ccd19a23dfc2d395270e7a235c46c93ef10fe20e425883d907aa356c10883e70376050419f886329ee488c8bf489190664fc486840f1903e00c423690d901e21f843f2881d111e37bc21a84ab1122104409d93e70422168497a8fd481e3207c86c846d01e222466d382e3036e3f2c17692c92b0e1a4c5ce4835836e01bc105800b106220749da40f1882200c409d8cfd1faa066c59992f5095610d48b380f09067433c67d8f80903f00c486d889120be0ab46878f85008a207c86985a708224fbc25588331fae036c0cb810b026620d2419c5a7036e43c44188833103a47d492394ae903f343c7c28045055a00c426081a32bc23f5c0db851d0822207c3f087e5103a37bc0ba8d338416033496d481f80e601c4099800d001646c440f93b49a1f0ab4018813b00e61f8403a884305b60cf412a800f01dd224601880471a1e3e14b1990d30b4e10449f784ab1a663f5c06d8197021604cc10888311066223c8fa94cb112134ce01890f1106220cc40e888f23ea4ed421b800b1a65343e09d93f121a611b42088cfd2c323f5a599c5cd084e2ccc27f8a8499fb06dc85e93e6950f2a1c8708e2519fa09647f74cfd950e38948708cfd1e9631b480a95d31f4a145c046806d05c61cf4a2d8fcb203933f667f8cfd0aca343c80a932109662254449859d228e0b8c39e85450a8e114428a851325ae18f42de85ed0bd24f92687cded2c42343c7d24ded80623fbc8a285ef05be0ab444a8847067a09726d3d6191e7931e6b3f8436950f389487082590916369c63c8faf03da14c4ae98f5b027633ec82c85c103364bd42cb84df09c62a1a63ccda721c2389463c8fa12ba63f4402380311f86014c6f68895112e21fc3f3807105460b8c208873d07b20cec9334ded9f86011c01884370bce0b8c208873d1bda1f8443d83d90676536a6f6c053006237b27d0ce2518f2434467d8f829b4f38948708da704b241726d3ce2521c2369c7d08895111a21fc28b808d00da0b8c208873d107e0f547dbc6152ab13e86018873d08220b8c21b85e70a2e011c046806d28b63f2c1768241246a42b414082a300a60cec03883d910f61f826d3ce2521c2369c8684f9f8c2e11fc41f4f6b8c2e11fc4364dedacf201c26f0c2ed0501369e12c8c6d1a1e369c7ad4259806245142f782df055a225c12c87e72815369e09d8da7112e1f9c03982ad20b9369e8a2905c9a1f05bca2a4d0d896212b48954cfb806204ec99084b327d5336e9909167264d31e6b109454916f1ef4213488185c61cf4a2d480d87ee1dfa2efc33b05c6104439e888086b712ec7f441d5830659dc0ea8da706b611e4850435b83aa33ec6d385df00620d6c4068f9f200a3fac30b9100901b20347f594f1228920362ef880d092a22b4447914524b2412482084b32a163d5cae98faa901b125429285df115a22bc8f8888f23ea451492c90490956185c63c8f57027657d481e435b83aa33ec6d385df008e336c1ad8fff200a185c4068ffd0b46124445688ab115e223ca5b869f23ea4c840048fa12bb63d1a406c047092a22b445591f1111e1a7c92c8fa1095622da1adc1d519f6369c66d80470bbe00c424a88ad115622bc1ad92a7111e47d492c84370956179c686880d1a1e378406d8197021604ccb404de19ed2549c7b54d0f8c2e343c63b95271f79343e848869f1f75343684b952721390d6e67d81d51b4e177c0188cdb008e22b445588af23e201d444791f524b210dc25585e72142185c45b835b1a1922de236819b0a56028445b85609a1b185cb198f6b0d3e3cea66dcd0d19b640147fe8495115a22ac4478c772642343a66dc5df092a00c4456888f086e179c850880d115600c466d95d3246a0a8caa5907f18ee3eda66dc03119b63d92686c4950b82177c456888f1a1a49622efcded1c2211e430b85df1c165704455869f1bc25704456888f23e24a9c7f695271c113fb68a28df7008e11b4295960d0336373c05094ef05b212acb07863a8bbf11e48278e090bbe185c8ba8fed1bed45d601e91018bde0ba491f504f88f216c424888ad1156223c63b93211bc2574c6e74fed911e17046368dcf1a1a53ba7cfc0312cba1f3484c4f4991e20a240a091749b4f33ec0ea8fcb1b4e11d48414da7892a22b4447914520891d263a187492ac5203640690929a1f3d1cae98fa09a1b12ac7cf4cfb83aa427a141c55909c21efa0eac2831b4e51ac0ea8ff4860f4c847a84283860e07546d3828312364dc47e59010850722b48f8888f05063f2c67d86171a1a32448044d0d8062343a67dccd51a190a0e01888ad111e10dc2f485ed0bce496445791f51166486c8f8806d1f96343430b8fed19f633e4171863b05da48d4397944d05463d240398071064e0c84257813f026e01441ef82829fdb00c4456888f1a1f10dc2f38cda9a1b00c4456888f086e17a42f69259115622648f88d0f1a1a40443af954b2912547c171863b093623c439792c09fd303749c64da783aa40ca699c071064b179cb3c41d583aa369ca358d2f060e07546d3803100da59f424a41d5860e0c940ea8d3328d63fa490790669fd322b47f485b11c374a9c8f88e1a9fd351ac8334a3588921a4c51a4f9791de462c4784d339a66483c8794d339166486c68b90748b031bac2c04d17855a55aa66cc48d062223a469980b883ab) (ReplayFast.packedGroup 6 0xeb48e88fd4841735d46bc85e90bda00dca8e87ef1bde1fc443f921b05ca12bc20883230822082c09e80ed07b21cbc193869b050e213415a41f181e23dfc0348da7011e07c485490d909164a4417b823f0622438a11fc0372a3a1fc4488921b0b3a0b9430b847f27aa19b4a5c9577064619ac19087170c0e562415a41f181e23dfc0d781f1026607ce01b951d0fde37bc208820a83e303c47bf8da703e207cc01b951d0fe216743f482e50112438c85490d91af235d430b847f270e3e7c0f685ed0bd23f5494093ad125107ce0d780372a3a1fa488e87f10b3a023c07390e321b2185c0f694b91faa1cb4a5090d11252170425581a50ab907c60d780f1006e54743f6915b0fd244743f8884705ca369c11f82a30a4235ec86c8d771af235d40f881ed03e63f54b28905d0bde4ffc88b825d001e08ec3668175295e4eb2290c2a3035e00dca8e87e9223a0b946bd90d91aee07c40f681f31faa5944067905d02e617bc1d69117046e4d4a11fc0f1006e54743f6915b0fe221fc1728da70a4235ec86c8d771f0607c40f980b3228a24a4355905d0956179c8a6833b06820dfc20883d1047e49e2290c1af006e54743f4911d215243640f68fd523c24bac28f85211aea35e433080372a3a1fbc6f787e911321fc490d82e512521aac25a85e90d3623dc4618411041604d4267832711e210fa7bfcda721c1146e30f851b107d3de6295818e9d4b1b5c2ff4e898eca53e42dd4e5da2a25472729c4791731338e67184949bdb0e5c1bf4da781e2369c6c090829b4f03c401b8da71bc354743f588ad2cb1338e45687eb19c5369e07890c31b0311d4a614d6ba102024a0eac4830d3d03c607880bd03a935a644693e89acb06740844d338916078c05c41d583aa3a625ccc6170cd52cce28b8a878966150251ac3410219075607880bd03a9235e37986ef0b312116171873d0c7d07560ea8e82906b067c08541d596662114025883501e207547568031092a22b445792a723ea01c45d282b1150e235c6998e8891af03c441a81d51d5a21140258495115e47d45d2803100e20ac454388d714692a1e7468495115a223c92c88af23ea22ac44c820129122a1c5cc4845908a2cce23a8e8c908b20d407881d51d5a125445691f1108a2ccc6b2861719223a826b2d2a71d4a34ce2d19524946b00c424a88ad111e22bc8fa88ab113201a410080532a96522422195f50562133469986171d4228d4ae54d33806210dc7528d0f91e245e4ae14b33908a1254456888f24b251ac46b848d0956223c40e8e891cda4c8428883111ca6443c9898219009206bc0ec810b29d2397246bc66100621254456888f086e22bc8fa88ab11320804029954b2912110cafa82b1099a23c447e87d511ad211624a884516663abc456888f11563a24745932118ee394c8b28e5c96671254456888f24b222bc8fa88ab113200c4100954b291257d45cc82b1150f0464465881911af570c750484591ae3a9a3afc0531665075641a80f11d5a2a1c036946b1cea00c424a88af23ea22b444784370bce22ac00d88d3003a211468781d505b21d7a687c2d9092a22b44479259095622cc48891f111a6173c3af8d0f1d163a4424581e30a4a185c2cd863b0eb61cb433685591ada0bdca554d0f892a22ac44c948909924864753475f91a619843af4b3380622ccc038475f80621254456888f086e326c64b8e8d1cc21d7c046966e950f59cc0368495116622ac4888a871a1e34cc17b85cf193a326475781d50c2e498c186830903b2065429595491d62510491682349a672a1c24a88ad111e496425588ab0b9e07540ec819524d602e2687ca87092a22b44479259095620741888d0e917b534445e88f09a1f12348879313035e076410c8d0f1cb23984024810b0a3a53a2687ce610a3a033c0bd824124f12e66a4495f5023223ba543c495115622645438ea69667522422195f502323e5a543d2190992522474648d98c3a54b246bc48b2489234e0ec9228906b20d46db4891820a0d2c36d855c90c71bb42854835817e03c2411c03b1cb10756730964f1d5d060ead5810c81e3060c0ea80f12ced207e09d833d25b903c6078908a8fcb10dc31ed15d0c7903c607890188bbf185c9e443d58826407a12cc72d0ab905460db820a82832e6487840f19c4a2a1c018881f04b203c40a8905b05c610440a090592a4e1cf48ee88d727de06dc43f84ab1f5e4b8c1ec41418822011426081a32c1a3ebc0a087e10fca20746f7882282a303c402280e71c4a2a1c40f80310bbe1f84953881d111e10d421b84ab0bda17a4b1983d52a4e35ac6b48d651ace20cc7e880db032e32c4085834102a23de2419d3b506ae0ec406a93aa87ab0b8c1ea4823836e34cc9da45df9c4a2a1c40f80f108220b8c02280312c66177c4118833026620d4a93873d27de235c46984ab10fe456c1ec84370676179ca708de0906b01146b58d671fa2036c0cb934f25924dac962845908b650448b14833882201bc02990a50b4e3604a93482388220b8c01881b723ba3f2c86a8617090648fc34f85e710b2488491a45df85c600c41ead0cf008a3f2c176824121ba185c2ef923f0bce0a020a0c411036e147441a8133021a042c19d80cd02ea208c88e887f105e0f646ad872d296103c67128a87103e096482e881f01e220cc0a087e1254e549c86841419066)) (q (ReplayFast.packedGroup 6 0x16c401d94c10966112ca4b4cbd866e0cd4a4e4ca3a826351406b8d15197a5214a358ca29a2b351468a946b1b45345606b8d31290a3452698c0d700b2521419b833528d20bdc18092771a61527e23a94c0a91b10444e7548585da50faa2dc45b0685516604d8ab4a87f0dbc1b68337066a0b3c16a862d062d2ce6542820516715066a0c83e4a8270cdc19a949e992b11442a249278072249a640d121115650b21b8c1af066a0ce463f8c81037e063c2988c9486a30db41b883350672061ca098350a82f505c3f4543b85ee49da6bec36f06da0d8c1b88d7c9f9f3f3c249541183365042a11c04102c207aa9d1c0cf274550462958350a81701dc0135403801252f29f7c2eb1b114fae36f86baa1bf435c2d390dea5ff4bfca444c7798ee22aa9f4c4150f314b1e24592c6a7cb117c2b0526b848a49aa452c8a5116114ee29d9682a58f14942e092510a4a11ac260835b2be21d3496348499092096a9e0c053123650ac9bf53b98e5a1efa448c39b1121483623085c109aa483296ed2dd0fd94ec629881ed28454eb624593caa75707b495246698a2e19a22a3c73d0a8d4c9e36d834e858f00d416353138b6a125a4ebc9cb04a2275a987c03901df0cf407752e3a53a4e1a2b3c56722894b768ad843aa5b7173c62952d78a9e1972960c74b21fd4a067f4961ea4f31304a14526b8bfa1b7c36e94e0841b16c410652678b66433a932c55d0ab214ac0d244bd897a03740855247809a4dfa922d4130319490e0d9948ca483145c2a2523f846e1f2a320c437086a179c2558640a44b11d42494297852e0a6c1bf406b84aa002c03580eea447378c32b52218d96487e25688d8a407498466151f98cca343428a883ea3c31b3c3a951df8c4e330a8e8c525033e5802692c0371a4a45d28e1c61f1a1946c6a688119117145e640c8146a2eb1ce49575155836e3b3a45cc8b9028d454639c854699cf1214673512b81b6445e0c88108a20306cca5750bdac8610da840c4870a3a0724a53504f8ac63a149fe9125051a472c8c593c49fdb564c08741eb867207aa7f5c50f22c53fa68fc94829f7b04649d34ded866637b27d2c5c725ed3e8626494e49f2f479c3b24f7fa77222b20adc19102b531162248c449ca7394c48888b326e112462d484909b4f17bc31c4d898e6e5a0a6becc7518e60dfa074c19f01d1339e026943e998b00dca1294f298bb53f49b8494588a214fa0c1c15d033e13040c180e882b7036c0ad49338c2e490a472c4d703be1662461c4ab2519219e37686ef0f8d217e01b884d81261fac41ac8ad29e514d629a818e90671c54960482b89561cd6a4284948e5f12fc8e146fb836e57da334c73510bd177e01b85590956477a2c0c6e70dd219a2075c2d71b1203aa2b3c47929e1044e00681128a470ab46be9372896f169caf1444585ee454a105c2f72ae9035e6d380d72115079e0ca92e681e312cc288922481d3173c260855c81af369c85481e70416080407880371efe54743f691f50fd20b9404480532252247ca6e806f05620aa42f685e901ae039c03688992a3e522424d8119028e203c40888f522e646bc30488ef0bbe12da06bcf7f01e20b940f3891f0bd217b401b951d0fda47d489482a929ba4b543f48da701d21114a8e87ed23ea014c03787e911321fc42ce80890c2e3e7ca5c954f122e14ec24e870f0dd2046429184170f9633349d680d7113d148e1978932888b03c4a6e803700a601bc44c8da701123e1c20b84af026e08f43ee88c711ee18242224521851608f2074c0e901e214847bf41cf82ba173c0cf855d046a56b408640e99efe03c401b951d03ce1fa444c80e90092082c0ae848d05ca369c188862d0df601b48548053039d146606c84da83cf079c6d38e2483b305742608834839f537422184ab0c064a3462e40e983ce369c0ec8e251f060c447bf80f10096091c10582010cc2369c05186fb075a01b4044943b006e54743f691f50fd2228488e87f110fe0b9448f94dd2482339c03785e9095e105c15882a9026e03a4076823d07a20f5c4a2882b11ca104c20386350e5e1d8c66285bf107a20fc29181cf0b01076618880f11efe0b94105848d1b4e34cc05c81af03b20c4a20bd67b00dd0c4e7c190d924063f52105c1e70415058e0248162847f11f434f420b81e2023c06541e7817e079a0f9d5192769079e6d381e7203107c620c821083d70ccc08741e783e203c401b8f7f2a3a1fbc6f787f1122216743f482e51b4e023c04481e702c207cc0d781b71faa42a46bd8d771af235d47c1847d0416438c30b93871f3e146c2f685e90a321a6c0f5420b80ba12348878313276107ce7bf81f103ce04cc0f980f083cf159407880372a3a1fbc6f787f11222486c2ce87e905ca369c044823f21c658fc44590a91af635dc6bc8d750c2e4e1c7cf851b2b961a7c2f685e90a3243447ea869b03ce4a147c181eb04160a8ca9441eb838206ec2bb85670cda0bec4018417027a08420f3c1af03ce07acb28820a847f03c402e8da7106608fc43e483381e2148601b951d0fda456c6d384370bde417211fc0372a3a1fb48ad8437035e00dca8e87e9223a35ec6bb820b05720aec8aa8fd506ae0eb4433420b9aea35e42f485ed0bce091c01b951d0fde451c3f6915b0fd244743f8887f05ca01a4a9184ab04163e0c8a6833b0822549c1e890d11066) (q (ReplayFast.packedGroup 6 0x3fd42d580091c024114878882f129a02ec77a44178012030470040098bc241bca5a94b11156448444c88a1001241d420b8ff50b5618d47d9808d0a3a06dc9eb857f1dea1d6c828951f047e3e7c301861520ee12348294635882e3fd40049075296222bc8fa88ad111e1fac31a8e75006210d42558d2920ce57847af937f009a035c77a4d29a54e1784a93906e882f002483a94b1115e47d44559121115a223c3f585e120de52d46948d2d040234bc77a804d23ee02ac0e581cd208a0be4026808b006210dc21a8ba5234217a41c8917f1006203c3ee8417028d34be05e8e750c6b00aca484009a96222b43f58009246e39d2004d4b1115e47d44559121115a223c95385e120de52d46948d2d006210dc21a84ab0d9634bc29b84ad1a32011483c8ff5096e18d434f94b71f660024aed5079808a178483780bd02ba4a3477a8d391f6534be01894b1115a223c21a84ab115644842f0906f20ce34bc7fa85cf25ea3ecc69c80bd1de934bea5888ad20ce00c44478435095610dc45a88390bc241bca5a8d291a5a16ac6978fb30a565784a148f5f20f204ec20a82109a5f1b2c45588a1115a207428e93b727ce1a7c0db95de99c300b420b45e1a08a34bc8338ce11cea52d482e94011c0202ec77a84951156414489094950a4a1784a5a894f294a41dc2e1862d0d324d5aa4ac489299641daa00c5e101ae01a482e8d2f20ce14946708e75296a521c06481a10b8a156c24a84ab127a22b2697c5e119c239d46978ff520ba52d40608e01017a3bd40269401259a02ac83b82f70c5a511c3018da320a1511e244868f0d121dbc34c5401a0ba448445594b09a5f34bc82e52d986020c8a697c5e120ea52d44384ce18bc241d4172905d296a3382695c0d70189178682e85e10fd622b4a584c5b9a6e4b622f0c5e118b600dc73a4c5b9a56178401494870142316c7fa80c1033a34ba62dcc5b20ce511c2f08029290e34ac0508c5b20ce065c7af94e520b934ae16c80951a5534be700802d1ebd316e2f08c5b006e34ae1788e7498b7178401b803b1cea51347af45e1a90e34bc695940120ce14940488e750bc202f40d080c10b8a387477a90451c02156c3a2874d09564b1462d9077259a1fdc49ec88f24b1178682e8ff5127a026c0cd81a31f663d7ca85949520f2545ca438d2f1a5612fc25c93630cba58bc2fe85e119855256a5a85b5082a54646f79494aa33083c10881b302763bd405d8e00aa171494a5a872d0aaa1d2c83c85b5082a4c4c45988b5114e20e43cc820f0eb606bc0d9859b09163bd249ec93d0e96542a49ec525290e24f2a85cff520f21054a4384271306316c34b8b3aa9fb01149bb54e3ac5e1952a00d401012239d2a00d4e31fea53a40608e01017a3bd482294011ebe53de022943d833a4ddaa00cfb3009a52d431382f1287a1fdc45692cd015641dc17b8489280236743f9543d819e0134045881d24fa0eb4a1e82d4a9d314c40ee8193031200549bb54e385e24174a718f5f29cb52d4a6054e3a90e01140508197288f3ecc822905d0b6252d4a718ef501763804a2388ad0925538e0d98d5b106220bc921c81d2242490aa6dd121226d532e4a79050a97b448445593708e93077491442838b86149497b876f09aa1d2414154b983da166aa00d4b50d224174afe90789c3714b4297846709121dbc348854d0cb21a143a3940090e316c4a168e1b115918d62ec86350e1a21c2a23c56520ba1fac91b8e7520a211d4a2380bd1fea50b423a85171156226445791f5111e4a9c2d8854100621d7c21b5447a0ba52c445588af23ea226444792a708f234a4696905100a65224a5c8ff5288e16c49bf8e751ebe574c7d9808d0a2e21b42a1854109361b2446c8031086d52e63f59237017a39d2a58c91b20a152ae02e96348bc70a642f1860ea94f06cc9fe549d8482538a590c7b9238d2c561c380ed067d179637485d72cd9048e09185e5162a0efc58b45e587920f0c59045878c46179224cd137286a12622c1c5870b0611a2a2fc46b0e9615329b3c19d019107c62d981f0a3ef0134ade5117806a21326d1d45f2be5364e0cf815d26cd33be02083330672056488b4cd786de0d8c1619352993f14c419a8339193d328e24492d086530cd46d18ca302360ca262dc62128c50ca66be8cd71a8a34ac1b8815d1aca3264156837102ba00c41008329066634c4a4e852329ba47dc3f887e909560034005804f108e4474086825528da067c0c88387101e316c6c98cef29ee0ebc9804cd79afa0d8c1b782bd19ae35146958449055a0ccc19e8bc49acb0ccc19c80451ac952766988092a92f0cdc199804904fd4d4e19b8333008e0bcc13c531fa6e250d49664d098c4211aca314ca3994632d405f83709947368ca098cbd05b2217c64c4c9f83ba063a035c00d00d532262d195ec86e3322406b837098ff0cdc19a935286e3328c6a28337066a0dc417b8d0918fe0c0493b8c9e9a13331465a4c83915a22ac3f5912122250dc66848d45287e0b641b88cb508f64c7c88980ad0fe21fac90d88ad0646081c24b43719a8a50fc16c8ca3190631fc23d8371082255f21b8cc7f03660dc2a42c079004d4a3e947910e9913322423a8d451a12104419b8627066a0b5c17b8d312af61252644cd451a12104419b8627066a0b5c17b8d311946322448cc919012934c616c8cbc9a2b) (ReplayFast.packedGroup 6 0x564a573c18b00ee0994b3a8b61073658c457b4ad396022c441e38ae695971b0c3648b7c926f479c1f4489195fa2bfc57d95a30cbf46a437b4265844656a203bc0770446481c07f86df2d0e556a081c393050e0ad203bc22d0206041421380770f6622dc2ae40778206109c03b85cd16c901de081810507361684448855d2cca5134ad5822d04ca4de4aae807728b5040e082839b0206586cad593790eaa1ed43d98b6516aa040c36d961b073656ac9bc87570e121ad43aa87b30f5e1ed4b2c878307ea0f6cb218b610cbe2b2c5bb86c3126d2b2e2b284db157d24de37b892323ce0fa45bd465f95722cc459685710eca250c8d1865f2b662c9c1368ad28207040c33ac22d084d05b63c8878716fd040e0b681610205098614386e7072656dc491887523ce45fc1d981c52b45040e1cd967516c2040c15e826104d20b3a081c3332cb20ddc916816d020604140c5923b07ea590c5b08b430cea59dc05082f10b3213bc3df8693126e032233ac39b020a48ec33a945a8d5b2da45658571170119d69bc83492b261ab433a4b4389fe13a43dd8b43169e2d2c56a8abd169a2d12a2dc0d70191465e592966f16d105b60c583332cb20ddc916923b0f060394b3a8b612ab6516c1cd816d00d20d2c36a86bd2ab6011c12395110142099403b967312fa26444bc82870dee0e4c8cb523b81fe069a0c5d65907ea2d84082923b08b6119c0c582232c36481c07f84270dbe556c954963f2d0f544491a567b80420b5a91dd67516c259ec07f923aad033b0c2598f24916f08c445b567d8dee46a41f4567bacea2d84b2c83f52b7648ee91d955aacf311bc32a53e588aa4f92b3bc45508b2166ab2cc39b2cb159d61cd83f32cb310846f686a72cb159ce1cd955d004e556c021816c81f30fd40fc40e5873603e4072566f878e2bd2b36c78516d549169228b7caccf39a474c8ea72a463a32b18d2b92c61599622b84630ab5537e36194deacbf2bc459183c716b159762bd814cacb305741a54b4d872604742bd91b6968f2d0c5a6853d168d593e32285f8ac871bbc1fb8dec830f061c0fa563f81fe06b27bcc1ad1ef20692922cafb078e2cb2072c34b0d5a03925b8cb25165a1e2c5984187a48a061a57bcb71164e0f1c57b4b6187360fc45aec22d08412afe55f8b6116ba15ec5b54b618ae215b45b04abf95822afc2b58accabcf1c848b78756abbf1cf42598b58aabb040caf342938526577a7afc29101663d7a1d2c3a52a220204aae51efa3de1652b1ac19b26ed52ce0459121107e02a428794b299cf06fc6735123a2464e5298bc037262e4e52b19c62705de046c12086590cb617dc2fa92030e424b1435d853308d11f4601887d124bd583e23d81b32c0302a489088ab2b7d57b60df9044abc711ec446915b2242226445793fd1d0a15b424955df851e009a391c7230ef1576e1488316a27f123489f55d38e96157212ec77107fe166a12bc62705a5001e12e800704ad56f63948cc2ab13597c8195587837e06cc7f0557b84a20022ab2c37306ca0af2090c1c90241558e0cb92c8aa5b11ec92195beaa534ff4a1a9224a3a313048e8552583be0794b28552380b253929fcd1870a194d766c984c1033e173cb2a84bd09b64fe288dd35d223634e2971d2e32a6541e60299078aa4312fcaf855198c4e3412887c2d70042063a18ac315221d45de143831922ed39d61488e74aa170ccc1cc837eaa0b09a4ac94c598f463fd2608cc17182215ec5d14c559dea315462c8c3aa9cb4e54a1a95c0a9af0ab400454cb8bde00229d2c1b727493bd63ad8ef48bc311ac2f041cf8982073aa62c21507f5317e2d88c5e9273121c49c54778b8a51da590c3a316414f8606d93e0962b1b3458a45218bba14825d8c05f176135fe1948d7e90d31b9443452bd89124af2a5fc5ed2a4152d63918468a3234644a414c8188ea32044a754b18a6207b47ba54778a4a51da827d1211132413a9a3c0590ede1224345868505ee180c9a354ad890a022c41f53a5a7ce16ac09d93a4a92b07bc1da92a4a9230c440f694aa9ad700dc6b55243915a490c4555487807e4ddaa15c02f055a01c2a00c2f10cb946d61f58391050e04dc8da53f5905207429ebc46d26cb06849645357855a535a96ec49528564e0a8fbd46921930bdc95d507988ea541283bc2f30cb141d634291bd1ab941be11b9202a0cf00c421a8437225e4fec25684b111b222a282ec50f297d11862308654a0a70eb408d50518482480a822c48727e93fd633c84010ef531ae63590ba9f670fe416a4ef598aa316477a4f5f87fe0c5a62cc78d18b13bd63c28c3898b31e4c62c4e7587fe58b2700c03725ba024a697d565015534b61f892ac8013002482e4d198a5606642ad45e18e964d9220bc74b219100262f0906f082e3fd4a628e750012380405d8ef5037e5704455912127fa414220bc0091c02346420b8fb30a56521c2e781950ab612ac2608f5f1a5a1fb48ad94ee9a5b173ca43852b032a156c2608f5f0182484473a4d199a3239d401b85e120de419cac780909a3300247008d19082e3ecc06d81610082419c2f0906f032e042c2558d298b461444a564d198bc241bc83385a30a223464a56463589b6142220bc6351fea002470084171cea178483794830fd2253405f8ef48c6b105c73a85e120de520c3f588ad2b81105e2f0906f082e)))) (q (q (ReplayFast.packedGroup 6 0x5472583c4ab160d4b7630b883ea5a30da41b281fca57307ac8a5846b097a4cf42b04b6785da09045b39234a527119422b802505a20fcc213842122760d9c2a68316a4fb2224140513b8e821d1c9624309a276001a121c24306125142922d5651f450b4e1788627091a0c44a2882d3003a009405c818516e148ee178846f0c4e1974023937922de046c1209235061a501414081970732485e36d834aa3570ab401787f4a32f033c28b84b326422234449911d1786451ca5147518e3a1d428c2c37306ca0b0a8bbc46d014145a61958119072a1b948afc28721d721cc49794749f4f03fcaad4ea387ea07f2341c28706360aca2c9c7210c8a193ca9f87c72c6614cc07186830312164c9884ad38dca2b4c744d17f1c03248c37f4ad385522b4c20d4d3988260b6c19145d98d8e1c342ec86a49a6311ecb004cb59126456c8a388af242e14fa641c511295931fe2d18511286531ce17293871202242c8908857226e0004a8e4bbd855a559a5c0c47b29e12dfe901865a96e7065ca7e4b718c4e11bc2344b6fa9a634e241bd27d106e4a0a5b5c12917612da64a688ce8947128ca9f4b67a63a0a025b1c48506021d743374b6185e22ef25aec2f128a12d6e179944c96ab4dc499b95f296a759fc9c34b518bce4c923fac04d23421fd489b471586022404485859d0e2a228c2b488b312720c8c3c79532969b122434892d08e270124a4e4553a3ce1c4c3ed861d0ec5099629e82050f0e09922a4c5530a912306361965d11821be25a5c3a3238d2d1e361849b0d352c961ff92f289a715ac38b8b2509a52d1658a918528d92d0e10483e30f1e051c3b291e7101d2cc62a885d4965f04640a54b2d84522cae04d81ac964f15ec1f7965d2b462c9646489469647043c02485fc874b1b54acb434d82fa02cc0fb411f84420e94a88825f04d6047a097c6d5073a0d32094c12f02512c4e08b820528d92c4608c8148961f1c8c8d9865a961711e4afe4b0988f611e47284b078bce3802582c617090e22a2580d1211a712bee3b790ea95f3089c61c4af789ee13c43e44acd959a14446b74ad986de0d8c1619656866f2bdc19b82d915b21a4a57bcd31066d2bd624585c503c64a4a575c855125e56da573c301090e34ba38ac4790c2e24044518581121615a48908301127244dc05683232aee0f8ca0185772b361c54a954ae58236035a571c05929b52b7e01d843a95af44849664337866e35dc19486330d252b4e44391a30dfd0cde5718adf06de0d8c19b8335058635146398d7706e202f465a804d08f62b9456b8ad295cb0ccc9344ae395be03041b88d7695bf31fc65a8d77193253cc19b83352876320a56ccc7f287d2b5ea6b8d7c95a750ec6974acd866a0ce428785172a1a33a212cc7f11c02167425582590c7d2b06018804d08f61254a3482cf2a9a22ac1438391224245dc054884b157b0fac08b917e956b1e4437f4941807642f245bc72b2589224692b916890eb1c9489c46ad81ae031a33ac2dd00110b3e23d92dc853719d4121829b059d19d6121955705a913b6231802684e300fc9094077873601dc1b98b5c84cb1c2c2b883ef1d1109862b883ef2b45062e4c08987132a262c4c886c3168905b64c680268223261401340e588ba558203bc0e5235601dcb2c8377066619d49168161019503960828b612c8659641fa818b00ee09941cd811127ee224455a80e5164e2b0c5b98b5316de2d8c2b88acb1689039655a8891031601dc132965907ea590c5b0810504c203945b88ad302da59b45b340e5820a062c03b8265156a0394130c6c10d962d5a072c10516c2590cb2c83db07ea062c03b826502222244b3a839b27ee22dc55a8ac101ca08b456b810509da1ab41308875159109860828271164609845ac427190ea26445968b7d0e22567429e894111b61cfc31982f5048209c4a0580ca90eb1bdc5a28923165e479cad146ad96fe2d6c5988b81159a2b9437286f7072614f41968711050e248c496887522fe239c2dd81b1076513b6082855d0d5a2afc2768ad9050e2af42b88b7f16b62cc437286f7072614f4196892322fe06ec0e28fa695b32b942b88ab095830e6c5a88b2516d21b2c5608ad784d20afa130cb5704c22b5a560cac116ce2b641308b6a95a72e043568b69168a2df255ac891031601dc132965907ea590c082855d0a0613bc2cc8abf168e43b245bcb05156a2c045898b1116162c2436585710f0e568c5a28943161e202c9e284ef160d22461cd811127ee062c03b82652cb20fd41ed96752c862d840828231116e109c3c187bb16f22b4c5828ab516262c3c58586cb11222b3cadb892323ce568c2bd84e9160d2b4e1cd93f716da0f6c5bc86c716ee2cac5638b7b04c22b7c448c26901025592130c711065a0982088c18b00ee0994b2c83f52cea590c5b08ae70bce224456988b70cae2de457c863725720442569c1052cbe1b2c2ae919715a614f45718ab315fe2bac2b88b4515ee2bea571c63704ae4252569cb2f17021ab45a28af716f922465b09675031601dc1328ad3020a597c44882e305c20c6457a88b70aba465c5a1853d15c602048af4b458f1659f25a1c2571d452bd65bc83c716552246573810516c2062c03b82652c86597c365965907ea0f6c5598b43248a224457a88b715f1224657e8aff0f0a15c44484b4395f21ee433a4af7a572) (q (ReplayFast.packedGroup 6 0x128e2518e591d4e12cc94185a31969128e9ba84372c463e4a091c1230c86191425184890d0914cea4d928289471bc400c85f50c86193c34684690e3a14b4a9f43158a5e54fa110c2210086011c062422184420064321864f0ca20c542348549197a152c2fa86d70946452c3768504862b1d1402180470bea19442468cbd0a660c543974533891a1d14299458385c2428a299c04308be11cc0238029002a179c18a953f095213243558e8d25fe36da18acc751af632746d58f7f26e109de61b8c2f0f1630ea091c1230443010c22441238ca232f432782210e361bbc13b85f50c86194436b8645024654fa110c71b0bea190c32786510dae08843bb876f197a1c7a110c043008e004c1109171249e0312110c79d0f421d2c321864f0032160c3778049008e1b5c3228315066a35b4af385932c6606b42c782210a150c5632886d72c51048e38d86ef0092011c00a831523661e04988874b0f4214d409143158092010c0238019062a1d2c3d0867d0d0219fcaf384690a66048e0d581228cfb21d433e8533035635b409148758d12123406243158e36004c38f8403062a031238fd46500321bbc3bd887528c1128e379871f09452b16b3d818c957f0b9457383010002397255cd12324210d762b591e722e6568c1ae94fa95630d941b380b325a20c5c2b286612a292abe11692b095471c843ab4a9f8da217e254ac9ed0f2627aa06fd41f0042057a02fc05f01bd21a609481308e0710b4513953f24f91b4e1ca91ad080d1a0e298848b2971101e36186fc87c3045c1f0917e86bf0e44b0e42698f5e2d2a10bc21716423122111c11928d9085e3688c470daa30643698c3d0d9e313435487010e06088c557835f184e0f146108b4f07e20eec21292ad176608045ea821704a22d12111c6d518321b3c62682690e022d3c111842686bf1b3c62686d507963062134c3cb184d085e08b811d155e13bc61f40ff8aaa03fa08fc2170166031a07fc7b12349030e6258c27071e047c60c8ab112562144061835f17f209a462683c1169e308407f95471f4e2f54123868315290d7e061811f1832309c1e68c4d04d3586c5a740c398962ac449787d7184e310c3cb838f04d22f540618bf9063a2a8c8868bb2818709a45ea8c43184e2abc1048c4b023e3064558892d0faa24ac428879706be428c4348c0918920b2461083c1189a192c061435f84d22f546218c27155e0824625811f18322ac449787d7125a1f5449588510f2e0e3c3e387c30c96030c20d83df07ba2a7a061c38f080e21a460482c918420cb45a7809b05ea091c0618ad30295030e1af8117056a2ecc03480b30426030a134cc43184e2abc1048c4b023e3064558892d0faa0e6455c826917f20e3c1e68aa3189a2ecc36d8117231a0d2a55cc11f18320e641a486e10a192ac66138c430f2e0e3c37f411f9896309c08f8c429557026c063411f8f2e0e3c51e83c907960ef45fc8b4f189a30841648721295230245d994eb124a24bc43287d7221a0c6c5ea8c490136192c17a82472a76039c08f8aaf162a30f4554c5570c012a8e1e68aa318992a9e23c966295470efc61094a9169d21a61c9831906362fe4613839727ee311c3608aa3234e109c1ed83f107ea08041168c2117662abc196811710d21a8a551c31b184e0e5c3c18aa708420dd45518077155d2a9e18d8c27044e2d3a551c6e507220fc41f983f5184230245d9832d050e2af47004aa18276533a54fcc21152b0b246044a8f8da22c82546c22704362afa33bc677101e51f2544c6d316952a0e9d780b88e4b25e44bf8251131919de374828d1579162eb38860887cf08b4896409f87ee1ea41f391e3084e086c93786970e4a19e433b809f24fd0f9e1fb87a9234e46ec8f18427045a086c9378423070246e454483f70f52469c8dd91e3084e08b410d926f1fea1dec04f877d08460e048dc83e70b16192434c46a3a33a1bf22c5c6a315720a2437486610b16308c6078aab180a23c419581171519162e330858b181a23c4360966a8b1719841958a830b152a361f5930a8b170a24374866115522a7c4af88f107d6482c47f858b10e604745534a8386560a243749475124623d455e88f118051a8e3748b85152a2f2c5e08bbf0d8a0cac1468671957a59a2326c03d0e690f9e1fb87a9234e46ec8f18427045a086c9378ff50ef61984211838123722ac454186a30efa49bc7fa877b013e1984558867105ae192432582890cc21594012920b0b16193454683e715451a8e3d4869887cf0f9c19686e9022e21cc47f88cb0c121a8c2678b1a951b0f9c19686e9151a045c439892f078a51d45be4a8d878a2a3a326c2890dd223c447f9539022e04745468aa0813f027c32682c4951b23c447a892328ea2a32541cad115c20f9c19686e915062b3c08b828d21d52ac65588ac51586464ca6c4ac591e223d44918ac52c3a2e9a562d47515912a263bd86731fea2ca45628add163a2dd454486e507ce0cb408b915f161949be39391811ada1dec93785310046482c32686989fff1d6c37385a1035e0fbc2b88205022e51f42cc887305523ffa1fdd1e907f50a76342829d0d15502e2f1860f085e009aa01c47b2486125a8a7c411229d24de49b88e090c71bcc43153c5a672035a99ed5a12a794c96310846b091a33c4962914b227d4c7623d91fca3f747ec9b952f3a3f6) (ReplayFast.packedGroup 6 0xdc423280250032069c34082d507721c0c83694c11ec51d7e8638465004a1d7c04d819b0346480c3c0c47508ca115c32e85e72c2a00ec7cd475f80324dda340c75f1ac5164e2c986808ebf366ca4f8cdc8d03148c3408ee9146e02ec22446818a46404c23a846508ba125445591212b22253c81d45938a46109c2088a228a47164c29180bd1e6d148e2918eb08b27148c75890c700b21a0406090e508ca164c8fb8e048b27431c872859321461c7e018954d0d1b0aa41588031170210d421b805908f6246cafd8da328d222ac45786e911e20bf4890889923ea1d7c47f928723c91a0606082472146390422494d7058226e22c9c08b0146428c22b84870b2601a48d592cd018a1fdc3fc91210ffe223c8fa889d11564dc46c790af1b16418c833936521ad164e24390a30a46164c4a791211156125471580c11d3d0ace55e884b0565148e29190e48cff003c12a4523a18e148c24094c28a4700dc00c80230cfe428c34090571e2a4dcc16e80bf0fe21fb470f884723ea53741568523285612ac099800d04aa0cec076810f1ef91a06851867f1e6e02fc06b86330d1a418c70285830d011bc62f396148d1b3cdc05f90a326620b746b58e2a8d03025448f94dd265e1fa43f586cb055222644568b548cff43942c180950fd622b479b93c526e235ac866467d81ae35ac78a4643896653b22c9ce930182387a2c7ca2714020ef4509454b8076465a276c03705c24bbc04944a382320e548d686f8893f0bbcb1e4003800639642f384a31d4213b4730849f0772046a276d053106d127e64e8c992a7e179c0018e5909463a849418893228e223489083b722de127c17b84ed1d4e12cc74c854b1d62172c26a93b129cd152e2d7915089db4a0c4499147096614442a085a31d31128e1db80031cb2179c25184ed0fee223c9e744ed832a32742fa85f71932452c08d916f07720bdc071818911a606bc72780af1d19128e64e85f50bee32648a583b7000639642f38e61019e414c24f86b50e8a128c446911d02e606bc2c784ec894739642358adf0956128a276d11d113248f428e8ea70b8a2bd42cc8e4f09923a1474644a38b9e156224fc5f50bee09049c091de876f0edc0018e591cd2179c396803b1d32127c750874b09463ac224fc4b309da112c29943b78006396473485f50bee179c74c83b7093e3a8425992830b6213b4449844b278d127e74c8e691cb200ec64e8c990f9a3a9c2e0848b229611ac2ac849f0abd0ede74c80031cb200ec2f383b689db530474c449f834a4ec434181ed093e45ec49d80231ef111f623e8059037e02a41add39b1ab50ce62ac81070abd000e64e8c990bce000c6db803106b639a474c84370f9a456c75388af0672483c750443b8bce000c21d8eb106b639a46db80311d32128e2da90bc887736dc01884a286b7000c6db80310bce0d6c21d8eb109471a4474c8eaf08f2585221dc0031b6e00c42f384370bee17d464e804909da3a840ae85e7000610ec255928d1cc2145c39c8893228e152a21dcdb7006210ec449914709450d6e2fb85f5193a0124276835b1d41128e750873909463a9c8b292411cc1152e2a185af1d3113b60ae84c1033e4ae21adc35b1d62000c6db80310bce3a642d790bc86b7000c6db8049193a32642f3835b1d4e152ca9f80dd03b213b4750454b86b63a9c0018db70e8203a42a58ea08b1f45ec08d454b8bce13b674c8499806258921adc5d3000636dc0188c9d193217d42fb85e706b654fc29787410eda4e0449a8e9924720ede21b8b811c9d000e64e8c990bee000c1ad833926c654fc7468ea10a5e0edc2e480bf1d32393c23a84990b5e3ac474184ed268e3abc29ad4bd129d13b623a8691092a3abc57188aa893302fc727805909da122475784991d0513b605f8e4f2afe385a1dbcc99193a000c19c8ea106b654fc74c8e8d0bce13b472784811cd205840248c9d193256fc2d888ad1156490ca94888f2242226473081af08664494742856301b64a9425582f70992180c0878163076e2ec4136889106fd13b6734852f0e123a342b28c9b192e122c7418e990b6211d4b0f88ad115622d44478899107210dc21980010882110c2648d5b035e04742cf8d0d0ee6181475740038bce3a9c2a58ea10b26000c255843322b622bc05f8e691d3211dca1640038b263a9c2a58ea10bea17dc05f8e8300ba05840348e691d323a342f387cd000a000c00085a70a2201240738c9d1936325c64c847d2c3e22b445588b5254e207444794b7113220e42198441088612c425684c9099a176c2c7826d04ce10446ad90f10a8608440d7857b1cc21cc406d8535113e13b401387d5095205248bd83911391163e59180db276a39822a5c5f50bee13042a5858e8b27393c75396670b263a842a580e88b273a640b080490bce168c74695292bc6072421988c31cc1163e7538c9d19324e4c235914b01d215647308e690b423a6474190f11bde22c4ae0454b9932327419c81610bee01242fa84c12572067c3a292c52a7e0374591903100ba599c7274339898211ac1ad959f2be1038e19c80e32a7d15261b3834b2a85128e28885a52a35124623b849084430a748c186848247088402480470bce048c74c90d126ea3e0a091c2210092011c01485e70c660ca425181230a921aac72c8eaf096611e439a44a38e5a128c2a4c6ab1d41))) (q (ReplayFast.packedGroup 6 0x118c22b80190046043c2ac81aa8447054c279843304461e4450e82290a03054c4c144f38866088c3c884298466089c4c542bf87e2469a126cff505a1088e0a98a25044e264210fc15308661d6c1118b75043e1e1451282318466109a10fc43304461d6c5ba8153144e08cc21982230eb62dd40a98a27045610cc111875b02a6289c10f839716ea0934118846308ae11742b085d509ca56642cf424d8866088c3ad8ae084631d6c219822317660cdc0a98a27043e1b841128b75072e10a2112c46508c60ddc1f888b6843f087c525822308661d6c5ba84f115c1087e5008153144e10cc111875b16ea0894279821e844b28041118a7d08661d6c5d98b75138e148c1128247049a10ac32489dc844b28041c486c50dfa249443282252a75087e0a98a270866088c3ad8b75073e0afc12384270402087c11889af170a25ca279c37306ce10a61198428844b054c51380ed132625cc1128426844710cc1118aab14f21e1c52f42238eb610cc231845700321174011822309e6140c27e84f712e613ac53191871496156452b85951402043c2b5811901da0e1c4778f8b119616cc8bc44f39476088e56e84330f0e088c52d8add09fa28c2111c4330f0e19e41d1875b08c6006422e80230446140c27e84f712d213ac8c38a41149e16544fc810f01da3e4c2bd89a5298a262a111c4330f0e19e411184f315122902279c67909e608ac4c3422388661e1c33c8a2f0d8e10cc280918709ce258c4fa8a2d01da088c45f873929a1088e40c82230402109a33cc75b02a610cc60783df89fa285a0a9c433080a054c3ad8789181e0f7c5a5438391e2198433c8673152a2b2414691ca82a70e0c219840502a628322f2c8f105120a1c5648b551529054e0a9838314fa10cc594840511e22a04534844909fe13942788ac900d225cc52b8a4b023217945718ace8bcb1b0c1c78289080e4664496841925a50e0e0a9838315ba29e21c1c15308660e0c1ef8c0c8707054c1c18a6307bf13f451d438382a62a045348a730dd2461c500832b070628ec27b8a4b0a461c1c27585030d52295c4b98c59023208244f6946d07be0a348934523940229b40128019138e09fcabd415388661e543c981530a462d3c6068ff50d521c1c61e452382a61e4c2798523155613f45aa8a3d09ce3fd435487090e4e140438389b9145628c44b18a2d140e28cc1c582890d920464375849b065a0f74a664523886610bc21686d115ba283c29141538f26261461384f3187e054c27e8a3c82a7119422e84e7163a054c611870909fa17948c48add0d1117963308a37137228ac5188a2d140e19cc364849b065a17945194c3f89fa28f461186a90e0d26163c98985184d30f661e8a5b15bb2a7c56e4c3d8bce26fc0128019230e09fcabd89f8984f10cc3ca9187079627e24c2c3cd1309283e8bd83c1141d2aae27e8a36930b1e4c27e89850f2613f400f845d017208a455589d0953f192454f4b21885e2c823c9c4330f26101400f845d132223c45948b4b184e0f0450887271fea02e461e89db04522aaa61ec465004a5712613c43316962ca43c98b1d07822842611c4032b9130862168c198dc2131a607cb4f1452289c3c38a1c97f32fe45114ad195a22c52606ca790f2a297a601cc031ac12d2e5a587930f1a2a02604c42f2c052a7e2178a9e980b297c3cb8a769807300c532878d14c1300e3cb878f14fd2fe653d878f14bd2f5636f85fe979710bc2fc4bc182160e925dfc97f13030ef44c04bb394ee29ec3c28a78974f1e2c53b48b1804a006436b88b0970b045c5a24b7d932626443c8898a963b16248c04a69885e2c7231bca690c6e29e25bacb7516fa29943c28a6296fb1e2c3c88a8096eb29f453f878714c12d56217861293af275c126824f13f52d3e5a78a810f1e298a5a7c7950f122992594cb2914fa1e5c5314b4b94fe1e2453e4addab022b72599c9f3079e273a594c7930f2a2982591c72111112c8651991c913712c76339860c96370d9c8ac4b158dde1c6c9624b0d8a7a262a571c08508912b8651c8a3b0f0a28f254aca9513c12b7e56f89da959f2b3c4e34adf94fa0f345124add885e009400c947f15a71b442fe4ad186c61abc8e34ac9959229ca567c9b70f262712564ca710f262882506ca1714721e4c51d499b94f629dc3c68a2291e329e453b8793144519f652f8a790f2229da291ca7b0f1229e2219c4331d62148c33e903680ff529403f467d8b06428c33e8523084e5232461cb33272e0814a50475f8ebe2694104899c913f016498b467d8cfa227a458c6db04fd19f6291903721ca22c4051852305b2428c2138411130619f420880950fd622b43f8921b0a460dc4219801f08ba35acae0832321820bdc05c81ed034a4b1c0d448b188663ac244fc4330a46031a219c43321c922464f98875878a2812219c433214520de41b83bf0782277241bc9cf078e289a3c0c781139e0f0c4f94781877e0ef44e5475f840a080c50e470393362834102895e8b27164c4e683cf1425164e1e183c513b910ce29190370b2610cc34c468192b608244df443380324ddc3af90c708ea12544558899115a223c29184270822119422b809b139e0b6c3408a270cba1e041e785e701ce27ccb0a8433230e1b7c903800100621b24512896109461102340c09b08ca00943968681032e480a340c4750a46) (q (ReplayFast.packedGroup 6 0x4960128019003e008c10481112aa6258a03bc23100ee04941fb87a107ce28dc19b8b150db21b3c286412580ee08c45178a3d146e1ecc219878b04d228e203bca3b044601dc3d48a3680ef28ec1118783046228bc51e870b00ee26e426e8a2d0ad6198c519865f14721afc37b892323ce1e1413695a313c6267c1ed81248cc7137451d82230cc628f45178a2d0ad628ec38582230f0628e43df839316aa2ad44f1892307da3e5a26eca3b147a1c2c1118783145e1374519866314721efc1c98b55156a278c49183ed23ce1d941308565117e267a331c7b91369137651d822309ba197e3dc8a3689bb28ec51e870b04461e0c5178a390d7e1bdc49191e70f0a09844f1899f2c82049610d8ab1084101de51d8a3d0e16088c3c18231145e0a8c1cf8a37066e1ee45908a390d7e137403b892323ce1e1413089e31cea267a03bd4eb103e27d44b1812500ed137651c86bf04461e0c516856b0cbe1c2c11187830f0a09b4a8a89e3133e19847af4231846228da136c3ef0af6568a118c4dd137208c451c839304da1e0c3de87b10f4e174c50b8a3b147a0f8c35f86f9124624ac49288f523ce237c46d871728e2198c4c28a308cc71984241870b14721afc3c189b912a61d8c51985d70cce54dc33186930c661cfc2f995cb18fe216480c957521151d8e330842f0c1909b626e82311472088c51d8b1d04da0efe325869884db26e45188025003209f413689d084631edc1188a17044628ec3768337085e10b436786bb0e42281c34c864b077e274226ec4dd14721edc8ec82231475137626e822314762c745188aeb0d82088c51d843305462c8419b838f0f1a1bf451e892328de2c5447a89e30db60a344fa91cb079219844e8864b0d2913761518b21085a1e0c3de87b10f4e171c50b8a3b147a0e3c35f870b07c61be449191e70e2e1d8c3c2866113c63d7c4cf857b145a13a426e84db12c628ac08a820307960f348cd89f52cb627424c2c3cd079627444fa864913092c7619b87b10dae10cc58a8a3d0f1a2bae1188a1695c310bcb274ad386661b6c35d4acf87922732564c0d72d012aae55182d4952b53ac37c86c313ed28561f183dd14292a261c788c08aaf041c2ab4a77980a288a52fc2e32065296e2a59020948f286c2b58a28932f265c4e44a0f803210b401191c1098d28361b58377084127f65d38a5e93b31b3c58a4101820227624fcc7b3084d276636c855693af1b6458a4557885a155c26349cba2e623ba4dac42f135618324cbc9b50ae2265a4dec9ff168a25c215bc39305122bac15b49b58aca15ac45f89bc936715942b8856b135e22fc52b498584e6261233cc0d71e0d07ee36281fa8b1f19e42c749ab88ca006400f845d00460a74a058684930b10bc5ea495f885e10b419993ea919325844f98a251436232450c4891939e0f2c4e546798cf222423e0c6ed0dde1f02499ca7714a625bc4fe88c9148d1a7608c880f103245cc49784cf0d3a207a478c3692a25232607684a283f70e240fd94ea917f10b409684da916f118c22e81dd0b3521d653f856b14c1207e1ca86f88f270e541c68a248f23088c3c18a1d143214f41ae88e10b75181e3038d0722fd1e261fc811a8f0b199ca3d47078782257a36ac153085a04b426d85c72c95054e0a98223144d087e111821f150118de31b89d88da315b452c46c784461e0c5298a7714f626ac35f95b70e160fbc2bd8f97124519e61e583c113e1149e2178ad28a37149c28d422587ee08921aec78706b90d36109834c8ce70e4cad742eb88de5752019c03305d5179601b843684c31e1c1304407872a101a10ac2152c551626022933a84d31b3c13442238e5a088a225c44b27f51616240934680d7000403545518c2e52fa291c4591c35146e35a920c8a0311e498942eb85d624ca212c4830a350f7e017881e84db093c004422384da088c213436193ae27044da82531365085e111826d0746087c10b836114f5085e1368223043e10cc23184570032117401183df0676109453282170a0613dc4ba84eb0ab2293408780ed0b2a14f47a685ad1f1510961d191ea87bf09b41d183df043e461c50143df84da088c1b0c3f7084909b60a9836107be2874368826d08c6115c50b84f70ab21b1a1efc36102a60f7a1b0c15304da27cc10f8a2906c2460443a438383923ea21b0c153086628943c88a1d04da27cc1c4832b043e28a42b285850b12286c4ce8875023a054c51286e5086623c410f8a29085e10b4393917b07fa3fd43308673152a2b241f5828d107a0d8447d88c9239623bc50f86dd143109b60a99187144a10cc3c88a1d1306054c5128433043e28a42808a19141a139450d826d0d521b7c6118a1f133a047427f8961072a101c8db89230aca23d41c1877884db2834216842f22f6281419686ef06664b1438484e5143623c451286e514d2112456484ff00d225841ca826d143e175c2038b47124909b61ca962f048e09b456785e529be0ad2280c42d020e154460c422382a6118c22b82230a46140450e86d10cf2157c8c386c68cf3088c8c381530446148c2808a1d0da227cc33c86c68da3140c50b46c793e6006401189610d8e2864087853d01da3e32363c4f7142d19e60a98523043e28a40ca8d6d10e9140611485010a47088c10f852306da0fdc1f88225142a1b541e28a028a47088c1d1842289e7) (ReplayFast.packedGroup 6 0x166c07f810108661b3c60186d9085a1bdc284418b81fe040403b8465004a00644c787b30f5a2b8c10a8449010608d40c586a90db21b5c36d856f0a1222fc45b8cc2831701dc224808300ee03fc4c7821515461eb43d98101046a0ccc45f84df0aca062a199c0ff131e1eb4284898f00ee2b843d68783085a131c073844900d208ae4ab89911312199c4c6421595c61eb419b80250032192c3a38645227609f422486f306d656ac0418a0f0a1103fe10a896301fd085611582150136155411480ff066625246cb8d0b1af635649408c9c81ff08ac03b84fd042a13c427f81010032008c2198381242e042c11480ff084e266a1c0c433045601dc27e821502020e5c458421580ee08ac10a898f004613fc00c84f102161b6c0128ae115c609f41a74215842a1ec43da8a23042a08ac36d8555045211940128aab066644ec68584111a91085611586db0aae1554114807709fe040423180250032007c22e8023086622242ea87550e4213f4272859f042a266c4e0864508922b8c034827d07120d3cad580e706ce0e04a058c4f0d9a285432f8971142229545388b11065a046433b465f8f1a197c53746cd944a258450d83c982321b4a1c4c9c9138a1e344db433f8aaa2cb2115c077089201dc04280690f3e13fc08084fd09e2139419f87b504550cfe19f89f3140627dc4ff878d0d8610cc3d88932867f0eac0118019021e0cac19f8923124a24b443287d507120f24076897512e225843c684330f6225ba1e4ca4d12ca28644dd8a3f13821b9c1f18793023210cc8bf87b1051226d452243898aaa0e244b8895b2a7609444cf896a87131e4c5888a1b165a0f244ea433f804600640878555085e26c436689810f2603b41c4881110ca0cfc1238b2d2c4e0d824c0c97512e226044b049b194922704a754389936228944b08a1b07122c424d8caa513622c444ba898112e126c652c8a5513031e34a75479f8f3e26c4390897f1302260a4d8c9b1066e263a4e0ca4d14921e3450c49b1936226e6224807693631f943cf80770032008c041808502120eac4cc899f8dae10bc01280190bf217f4328935893330064012898584fe1c924b1c7b1131d22c61df899a8e4b1c9400440b388ae006405084630046062423280250166031a3f2c6ed0d9e4b123cfc2330f6a109a3c0c781140a2b3c4f8479d885e3a9238dc0190b17026c2b7412d885a142411a812d18de136a080c465004a04043cf946f077e0b42080c0230dde1c6c1f380770892020c00c8ae30f3a257c4eb810f258a22c4080872d00120d8416c896301ae1f94a6591450b16290c4b589fb111a180c07688991eee158c761496382021bbc38d83e7258a22c43ce800906c2008c00c89d7021e1d1c3a684330e4a026c59681ad044e29da3f2c36105b2035c8708f3310be1c9404d8eac8b17002401e94cb0fca290c53589c112d6299c30b85db080e0a242c5495f803235146bb83290c6651acb2b80088f3b1b3c3ce8ad08cef0a2489343e187c2203a1c3c96113e627845108a1d133a0cac1c3867692a725cc1e5895c929344ec356491d804a00649ac4891923a224450083c913b922461e68890923b2ccc5134863977e218a46fc9df13ba27544cc8b2713a52306012846524c1221e1bb836d227508961b682248777302401280190775218e5128a19143628a44ce888511811f5e4dd8a19063627923d1c46300460b240c647a18dae2b823b2d0bb21fa43ec84c8f2b1d4e0b943b1c3010e4f00dc9b746fd86c2002237bc4db06d20dd421146d18b36136a32fc6c1071e1e3437e8a590cbe25d2333c6c10945198e53b87c70865197e49681190faa05222c9c9fd14f514162828a650da226c2282c505134a15ac4d145058ae215ec527441b94ca25d420d89b089bb2a0452b857b135d106e1ca947c87cf10bc2168ad2877709e4215424d8f520cdc080809f08ca00941188727049908c604f8592824b1bbc4af87272c5e09cc4e64111a7fe4574913410581361ab2080c6d7162901de1188a2f00ee285c51b8105024a28e43cb838f086604043cf8a3b0222221c8d18ab48223009400c801f00460f048868a07133e1c9c1dd811084db1c9c1dd40b381660b42080ca17145e049451c87970866009400c801f00461f0c0808207041204444cf89632c3652a44fa83bd140d040651e83e3145e28e43cb838f066e106c44391a304ea28ac08083e6824b285c1ed8a3d0f1e0f8c21987ad147609b41e683cb129227444fa87d72a0a04944dc838b08350f6e19b84dc820b28dc19b807704620f6c08284dd8f4627640a94105846201dc51b83db142e28bc51c879708661e7c51d84dd0a0a0f2c08289f48a0b28e451d8a17071e28bc3cb8a2b0a7a09d449688e70cbe081c4cf86d50a09197e517842d0b761594a7f44dd8a1a285c5178a390f2e10cc3cf8a3b085e10b41e583c113ea281c370917a87b7285c5178a3d0f1e10cc1ed87c3145e28f41ed8a39071e1e3c19b8463085a11741f38101145609d4491917309ba586c4fa83bd140e52a42cd899f123a597451644dd804a006400f8023022104060128019003e008c080811087cf10bc0128019085a007c011850d0db2218c35d8721140e0ef44fa855702210f6e3c784330f5a28ec1e683cb078227444fa8a072a0a26e418d82c913c509b638b82610aca15ac4cf88bf1459)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10cc20f93f7259e255c08b818682db089c22b823308ca196c32e87a9151e2df42194105803e02cc2328457020a0bc432d865d0f5247ac1118397049a2802082c01f020a1ea42134105803e0fdc059846508c6115c00c80230caa398c082855902da2abc087416d8bce1aac7508e59096606b44c341058f56109a00fc0b308ca115c10f810504661ef403b84ff15c61734272822b0caa196c2f3825d018e007c1f9818b0d563a847348e991a2a396200fc21f0f7608cc00f845d01720fd40c58e63165a05b212ec46508ae44ca115c1050166087c3dd807701ae2b8c3de84e50b8e08cc4e18a7910121b1a0c5c0190046398c087416d932225e44ab899512fe25f44c483ed22d1041603b810501061122082c0b3020a05b20c3c99112ae261c165897e82db1124059846308ae15640b6825d0316089410f87bf15c60cdc232845d232a283421092c506d20d9c39582690666061c05d822b0f4618ac3498649133108ae231842d08ba0fec1154187804a00640c38984866702cc23284570032028435681870cb909a6231842d08ba069c0be822a84bb118c00c842d08ba008c087810b072e5314210859b06ea18d20c5c16d03160e5c231842d08ba10841ba83f50457166c31a418b8166087c23184570ab205b43df8ae30dc6061c05d818b24d210aa0fdc36924a9062e05986e30d4e0cdc3249292830f02cc35681ad0c92264c4bf83cf12f505b6059821f020a1c0405983a3044a1082082c405044e261c21492cf12ae26541328992820303b40fd40ff92ee262c10289568167009400c810101fe05b4059843318062fe48ec8add230e0efc13f86fc816705b405980ff020201dc082866310ce11240c3818b0c661d2c3a0913b07ce0ca46b3878109ee508c04d8ccf265a323a0c5c0ff020205b4082866300ee112436780b303162f2c27580850032009413e809b01ae1ab4231845d0b2a26ac10985050ec9062e07f810102da0414331818700ee112404280b308ca0094ac982d50f3a1c6a0c3c3350e421f92082c077089201dc07f80b3030e04042328463004a11740c5859b042652a408282d4831701dc07f80b3030e020c03487a10f5a2b8c080842d0456062c26d88bf09be04541b482690402097438d86db0696039c1c08333132d0e065308a410da625a2199c33307260e0435186d30d82290a1c0c9750ae22562199ca7f0ae226b212ec02500320972134c0770f422b8c059802500321ab404d825c831701dc0418ae302da02cc07f818b0a1108ae03b80ff030e1eb403b80830f422b8c0b680b301fe10b40c5850909b60da406b807715c602cc01280190456097613e95ab0df908ae16c809b21b23a9c01b8d81109a3c320c5c42f00321b642ab8aa922c21c842c58780830f2b8c19b8463004a006422e874b2276192c322844906d6494413e80832b560e9c1b084ab1a46349c6948d1e82db05b4059822700ee02141cf945b084e221c210416d8166089c2138a0d02da221c199913a82db02cc1138a0d085e1ab404d816d030e1b5c2ff963711820f9a0c3c025003209f4004416d848e1e74ad6836081cb21d452a40b3931e09a405987ad0d3102ce0c580ff02020e04134818b01fe040403b84630032008c3c18389089201a404180d701661b6c1f38ae10e421d0c0c680e501ce042c26f822a81cb118c216845d1842485c284836923d21b42059c389066e03fc21780b32cca1d0c39740b38046006403b8083021210b43d9818b01fe0404231845d01660dd40b680e507fe0fe412e84db0a0a18045df8b391339039605983730202008c00c8269003e502c072869282db118c01183b5031902ce03b808301fe040457187b30756008c00c810904d2035c19b842f0f06062c2318025003e11742c984df133e09fc20d85650b36135c0fa962d030e02cc150860d0cc21024ac4816c881326544c88409110a46a454a44098ece10241f689e08167062c16480b28837009400c827f00ee040407f84df0106008c084826901ae01a40c58463117e06242cf8991110a2a54491892d23ce1f5420d83e90c02501438146019f52296c7a7459f88c6008c0c4859f1f52562477181c9134d167e4c585a70b5643422c9c077010603fc080826901ae01a43d9878315c6062c231845d0b2a008c2c981f7031a1c8430085088b27008c00c810908c606242c986bd0d521b64464881b177d164e2168aa3098e218a1c4c0ff04d2062c080846308ba49441bb837d0de6035c0fe85051b3d09a603b80250032263c19b8ae30c96191413e826922760dacad5872484d309a40c580ff02020e062198427180509a64c7864b066e1eb43f28269230e1c843c0433386c610820c5c077031608560608448831703fc03b818b2cca13dc0c589b900ee0ccc03b810101fe0854219874b010a599436c80250032008c9c7838106d6267c90b827f0ade1bf210ac21518050e062328457085e11746b892c50e8610cc34c8592866702144af42158f06164c19b869908ca115c217845d1ae20dac1bb8422831703fc0808077031610cc10a822d0a06300a10ac077089203fc03b81010316085419982350866009400c808504d2164c57083bf04fa56b437e43338866118c22e802304362fe46018337238e1f94275844906d20d943908595017e06340ff421581fe04040c5843308c611743678c030436) (ReplayFast.packedGroup 6 0x2cc0a98783022e062c101814b103224bc10b8a4914fa29fc5938a54842f02cc00f81530f0656d40818a4a831702cc00f81530f06286450d8a27164e28a20c3c0b3003e26741e689ae82db02cc00f81530f0625944b8896112ea259c5448958825b00c416741259156246a082c0310e6903fe00f80b30b1d0396059801f02a61e0c21780e50a4e17f403b86bd0dba1b7c07f87c909fe13942248069126503fe072842f0bfa1b7c21580b3003e192444840e58166007c0a9842d01ca01dc0828125066e03fc22485c701060e9c3e1876f0eda54fc3494125820a01dc059801f02a6039423184572552006401187c90ba613fc571812504e6043c595898e824b119422b865b077503fe08280770166007c0a980e508c6115c95485e7004a0064571844900d2020c07f812d042a026c05d83bb04f217dc56f883702da039c2c481f7024a1f0c0c390ed20564364795952d1fc10496059801f085e10b48bd8125140a0f3450941878166007c0a987830f4e139446f84dd079a1afc50d84a312c105b6059801f02a6118c22b92a9004a0064216935906d2136c28485a102da00ec85e90d121b24fc480c416d9eee3e4c7618f5108fa3db2096c5e70d56000c07f80770892020c03480b3003e054c08280e5048e1e0c216869318121ab4100822904261f0c284921d14d2136c1c38115154a04b454a89bd149104b6059892d0faa052c4a940ff80ee11240418069020a039407f84e5025a02cc00f81530f06261c56589891322255c25984a2825b02cc00f815301ca01dc0828449010603fc2d080230032042c23184572552179c6f18fc51d2a250472b40ff8166007c0a9846308ae4aa42f387c3030e04b4080816d0d5603fa0b6c45700323f1207fc0ff1ccd041603b80e5004a0064011850315c6041454f8279178202cc231801f020a0f6c0a9870100ee2f2c3488ae3153e13f4275845d0b2a1124281870501ca115c954891d02da067405d858903ee14140c5821721b240ac8768f2b1902426210bd0b120163f1c786952d214d062e86e90ef1e5e40bca968fe282db179c355843a820b01dc27e85030166007c0a987050e022f2c072846308ae4aa4232842f003210b401187c50cb645ec9fb82f3021e263c27981ad0426063a072c42f22c21b74059801f02a6009400c842d00ee13e4571844909e213dc03487c30f9229a48bd864904f203940828125079a2812082c0b3003e20da081c0b3003e054c3c186bf103e1be41c7896081cb02cc00f81530f06289c5318973138e29cc50989dd04120a241ee831d109d007e059842f004a006400f81050206088c0b687b90f5201dc57184f901ca1b748b085fd0892089426f864904f20e5cac5818b0841039610b802502da040c111807715c6006400f80e52b1609fc08284630f52117426f8595095642ec86c800908ea193210bc02500ee2b8c00c801f01ca562c13f84ab1252089c0048361013639a410f8e9881cb040c111816d0f7201dc2248069003e137c08284f90f521e0c059846308ae157c10b80e50d7e08ac10f90d127e2169c52784a312d1087e081822302da1ea408287b900ee007c26f80e50d7e112403484f90f0612ac23b85ab043d08ae081822302da1ea408287b900ee007c26f84f90892118c05984570abe062c8118103044605b43d481050f7201dc00f84df042e13e4224818b2032040c111816d0f5204143dc8077003e137c07286bf089201a427c8783095611dc2d1821f8e6a293c4b4803b0945085e0828103044605b43dc87a9003e01dc27c844909be118c05984570abe062c22e8595043e085c815421f8206088c0b68077020a118c3d4845d003e137c2ca90ec842f04142318103044605b43d4845d00ee007c26f859521b2040c111816d0f7201dc2248069003e137c27c8783020a34542d88a61149e25a435f84a2831701a43c18201043614144c4899112ae0e5434e8b2e82db040c1118105003e02cc232845700ee05b43df83f7131e562c10f8655031600640128281042e0214160421f803e12ac4c78929044e02cc21786dd043e026c11583b70bf908ae00f842f22c1087e2328457085e196c8b0418b844e006404d8fa30add05b627b801e8207007c059810314fa041e27b8076820702cc00f807702da2b8c27c89c712e60e4c081810714da0d7c49687d509f225cc23284570892137c0348a5702322cbc0a4820101ce264c6108b2b0cba085a083cae3085e009400c842d22c2192436e85fd098e09e40838992820702cc082801f08c6115c2af958b140251d400f84bf0dea01dc26f80b308c6041422b855f2b1628040b6842f085a040c5ba917b0461040e0598a57125a239c3ea892b10a2248c8f3892f003e118c08284570abe562c50086c50656089c29b8a6300ee05b427c897315c6271c1c984ab08ba10cc3d48a810b2a26cc7ff93ed07d216dc2dd89af142611d43268aa1069a040c4f6416d816629e2082c01f09e201da080c50918de22fa00fc16d020a007c1fb80b308c6115c8dc8427256210843c187ab03160e5c1cf8559042e2cac10f8247130e26444ab810112fd087e2158724842f58dc21586fc830f264c586898682db089c0598233003e05b45be84330f52263a0b6c22704661e9410b8992820b007c8dc845708ca02cc00f810502da027c32a8227045a08cc10084050cfa)) (q (ReplayFast.packedGroup 6 0x4ac756811f1d4104ae01b86ab01221fa436580890166007c0a9846308ae040403b8af72552119407286550256369488290fb21e6368490f93c882571b2c059801f02a6118c22b810100ee2bdc95485e9025636546c893a914a504ae0598101023f1cf453c41078166007c0a9810100ee2bdc5258a1907822822081c0b3003e054c080802300323fb43e441018202041c08f8987003e040c08f812b02da02cc080807709d6264c0a2898882db08244c141458256047c08080b3003e054c03b844900d213ac08187b707b605145148a470f2105161c68b2f101e0d744ca412b8166007c0a981010f6e262c08fc0b308ca118c00f810107b60cdc376815300ee1c04962872b0f6e117427585950892115c2ac87830256047c0a28a6514c6293c59389a4823f02cc00f8153085e04041ed87b70206118c22b855900ee112422e84eb0b2a119419b86ed0e024b14395812b023e05f430782850c2614140b681150f0629344dd8a19147e1f5c4f286e7071604646a085fa828b02cc00f8153085e04041ed87b70206118c22b855900ee112422e84eb0b2a119419b86ed0e024b14395812b023e05f430686610c2614140b6870900d204543c181450ec228a454089c913de14f418d9090828b250c4a3881311ce051425985ba82fb26a45398a75148a099452e411f82da047a095c213025505b6059846508c6007c08083db066e1bb40a980770e024b1439587b708ba13ac2ca844908ae156408182010ebe04ae0be81f7017606a208fc0b3003e054c08087b708c60f6c22e807709d6165422b85590256047c81190ed04261412095c0b308ca118c00f810107b60cdc376815300ee1c04962872b0f6e11742758595089201a408a878314ca28745208a63149e26fc5939501134a0d344f4411f803e02cc08f8a190a7a289a08fc33702021bb4059801f02a601dc38092c50e1213ac08183db071a047c29e84b31502295c4d981191685047e081838d066e040437680b3003e054c03b8701258a1c243db846307b611742758595149a292c51f81190ad6134c5a190d9087a53b208acae300ed040e059801f02a604043db83db08c6115c22e80770a0613ac27b897312d225d42ca89672552259429e856b21d90406059801f02a610bc216807715c611240348083023e1f0c5348101022a040c4b2896107962574370917b0e0d040e03b8ae3089201a4041811f003e02cc0a987c314d2040408a80e50f2604ac5128a1f143226dc510810309be248c4958a1b11ea2144a9b9481087a193412789cf29ba260c04d8e98825701dc571844900d2020c08f801f0166054c3e18a69020204543c1812b04121a045308a5d0d7e104415b412b803e1e4c0808077089201a407280b302561b5426f89a11486292408b86c10d4504ae00f879300ee112403480830202045405981530f8605b4081812b125a293c3ea8b2e82db007c3c98077089201a407289c514d629545388119165e0a244078815102e23d4428831d2a6e5204a6e843d0c9a406410a8e988257040c49683c10faa2cbca3e8a0b131209b44d1411580ee039400f80b3144e292c53189c714fa25cc53684df04120e2c3608a5702321a8a080c01f0166054c3e180770892020c03480e509561424080812b144e298c4e38a7d12e629b44d7820706be0e2c08a892c825701dc2248083003e02cc0a987c309560404284846308ae4aa4034878302561e4c3af8115125a56d451289c514c226b4538853d28fa1ba41448d9107c1045647387d50166007c0a98783085a052c0a28115022e12cc26d89a50aca16ea095c0770892020c00f80b302a61f0c255810108c6115c954896112d2256429e8207079a42cc86890231ad60854750411f80ee1124041806915c60394059801f02a61e0c21787a709e2174c272811f12ca25c44b0897312ea25ac4b3895b0d921b941c7810307c6248c47a91e70e2e51c4330860d12da54dc15b84cd0822181a08fc0770166007c0a985cd09ca13c43d385a10892020c03487830f26047c4aa8a27149629f452b8a810dca085c361849b0232128c1f191b7124612cc2b9857921a236442a99432823f01dc059801f02a6173427284f1089201a40728783023e28645218a49147e1b041e684a313a6039c5968986823f007c3c9807715c6112403480830166054c3d384f109ca17340b681af0b4203943c1846508ae009400c8187144a29ac53f8a551322047c58880e709662cb432e827d01ae532c09590b4823f1c2c1f1842f101e479ca3883cd0cc2276c306809b14e2047c3c289ea830f01dc27284f10892020c034801f042e248c8b9818b14361b3424d811909a2039c25980ed030e260a0c5c0770892020c27882171246479c03480b3003e054c3d384e50b9a05b43c1842f031629644c483e30e1651c41e6866113aa183404d8a51023e1e144f3418b80ee112404184f1042e24941e588db124645cc8f386c90166007c0a985cd0f4e168403487830936046425188ef09a2039c2598187132a25441f1870b28e215cc39f8aa721a1061e03b8ae3089201a404180b3003e054c3d384f109ca17340b681af0ba6171c2d080e508ca115c0128019165a197413e80d725a204ac1a389fa825704aca65952921a505b6059801f02a61e0c0b6818b134226b44d181870d86128c46f897701ce2cb20c5c01f0f26) (q (ReplayFast.packedGroup 6 0x22ac89095cc83a311ec33084951156448489282f7258611ec24a88ab22424ff444c8e85023a158c374912505f20fac456888f23e24a9c52f816f07261cf4648863f08a2186430d91cb11ee23f441681d10b46132c29f86cb0d36451467943939fee4c8432683bb1ea50d7e00c803f04463b74772847514be1cf4a3584951db622b48f8888f0c7e4c842f38eb5048248d406d9484866b088c19a83bf06be33e48088389201d0d7e11183bf0116335448d88ab072644840cb93fd129e0d7c0d78fea877f33547738ee5092a0e0694e96848607008c1818380860f4f0c07a4303803211bc9c29023060622b44478b73060d0eee25583b782c216221d1c2231dc50e06011822307020cd48068b7307264dc481a4393915a22ac4479121129e4c847aa433599aa0cd4804438199aa088c7708495115a223c9908b731d69008e0119000829f18841d140238702088c1c983a7201a3ea40648023029d0eae23a83ab0929008e7d480230c5a246c4559121113244942b182f70c064b0ca23800928d640b21d5c8ad11564a9c8f885450a86413c31f414f8032145c01f837119423b942a5946b12363ad476d88ad0c5a4b0c120834305da2074187830b283e0eb40bc837f24ae2c94066814f10d10e9e11190091dc2409402c946b28d255a47f843938702088c80680c920460e4c77143a38d2216121c9c01906e200fc1789377034e0e4c310846f1f52008c685902b09122dc49ec816105aa148c935963d11124be4a7040238392008a1c9c62104820e2c1c7c6b119850e2e00c916f0482507c1859439164a2daa1c4d68505c61c521afcee720720164a35891b28d20d7c45682f727a621b21c0c38120010e1e58587390b5e4ad21c0c36120190dd600c916f02360904a0f83f910360c5c35883792a8603ec14b436184463b8c29a903486bf14d47fc435d87fe473c18b42d5ab7a0b521a6d2ed253d0cd67709027129e50d424a42238176088c6f943338032011c8b7811b048248ec05b80b116e2009c39484a72a7d0cc63138b7e860754f481542cf80a6149444185c3059e4bda14ac02f00a622ac0c588ab052a226437495f2859f06bc26480a9239a5222165c835056f1fac16342b3891214942e094a4855300bc45688ab115e223c8fa8437086a01c41258ce0853f008490142998ada5222142c08b005e11d445688ab2242226489293fd2be65224aa583030cca0c1408e82af10da4f241424295811600bc0298475115a22ac4579121113247d489293fd2be65224038828d07d60474157883b10e620a447f86090bb621b4a5b851703a10a1641d851727e90a0e55e880e84ff368c146954b059e0e44159426984d20742139c76f044109b6292828309124942134c8291016133a12ec4752c2a1cd448d8da32a96175c36588af051247d446683912be9088e111900084631494a274223a01a088c12e95d10462035c48d88ab2242253c771423188ea00c4b0a954b0bce0a8c91a82308447088c800426599c210949d4422384465744806423f85e2517a111c2232001089602984751236552cb0a88ad0546179ca2b4223a01a0894111900d006211d448d88ab113252246d186e90c66014caa582a904ca002402382f3289a55cc7d4808d03163d4410b96150e6a12d426588d9047d0996319822bac2a1cd4365933684474034111822b20020976819891b115a1fac8ea8e6884574034111822a845b40ccb429034845711d4115802f2ba2400c2f79614845708ac8004215842a552a115c22b045a00c4330805308ea552c48d8da3056222b445588af111e22648fa948900de0464126cd0f2c2908c606b868d1db508b6018954b12360a8c45688ab111e448463c8ff901ae253c76d422b88ea40947fe803128d6552cb0a83251fe1088e800900d04460896018847519c639a2111d00d0446089423a802f08de246caa596150c9a368c45688ab115e0ab415782510bce093c2f885eb095612cc25686e910f6223c44c91f519ee3d1ca44844b2bea04cc08c85892b860bc43138fa9101e197404687db0e5a0f5c38c886c844b00bcae78ffc844718cc8069023043f00c423a891b2a96585439a8da3115622bc36584b30bae22648fa85f3291257d44798119072245e210bc4751236585439a8da3115622bc36585d7051222648fa85f3266e245cafa88ed0232272a10ac2a32cfe5852104c6152191080e0c895ba83d7189c16b418b865e0cc43e54187852a460a0bec74b08d6488c16c85df0d56119c5a8416d839212149c440f78346513429580f682a7035c78040f78032036c022818927c207f493d92f081e703dc00280f2828b50d4af6412ba84a140208fc01907fa34248c04115a522031a083cb1b2c15040e3d783a307e2108a080c01905320a7c01340ff80323574a5a877c81cb0b448b6935a81670bbc32e407f860250644a740778c2e1c5431c402588ea01fa00cc1150031008e2d19528803f11d491294270885006622b846501ca02cc0808655003e054c00c85c70ba6035c06380230c6e026c4c74023a18640cc79990fb2a46438200cc01f016604040a987c50f921c0400c842f085a45ec1d280fe803310bc00f80b30202054c3e2842d0f921c048bd807709d6140c231845715ee4aa423280e50caa1f0401280190046039c08581eb258a1c243b6876b0206091c13e809b020e) (ReplayFast.packedGroup 6 0xc162f3830388de189c89e41f1891233c489c83e8836b0b6c19e873907b104963969134814311d401180a10cc218842668009007a04947418ea1293e16c4b0f88ad116622ac45a888f114e228441c8437086a17c42f58303095a393c02e81f1036a0c1475341b5a54e396475085b1193a0dc463481b51d62171ca58876f194639849df85170e0a4ee42a141b59d4216c423a81b483e34a9c75086911d6206d48ba8ea6836b01a433085652922106440e92a7192e326c7508e6103e2083c28b84a72ada06d42a1870d0da61a6caca879a824b002401e86210cc211bc2688125293e16c4b0f88ad11564a9c4478437086a179c255967901760e6c02c94e5060656442449098824b188405d8f2500b2539487684892b220492268c46f001200f433084750d22246c39a9615115a22ac25592a72242134ca4f85b101761344a96805929ca0c0c84c84571f7d134623786211d863cdc0b085890e721342269c46f01763c9402c94e5294e43b422b8fdc87371cb426883ff073612dc76044d18a86143c28b83e9091212dc76944cd8142032c16980c887371624658839b2b550286050803d00110286050802300121334a4f961f115a223c21b843509a6134472c802301420024266961f115a223c21b843509a6134474180a102c201040118009099a587c456888f086e10d426984d1095a12ac2f585f1116a20e4459921b10f616c429a8e4f1936325c26e80db021e0cec16d84111ab655acaba83d907a2084408b82ab050e1cc49aa44dd9cc2356caba90f1035e0bdca558ea689a3587c456888f086e17ac21a88ab11324484a4f847509a213746648cc701763ae4045805929ca5554892856323f23a1226ed49f0a6a02ec76144d1ac3e22b44478435095a12ac21b85eb0bce16c423a81610b12134427980bb09b913ceb0f88ad111e10d44558899224211d4045952d00b25394aaa91250ac63a140c58ce523f1137623792a71d96145c25385430c2a0bc4a0344d1ac3e22d441c88b3243622b443d85b108ea14d405d8cb71daa32cc26844d39d5e527c7cc90a1095605842c484ad2c3e22d441c88b3243622b418180bb09a50c0eb0f88ab1132448402c94e51a6244942b183031d09134e6d4887b0b6211d46608ed909a310446ad956b2aea129c0da81b105560a1ca0d88730bb1133605090f51d42424c29a80bb1e49093e16d8411067a55acaba8d5b07a208441ec82ab050e0fac38893f2814311d401180a1000200c401e803b1bee380c6e68dad18c2318c6fe84950b6222b445588b5003e4a9c44c88390822356c30284410422045c5b98ddf0a2e43c425391c30a81028601180a12c3e22b44478435086e002412784ad096236dc2f5961f116a20e44598911243622b443d949f08ea383426682f108de179c2d882db082255ac6ad941b04220aac12881170e5a1cc40a483d10cba206419686150b021a92266c5b118fa31ec208956b2aea356c10882ab054a2af408b880f0291093e011961f115a223c21b88af23ea552c8978e830046093c2f385b108de189c17886590cba1a5c3d8844917ed129e046941c84cb0b6c208958c8143129c48d88af23ea1344459921b115a21ec05084cd04ca38246e984112aea0cf417b83d1075a0bc412b426580a644bc9bf8f688143246c45791f509a20284178804501ce11bc48d88b3243622b443d84752c2a179c909819704ca3824208956b1a06506a132c4752c2a17ac48d88af23ea22ac44c87350d96014c897954b291257d469f8d3d212e3eec1258119011a09949d340a1923622bc8fa84d105e20282266c4cd1bf9134673f8e71225e36d2253c2d9123622bc8fa84752c2a129c6fe80a1099b014c9bf8f5c894f093caa582db1c11028648d88b5107218cc7388dfd208211bc022954b0142085c0cb85ab21e23ec2251c4890809008e011900c860b144466c42b7856e22b2134c61700b2022c23a937107b651a463f88ad11560c147b591211132144c9fe8441023a09a202fc1af05ee4af200cc01900bd11a600c875088cb0064978429780320a5a094c0190251118e00c8b7085270064149445d803244fa22bc0192709112e00c93ac88870064389443d803240c221dc019127510ce00c93ca885f006494d442d80324df2214c0192455106e00c871c88130064a31440580324f621ffc01922610fb600c914084df006413743e9803211a20c2c019220d009e00c802681ff0064310805d091a44fc188887d030a49dc2f186890d1e1a44201858d01fd02be9ed80ae87cf317c8144023804600dc23a8ce320010f8e00c805d04820bbc8b7941f0e250f8600c8d088047008c73443dda9a64caa1edcc7726e10f5e25987348047008c80043bf8c4e11d448d9615115a179c008906f0cb90e8e180946886c316a469c925b092d008e80683610746008c111d2c305ee0e9c89240238032088c01180c906c20e8c1df846d0c5a518c1eb946b20650f5e02c808b08ea3fdc6798cf51fe651a4af1891b05f222ac890889927fa4cac2b18e850aea3ea4265856d28664e4c2a893cf1e890efe064803f077d0f3e9a488aa877f006468482f12ae63ea448d88ab129a40aa1d3d43512350d7e2a48316866b00f4b0a4303829a0be48c591ca83a312cc953888f10da151494186152811008e8008023044603241818335074e0d7c0e8900c8727)))) (q (q (ReplayFast.packedGroup 6 0x161401183930046161410b847510e23f2c7814585844616122dbd56928d116167e58f24842b00c410a452381ae3b4210bc023042e0e4c29145478a623e921c9c475072650b2291d0f308de0164a7290ed08ae053c7ee90f7036616d4a9442179f96008c1b88217008e3ccc65c82f3293e3b0c1c580c88a0b587c45791f511562264456888f0b62014c282803124b257cc21b8071096237fa10bc2171e490dd64039396842f43cc05d824708de11741798e2f1b2e134c2da85ab21ee148c876401f8046085c1ba85851c9e3a8475785b12a6622ac89084752aaa185c45989110b02022c4568f6b0a2a2264953805929ca3204642801f1d0a181468685468b0b1614011458fa7823db22c2c5b7011601642c285b12c1e163c6409533115a22ac7b591210a1e4ff40d785bb293e3db22ddd4491f7d163e2d880590b1e3f9ca4f952929ca3e640d7927121f916de23a8f2510e23c0a2cfc03b0de10dd6050821706ea008c7508eaf1c9e3204741458b80d203221bac0230b160dd48828f331902427a1bac02306e24de42c780c926f2527c1ba8c812a5a3db40cb8fbe86eb4de417980471d86065c1ba458f9e6a527ca968f99032e3f9a2c5cf250b0b43d41f1c535212509967b485351d7d085e01182650142085c1b880d707c6028410b927484cb0284750821784da0dc410b80bb04c9085e011824701ae085c91d85e70aff00c43e6422b806211d4aa5828904550f8ea4f8c9d1b6e0f8c72c426d8c66035a132c0d718ea0cca050c02301420994127854f06e23ab4004846b0afe16842da85ab1d623a9c348826c8aff00f42358c971936198429b8475244a161445688ab1c9e207444788a108ba159c21b84350a1e14ac75385f10bd639840db93e70d424edcaee857e8acf0f8406b424f84ca093c2c585670011162eb268e78849f093c1328eaf0a6a3a0a127c2651d06008c05082650b16002423a858f092a22b445988b50c9a0cd443d921b10721b2c2f58c9b192e3a9c2d590f11cc24e4c72c84af049d164e2da85ab1d55163e23a8495115e47d48978db68b17393c2258eac84cb028411f826489a31884991423f8a9e08fa1cdcf6d1f7e4e9484c423f80460e6c330823f0b1613442c2458b80b253948388525091200962e08024847f0164a72866107c200242c285b5047e43fa2abc4db0a0d0e6e01180090b160e6c0048557007a11b41f0858f01763cac7818ec32b820b6c208833d115a207443d888f27ce0f6421a8ed50e5a12ac9e6458f9bae372471a845d2b8214ac4568de9103a4f9a2b7c62d08110e6e29b8661073615ba2c5c023098201140d18c6d0b16163405d93771e65163602293771c79162e33085370ade16842da85ab0aba4b0487d42178062085caa545038a6a185c23a9371116624442c08567006257ec281426584ca153eb26800884cb02840fa8265220a14d484f44d188ea193448d8335209e22aa0fac0a104ca1344011805929ca0024236847506e2162c29a862705e2193419a84ab0bce07d432e854f1c15162e02c94e508da189c1788e3f21fa4d4401f85432c5e58a40729573059a330a2c2c05929ca00f4a949225003e06e445688ab111e448444c8435086e449474285eb051a23bc8c5860889a3099401184d1001115e6034857381460322268c0590a6e1342132c2650aad0cd623a83348ad7104420a90a2899b0d9c14b426580120bc4313846d08ea00f4132874b0de21972132c03d004613342b582650b6a16ac79880bb1c75099601e82f1289a189c2369225115a22cc45a887b111e486c4538839086a10dc2f385f10bd61974396854f0ae609948518e0b0eba4fa2132c57922ae09946ee45799baa38ec20a833d05b60f622a7c2f1017609c4247854f08c515ce7088ddb095e15ca2b5c47506e220ac0fac5c108da150c22582f10c4e57c497a874524060084122938d0d760df41bb81f511ad13362b585370aca13322b9cc7d18f6093a2b8d55f285515ae29b85710ad60e6e23a85ab073612522b5c02f08ea41e4912813b115a22cc45588af0736223c453889923ea1f3492c9489225e17c4a6890a3235e10543ae89250ad515c62b785b50b56440a2b7c02f00a611d483c801f244a04ec45688ab115e0e6c447889923ea1f3492c948900e217c445e45438e9a5482269c05308ea00c4912801f20f222b4455813b111e226492c843708821b2c45d40a1804602842a1856e814302842698ea08adf02842698eac868f0e5c1a3456b880e1e6a2a1c4750ad5134e269854308ea008c2b5c00905d214f639e85b1285a22b495391f1252913fe26b8bb089a7155c2a180230a7a11d4a1688ab22425554892889900b2539404585b109a600f400f96451d0a17ac0c586e9051a23bc68688c70a2a23ec27f94328a7b01642d8949f2a525394a9681af0a79155e06b8f328a870024b2690f28a83122420281f08a7f003c493453d9ec23ed4a259070887f1ba4375843e8a4f122488592508a2704ec673450580a600c483c95f300e23d2421b450380b24dc44559469224209fc9fe4501806241e492c818b2742053227fc61f0c1113e692c8437225e413c3ef44f381ae37f4820871f1de1137600a941489a7587c01e96128837122420d81f089a35394266c91b073700c40298475115a22ac457888f113247d492c8437291257d49bf85f11f79) (q (ReplayFast.packedGroup 6 0x35c7824375819e0f7410480c10022133c707909b208e00b4a3b833d095603d48b394ee829b008c10481a1002209341f18f6e802311d40a684950022008c45683751166486c1c7888f1aaa0a8c01d8c7886eb00440a683a70176053423a84951166486c008802307ca0bdc6aa82a305c622ac890838f115a47c412692c316a60dd21d3c63328b505360a680110b1605341c780d700d200441b88612829b0e3c0a68fe5049a11d46f480bb074e0d7c75943a78412004401183a70a6a3f9a1d3c3e11daa548c7f0438f8022073a132c62125ae11720a6c011029a09940e7837108ea0e9c1c780d6874f3ccc1afc2ed0482189c901859f05d509960a6801106e20824236824d039e0bb4132838f01763762132c2411d8a36e408d869d0c4e45bc16a83e919860fe433d86a906bd0536008802302430e9ca534011824208240d080c108da00440a692c900a611d424a88af23ea18cc06b803104ca01c41d1868c829b0044090820903420304236946b2592377a008c1210412080429b814d0c9a5744008414d824208240d080c108da093496483bf029a02f42fe414d80b20e8ca35814c8243048406084cf1bd6035c76b85350455147e1548634824308240d0846d2592133c06b84cf02420824060846d0a3e148477b85350cfa41ec2b790708a4300ecae7451f819e372c29a8e430c5a10241ee8e36899f08240d083e38412246c9009377002e00a4178862707c5048610481a108da4b2405e824d1d8603041268121099e37647b091ab1f39133e31384ce82430824060846d049a11d43168409099e37647b08f9500620ab409044cf841206849bb82f10052005c16882f7224a1fdc44783e3a4061902145c2f105da41a209bc4a315f500460168053019e023423a801080df1224217862d05a9004648d88ad115622bc6d18011113247d4a44806f026e1774145808d0a42200446388ff0c12185c7b581d50a3e133a1d5c5b10045099676495d11b7508969ab80088413023c00f83ab0412089431982651f76148c29a805928d255a47ef42658c66035c79283e304ca091c849814d88ea00ec0678059011a0532132c0590c66035c12682650b6e3e421d5c54f0449053648d94692c2a1cd445688ab05f217a4827801122422264a94880126563a14465814c841311d4321824d1e7e145c1128633049a082448d88ad254e1cf45648544841308941d5805908ea246ca34820911590eae23a8643049a199c1d58f3928d63cea333c63301ae3ae4a358eb6875709341d583dbac9a3d5a1d5c3db0a2e1cf417183aa877f373ca358dcc844b199c10086a1044a035c84a8501045508961df86670d4219dc7ee82f30062011c04680cf04491a8633390f3049a0efc33386a108de0bcc05e80c11b8a38246f38535019e38cc1ee86211c5a128c68246a18182374a34ec2410661082610484a68d1f022c3474681802e0cc21dfc6671fba197c02986670cee02341df868120d10efe32f86670cee033c0468053006211bc17883be8d1f014c340c2a9123519f606783dc8cef09347c646678cbe00c423a83d70402093410f8f6c87bb01641ee4665849a3db232fc0c11c5e11d4321824d1bad146625e8518849b0934b06824d08da068c32f824d034611b4964824d017a1922331d64d259237da32fd2c9039d1936018805308ea246caa587352c2a22ac45782b10d9622648fa948923622e92325d2c91ded192623681828c7303040e7c08f0141060e8e881cf240a060a31bc19325bd087e018954b055a087a142c6e9050918d627c92248c570bb412092bb05aa02dc1f4461381920e3e17983330c4e09041c7460d808a4d9c9bb424d849a170e060808f003d0936047824d003d141606b8e091b8a38c429a82231c650936126860d21e638bc10080e701ae424c2828f25044643d213fca3528190936100860d01ae09fc7998dc91e06170c126427f833a1834224861304fe1a4c5a4427f840218ac00486351a8e350c13f46358cc20804126462b8cc2022c14a922509f2593484f44f980622e0427c461380b2383471e853528d651a471f9569001109ce24482728c1b023ca7b801e829f053c25187528c0f022c14a821e8c033c146e5912f1ded17fe06b8dbe82b755240ad45fda8d636f2279c2e315f9093623a849511562264a448da3115e47d4456888f006257d4aa581190562093213fc661048e09fa111c6610c6651ac11184f28bf71cf44a28c908be714bc1f445858b0a1fda13fc03100a611d424a94692c2a1cd413f88ab209e54a22efcf412591176684b871f1e51170e047801f017a4dc445791f5115a223c029808f003e0674100804501ce14141ed82690b76576476545bb87024dc22c2d1f12d09141623a937111562264a4488af23ea22b444785031dfe00c421a84372bea552c36594d102320ac445c4501a6e222ac457912123ea253c897821f1e4d08ae0188da32a960ab411543759d8e529c7a1421780a600b409d837526fd007e01185bb0142007c10b961f115644849e28e4f00b254b4a7291251cc23a9c17b916f0b0909b601185bb0b62028400f821708ea09b40458059193636dcb0f943129ca22b445581b9037a223c8908899224a5224af9828d0a0109b62dd80a1003e085c33082470046393c6db826d0a0916ee050801f042e3a822c2c47108590e4e17b928e842f) (ReplayFast.packedGroup 6 0x3a14264924d00223a9c48d88ab11323a14375912127fa06bc2b188ad00b251a417c808b002211d499584cb0aea21b464b8e610aa24a144119614874f11ac34884d08737173c0748d9309821d2c3a68341238e14221ccc0111d420044741838f066a004423a8495115622642b186031d0a1bac45691f100b251a417c82f70c66041431694471922211464b8ea7099615421c7c33500223ab40508475079e125219ac3350c660e3a19ac0111d5a004419a8e4e8717010c177838a866b028499c810580223abc082801101ae0cd4741438f81ae0dd60088e4e820b09b408282ce86bf1c8408d42cf859e0cd600885351c9d0b3e0088e82843f18942f94105820a008c0088eaf043e3a8403484490b9e00c423a93710e6a22ac45784ab113247d4a44922f2be9087e0088633043e3a0a082c023017e0412166c10128150a669d582cd2955060e23584c11a32060a14ac5cd2ba508fe06780f484574a8c34440f3867a03ca050c0110142360474141699022051a050c009053251ac0b48011045636dc16d891b1156226489088b3243600f419a85eb053202840458059224a4ff42b18e8503160be417e86e90c12047447f823f10e502860b480a100220a5214cc01102d257446db801102d214d40508295817e393a145c2dd19bd05a623a80370cea337a0aac16902aa360a142c5b12c7109b60088eae84d347c4953873d192a324212ed58f26e5093e3f4824d89120164890889901564ff417b81af0d124aac926423f8556103c19342258b6a4c72111c6211699085e16e80350b5e4c720fac03502e70b7498e405f80b2448444c80ab00be4ff2082c0111b6d00b61728cde802300440168023044605ca016c1f5005a02f4781402d805a00440cd81050182085c23692c9011e093a082c02d0022066c23692c9042e00440478105049e00b405e825c820b085c0478105017a093a10bc02d0022066c23692c9005a085c060823e842f00b410b80bd047d085e082802d08da0044295819b011e02842e7855b095600b4008819b08ea4ddc0148734820b07d40168011033614ac236824d011e085c08284ab0ab6173c0504105820a180401d9306820b11d408285fc842f36e4ae88eb683eb089410b802d0022066c9bc86330146023c0fa825d833614ac1788463242a1d242474225805a00440cd8217290e085c008802d00b211d405180c9033614ac236862107d20bc49bb92150052005c3ac9451035e087433d80a90ab64f443fb84ab0bce223c21c4217805a00440cd846d259218e4016846d0022066c9648216844758840164217849a085c111808f014200b4008819b0a5611b42e7855b09562e04a77422388ea3d846ec8f6f225e46ac27c9442842f023c0508201042e00b4008819b0a5611d424a88ad111e023c050846d0b9e156c25594ee842f00b429b824d077e19341ed421581ae3c9a104c24122de046c0bf83b5029b009c0308316805b170c10b8329041208540a68047048e0934047801f0402064c05e93791e4e42546cc8f8f1c6200b42808b8121f210dc14582412592177c2f3828108b20c3c185827d073257a210bc08f003e18cc06b82151e4a030410a863301ae141428185d90446424a10ac08f003e0304047826d029a082405e8217042a11d43214215849a11d410a8db8842f01640c9946905ee177a0e7c7770d15054e28885a3256a54f20a6c08f003e02f40a9814d039e03046e241cf829a023c00f80bd02a63bfcae88153029a023c77880bd003d054e047801f01820024047801f017a05341268f031d863724990926d225d0536047801f02a6197c0a681cf2126080402c808b042e00bc85093711156368c0c58284842f09a482441cf82a6197c8498661002208040458009052a4a24a9e90a3251642620a9c00928d6053632f814d02a64104126868f1ed1054e23a866500620f5a0a6c65f02a60804051824d039e140483d814d1f39073e32f80110326073a0a9c65f02a6198411541cfa6ee005c5ae82f7224a1fe48fa822482a7197c330820108ea054c84a86070929054e32f8661002211bc22b90930402181ca9e9098829b0164045851e82430bdc8ed401180223efc0908153002209342c7412182a605348888121002208240e7821701763c0a10bcdbf28aa382a0e7c15302e708040e7414d824205343198011049a035c75c41218242054e0b982170412008c060814d0c66023400884750bfe00b412e82990a3a054c4159476853318cc62e867884bb05cc1048023002205343198d4508da09740a99477017a10242518ca50c521cba12ec217002205cc10480230182053431985ff034211b405e825d25923baa12ec053019e023423a914505522234249911d11320a649d9417382e60974104802303420534008846d0a065934964904882e7097410b80cf0412008c008814d0c6611d40b983dd21310976104802303420304008814d08da198a0b9c1a108da05ca10bc0110cc905cea3b8489059e11a470e414d829a080404780a10022093423a8173071e085c05d835f1d71085e0a68201011e02841238011041214dc1268f6d1c1a134c10b839b0b6a12aca8b90a282e700440a68201011e0284126909f294e1fdc40e81b31eda033c8298172829b008c0a6820903420304008824d048e4de47078f6f005a09720a6c023029a0dd400884cf071f))) (q (ReplayFast.packedGroup 6 0x3fc7328e97191e39f407981b7019e4f9c1ee911d1c9620bc26984f081ff03940b8801102f63a5c25a80fe82f705c40088e9701fe323c649838b01e503fe0b88011191e324c079862101ca395423585cf059a392c07f8e5f0a5606540bd83e8859b4ce4079417ba666101a07fc0590a3a033c0e4932b0fee2074829817a81e703940b8801108d603cc07f852b08ba392c282846b0a561174725819b08ae3bbc77e82cf01ee3b7c166833d08220b4c58b8417084d0b4e235834f0dc21d342b040ff81e605c400880ff1cfa0b4c77e40ff8c4211ac0b880f301fe0ed4204801105e2517ca2682d31e3213446e18edf1d9e3c8475e813b083233f2268c17101e60ed400880bd1e3503fe0798171002203fc310846b0812030405d82f11dbe3bbc76781f71e32517c0db82db09f103fe00880ff1c9503ce07981710022134427e83b50a0b066c1df82c10a0913f61da803f2c69134623586210812134405180c90022436426884b500220efc160817109fa14162248ad489a311ac3108409014605c4008850303ee141482d8fd31d2e405c0d982db09a1141600881710a060e0c9fe87fb1bde141416c945f05b63fbcafb90628a0b00440b885030706028c0fb8e9909a300fc26893768a07030474c450188d60bc4340937689fb06846d98e5f2236395227cc3cf084e2e5c17880c689e357dc74f44d185e2517c8f183cf172d0e0e0df838288eb00dc23a44078c420bbc8b7867b0cb10e6e0cf81d90a320e6a0b8c4cf080e05c407980e507260b8404a85cf08d61344a2984ab29b9134602c87e92242004486c932b1fa9127e2358655160e1562203c49f01ca03fe23580fe82e3134401b80f300220024203817105c23b7c23ad2fd26dd05c60b8840701e60044170889f1e3505c60089019080e039407984d1002200dc23582e1012a1fa4890817108ae3c649b782f708e905c600880e507c205c478c440789a2101a269c46b08ba14a41d386910bea17dc99244d189a203cc16e849f01ca11ac0089019113e03fc78d44d180224364267c3e101c9127e008908b093e00449988e24896b11242e780e91b260574260874b27f1127e203808f018911d68b7905a88cb036c0c8936083cb0794487441b895e12d434d440b85ee100e5ae83c9802e4dda1a6c4190b66083a19ac5a51d3d0b3e05f80c11c950b3675e80bb1ca906060e4834c82e301640089395294e3f4a0b6d36726f1053e0d9834c81cb0394079c0112115039616680590902022c310801101ca0ed48688037029e002416e937326624dbc3f887e90fda389417b82fd05f2211c43f9121118a4ff40d780f31f060b3c0c08fd502da43642e4822300be43946b6948b03d605c491f40f385ba00dc6bc8d75067a12cc07980f5022e003c0c0825504020aac9b442cf80120b740b081812c0a048495f84ab20b9060605180c6829f00dc16741218082036c0c8936102120e5c11a40e5859a06040a78009007a11bc31082f10606519c2f386d7086e0484072414f83020b34051801121a200240a78e25225e1f84064888f264253dc7c1414f80221a4487290d1059a00fc16d873908260bc49bb91e301822fcc80c874f0b662fbc23e90d908de2fac0428bbb04a22fa436d814e830311bc16680590c42004417981810cb2519c2fb85f50e5a43446bb83350836406486c93dd096d0606166801121a20cd40c09018866b4de40ce81931f06152c7ea41818d2243949bc846f0c4210642d992c306860bdc33d80a707d206047ea42d78cf60b541f442cd8c660f240088f1b0816004431983c921a24cb47c18f1b091a0cd4310805d008223a418896530d12100c2f182cd05ae036c498444f882655ba19ac6330792004478d8011066a102e7129331080f4ce400443358022434434890e52672002416e93730fe21fbc90d8def017e023c80c85b308320cd410743e3a30e4ada1edd18102350f5e06d802687930f241c943d5871e35721e4c3c9002243821dfc3bf1c490f3e2b583d51ff50f2616983b4877f535c84543b580223a621c9c0111e350e3e1b9918323790dd61709272859f45bc17b82e126dd09b614b8a828233035c781410588ce017a050c737089d020e24783ec804b0064a1c40119b02004200fc62108d60ffc1c7401184da004405182ce80230dd41c980d7004a007c08280a100220ed408c808301ce13040b083bf0e96127c93c43bf80d208042c986970ad6109c6148c2f184a2ab427284fd185a0f2461b4119820a080400880ca810709b41da8475123622ac44c843f116a20e44598911003e11ac01281050402028400880830e96173408c94ed0956499208cc0111cb1020e10082470b261a5c2b58427185e309461980850106139427e84f1179a2ab46168c3718520e4408c849b0d86101c8db8c971d063ac446c89230816498c17d917e876b0284008800284db009413643938022009400f810504020dc472785c10a4a035c245846b0a8649441f493630a3612e4a8b4025804a0e4c00883b5020900961c9848900490e4e0088e4f0726035a012c01f0a4a00921c9c01f020a0e4c00883e1076b0164a728ea6873319ec8b743938142004499c8e4e871f0124235852b03324a1422e93e103fa0904232401f820a080400f4335835e0e4c191410580223a0c0118399020a0cd41c7891b115644849fe81af1132) (q (ReplayFast.packedGroup 6 0x4562d190ba81bb0e6434880a70c42195c2a689350a4233c41c7876b2a7e136c0218157022a03742108397256d0376290876b2a7e055c2fb841f0a32495c8ca80dd0879045605383990d22195c2a68621126a33c41c785210ed654fc26d815708de179c690945f003e05ac08a8af702f61f24272934b0a4505ee0ab854b09d61414254416b814e0e6434886570a9a188449a8cf1071e14843b5953f09b6055c28c854b2631055e02182bb04c605ecb284115814e136c02183990d22188449a8cf10cae1534290876b2a7e0e3c2378d21018e017404381570f9213d4274816b0229055e06380a72a7e0ea427d84ef022b12a40ab80e3277e07e408a44db87321a4432b85e728be007c26d454b874a0e7406e925708790e6605382ef073114d60b3850a873314d423586210cba152c235862107320fa22a5c0a70bee17d400f854a8733029c235839928cd153e2358621023645bc187867b267e0fa22a5cd5922950afe15f92b68a87104c1e24535803e14d2094c4a5025114d686390a92166115c85d45239d1a42cc9ba8f768a43188422a86470441126685790b91c3e126486044dba15238648598499217504a609484da841b0834290852324ce405a299c38322aa3b7a18ecc2f17fa0c745ec43158a5a0c52106c20d21be407a291c5ad0b4a4052290c5b518be16a4810451f8a3e16942d790888a3f42442d490868a3722241a6451980864ada07dc0fb0a0b0054b24417f804e05fc08d43c5983e30541e28c3889ff010c9a044fd812a3a7a27cc2ef0cad13c699c80c489a74ce405344b580924d021f3c413185d0df6b1695b10b220a721a6c24105de0a0219ace95066a3a5a188c76f0b961f1a166c22918810abe6298c510f1a30ba153c2a7079a2cd459b8b41164e2aea153caf315fe2bc45938ab2841b08341f3428b896a410a0e6c5a92179029e0538008819704ec026939c814f032c00f80a71c31032e06580a7003e0b042249083055a0b6c5b04177839a05da112c04526ce484a065c0cb0449097678d894d21b1032e065800884970b8482140cb814e007c70c82cd003e032c23b802f0516420a065c0cb003e0df2065c0cb0011088e2e98f368197032c00f90b281970b34125801f054e032c2d7801f0445032e00f80a7059a0974153908321760b0422482ad17a2172406542a7806a11dc2d1837723f9088e188822284bb007c70c424b814e0312111d0bb0446431a0e6c1c90b4650da0bbc02f009a022c2d1953d286e22b445782a90396073444791f524b210dc8d084ad055e0a9c12587d8814f089400480a70176029c00f81770ace42cc166801f014e09740bb908326e61fbc6f780230622007c9478223035e0d34863417784ba008c1668177003e134c9b987ef1bde42ec94c8fc884bb02fc0534177814e524412e80a702ee007c26982cd26e61fbc6f79653035e591c85885ab1ab5134e00f908284bb029c0bb9491017e39a4811900104ba40aa268c1b3090a169c21d90f0899f026c5cd44b588ee585222bc73902a510ee418882f103a448449f43bb892622b44479321086a0eec7a8443988f606fc2d5857c882f01041eb4307807a0cf499a84b3060d0b3e2da85ab2181029e0538225803e42a2053c01f1e1e002400f82cf044a420c01f82f100460b6c20880a721660f84ab9945f2b0e07dc2138b96814f104416d847b05e211bc31085b1014e0bdc3f983ad285a500c4568fc910f62dcc1e8833d1eed0896167801f1e1e420c00480231d1a00d416e93730822105c11287ef05ee431c6f78223217606fc2d5820e882f00d49b982250fd2431c89094f5035e06cc0df8fc92a8a42ea053c4110b62029c7e483ff217606fc6ad939b29e9101e1b38420859f030416743dda506235454343c385c234921dac4b30a650e9e78d8313a1b23f540e4831287170b9c1708eea86ef0b9c170903c859f007c85482cf003e3a34004801f0b9e00dc1738f0f06ee431c98e85a906fb0f8485d43778c421a443a5807d093d0b3e00f90a9003e3a34004801f1e1e42cc841801f042e431c9b987ef228e1fb446287e90ba61a446ac8633065218841be8f77059e3f244a68376859f4a2cb0290bb09560b3a1bec03709660cf464480f52176033c9458fc886ef42ec244826519461dbc14e922d0f8e1c14a1c434ba3061a1a167c5a3223d0b3600f8e8c84cb077c27f417ba4ae0384013417788d614ac22e417189660cf433f80f4829f104c39c92af293206d207fc4b31d7903ce2d6914881cb120402c814e803f004431080f3003e4de423782f3008e0394ab981a10812517c0bd80ff19d63ee47e98fa91fb605c42d6847d1d9d03fe079801f02f64de407281a1008e0bcca2f842700220f3ca26862108de1024ab9817701fd05ee023935319ae01e421441778de60df41b583770d4e1ac43778d011ae607e41a5881b036e30445cb83c3175503fe079801f01fe03920b8c45d2a5e099207fc04705e655cc23786212576090434e8cc30cf61ad435486b30875007e26780e502e2004474b817b01fe03cc00f8e5f0a3a39940db8c8f1cfa414c0bb8821223a1fec41794a72bee392c2698e9e82f705c400880ff1cca3a5c73e80e51caa11ac0bd8e5f0a5611747258059272a06fc3fb87fb111e37bc16685e7007610e4255942909e10b361d384f082f700440b88e5501ca) (ReplayFast.packedGroup 6 0x5ce23b85a904ee05cc1664277a09239e477c803705a9085e3c186330652018400f8277042e11e415d831d1e02393479185af23f50c7684c8ea706020bae9b987f1243634e215dc4791ce60c748324217a13a41cc75490ef042e3cba13bc5a908ee0bac13b82bb23f6393a15dce47030e3bfa13bc2eb0f0618cc1948061057611dc13b833386020d8213bc2eb007a16a413b8331802239ea175c7830c660ca4030847705d63914778831d806e09ba175c7830c660ca403082bb0eba11dc2d482bf092e22cc45588a7224244dc00082eb2af239c2175c5a9057e0b56170931c857f004481e42bb88ee16a400f82bb057e0b3678391fb1ca10afe00f81739d5e00f42d48173002242120bbcd4b212e05dc70842a9811611dc2d4804d092615c41548f708577004482a42b98eba4b6a0c1c5cf03050abe0ca852b067a0b4c58f42a7803e438a148c2d9161e4b6a13dc33d183909de173931c84e71c8c3bc91b329c509be2d79638830f0b9c6924157a1aa12cc7c34123855e09dc3cb878f18ad018600f80610482046c177916f0e420fe4aed831706f20dec1b3815727a2061c09180e3052d055e08d872104de467c0ab426f82361c84177919f242e09ea0abc04902ad099e5bb878b16f50186030846b04bf189c177865a80c3018458d801f2c1645ba0ffd0e502a70044863406184de0bbc00f806122de03f63c495da80c3007c32b85f700c24c44b144061818a010c12f801f0cae17dc62a827304ce046c8b783f9062e0de41bd836700c2152414b8417002a03ec07e81ff054e439487f815321ed09ce28c80c484bf007c32b85f7238e0d941b3825e84df11bc179960884d711542304263857e046a12fc31722dd08be2e3947884430fdca32421988be41d2050c2e3014107e628b84d083cb0bbc34e418788d60cc2037c42d00dd061617183d28253504c1994015802a04a20bdc46705a905ae01d88c282cb1bac9d440e181164b7206ec6eb1a19030e170914e81671b9c2a940a78dd21542042c01f26a102060238b6680f708cc546407981162c1200fc0a70c66007c059807b00f21a4404080c3010a010c310824105de45bc901930d061e006467896508187029c04084ff010b01e431080a70d22020407084f08103007c31980b300f601e4348874b0c4209cc39690a92176054c8594079814e01e404091e326f1020604080850a9e029a042c08108d6029c042862126510216319801f016601ec03c80a70ca2048c322816b08460e5c1cf92b68103134c319801f016601ec05380c50086055c319801f016601ec06e80a680f301e4042846f091218cc00f80b300f6087c1f080a7008e020428d408580f20f840b24079814e01e4040862101c2153c00f8633016601ec05380790102011c0ab4079814e4ce405381650c66007c059807b018605ec06280790b9e031a03cc0c7237e09ac12f8079010a0614094853482f70204053816508d618842a7865882cb029c99c8633003e02cc03d8081014e0314021815782362c8c1a6413180625532061c0a7010248d40539339014e020406140e188de41da061c4ff01890206319801f016601ec05386210bea17dc322864f0a8218cc00f80b300f6193c32280a7024604c40618165237e098c0ab80c726f201e4042808104de038409485550a15055e0b28187014e18cc00f80b300f6030c32285e7018203743a2817b02ae046c8c083f90d0d05ee69a8ced1919055e0ab953e82cb05940538633003e02cc03d86450c9e04c4328864502f6431c85490bb210616a418e855526f2031a0bdc5d5041a0c748414165814e18cc00f80b300f6030c06e81670246194431085cf073609049019359032a0dac99940dd8bee0d7c3a940c38c66007c059807b0c8a193c09880a70ca21884061918511e2098c0c394650d0e0a44161806706d6046c137872101c6330a061c01f0bce03740538633003e02cc03d8651024619141f1864f018604c6310848d08ba0f5411040c38c8a179c1ed8449018a4de4a9881a101861264166878f184903862ea820d188103768548e19217615fc80640b38652353a03dc0dd0912029c310807b0d221dbc11084f880f7029c99c817b0262021431080a700f602cc07080a702f604c4310807b05d6037406384590912059c2e4925303ca47bc26b96508263029c03d84ff02f5038605384f900f7029c99c816502f6037424480a70c4233c4110838f0ee654fc0ab80dd014e17d42fb862103f2029c06e84890c4233c411087732a7e0c542fa85f7026203840bd80c7014e13542448621044217240b385190b2e461c63784a100f610f2070c0a7267203840b2c647014e0374244801f0c420fa46ac831481c3029c2fb85f501ba0384098c62108de1502070c0c7014e0374244862119e208843b9953f071e05ec07080c10431038615d82b92ca2549492b816509b203840984219803e05ec05380dd0912188467883150432194c1f442198912188467882210ee654fc18a838f0bce519c28c846b04320d0429142198086495c9a2843d045e086425285968697008c803417b814e4ce4053862102f60d2c06e8489014e188432380c526f20fa406482290426235c18a417b814e18840bd834b85d603120bdc0a70bee17d406e862102f607e6329854082f7519c23780c482d70dcc1fb83f30695037605382ef01b9))))) (q (q (q (ReplayFast.packedGroup 6 0x41a0acc1590eba00bc07180830f06007c209842708de05de61d82f1161d056601780e3010611dc00f815901760b346fa415988de16a43c18159084e104c61780c9007e189c178937702e7155432d41598f06175421383e681c7020c2d4802f0f06007c071846b00461064ae088b3114e05643ae91570e5a097c213827318750566ae088ad0fd6004400f95711d21053e3c1810681c700bc3c1801f0baa008cae080e3115a1d743f594831d5d020e0178783003e020c0a1846b0662008c0b9814f004611dc2d48783003e05620a7c02308d61e0c00f814f02e71d74213856b18761dfc988872323662c3c1b2865527ee10541e240e38b521e0c07141598ad60bc4a2680bb1ee2384409d8fce829f401423b85a91e0e06fca1b8e1105e200fc0df95731f8203cc28e843a828716a401787830baa008c083c4270ad630ba071c415056d020e01b84770b5258e2017c02f21b200bc030c011217500be041802f08261d743c1801f00c21dfc988880d0ef246cc1b2811b0d520d242a1406196f6089c61d402fa116020c3ae801f0b5200bc154802f010601843c1801f01c61dfc98887232366569c05f81e1020e16a43ae80112a660b2c70a4107890600c4b0a85e704d648c2071c02f010616a43ae8c530466104c61d402f81061e0c00f80e3007a00bc23581070e4646cc32a85e7039900be0a180e3010616a4241875d0f06007c0178491115a223c21b85e7029e1c8c8d996790cae0b6400891ff1cf5053e629822916f5038e0a780e300c202f405f8dae829f038c04180610f06007c05e8031092222b444784370bce115c73f846b020e1c8c8d98654820f16a415c40e3810616a42418061020e053c07180bf1bed038e0308083017e120c2d4810718ca0bbc235811b27a2079412f872101c6234a0a7c083090616a408381438106018405f82d4820f00acb1c4083854e020c030801f08ee16a408380bd024b00447484107892e22b43f595708107007c85040618f06007c09280831ade437478c908900c20c0482d841305b6085c74b80c1177a388a041c783003e020c0a1875d029e041c0d0841308060684ad382f10a0230ec90a821b0eb1041e3ae878305221e0c00f841302b2569c0838c3a82b3302c4068c06829f050c3ae808308de04943c1801f1a8a018481f814f03420bc4a7e8501161e0abc7b3414f8a3e421c28882f1060603042f3822507ba3d9a0a1c083024a1e0c00f8d85211e018483081430342030471482ad05b60bc431394fd26ee14047c380170a560cf49bd82d31771050e00f90d5029e53dc7c34083824a1e0c0b9875d0106061c0bb81cb1c96104c13d82f705fe0bec31382dd003e0b1c3f887e90fda486c462956f064e0aac0a18ecf032a14ac1258ac507fa086c61d41438112109488e84830d3e18740a181c501a64eca0a1cdc3195632bc100917f1006203c1458ebd0286067c0ac8a8a851700f419e80cf083603d213dc2eb1c95092e2958195048e007c94281e71d7a0b4c12541cb824a05cc041818702ee120c3ae87830602072c20982db2afa091c00f81af0392397c0ca852b250a079c1698e5504970ff413d41778f0605dc1808413042e323c0308e6e842f0b8448c4187810605cc092824b042e3c5c0c38e4a842f1d743c181cb1d2a0cd4abc82171295072e18084830eba016c16e93732bd61c9c3f887e905560a9490d891122420c8c5b1866d208a103437485db0c16072c985424b810604943c1824b00c239bc1e190588497359c1e18c8e82ef32b40308eee810704943c18d4500c205dc73e903f05ce3bf400f80950fd225347dc852b010505de09287831a8a018481f8e7d030e421a0b9c2a7024b1e0c00f8633065201840b98125018205dc125841305163bcc6e382db055a0c9c92d937085174c7c71a424b88f2092c8214177a13a41cc7978e39007a571a092c01f02ee1d74092828b0b520aa63c184130b9e0ada145c7830c660ca4030817301820aa46fb8031060a0a2a0c1c21d245104960bb817303061d7423b85a908de125c45988a7082604943cc42cb914a55e20c1c17703060b2c77f41838f0618cc194806102e605dc154818285ab3824165c511070d0aa623b824a830741042d4953d115a22ac44788a121020c0c7d585e716e64a0c7ab417788ee05cc3c186330652018400f817703063be4125c03d0595060e00f80c104960b542d485cf03060aa46ed833d0826306c1a38c2e85ab11dc70182cd80620b2e1829614849716a478390491c2250dc0d781c905524a147e0417782e61e0c319832900c2007c0bb84770f06092c1b0829185ee11bc17886270606196c12b8721233d092e22b906a842f4a9c8ba41779b523c1c82480c102ed05ce0b98ea70f0618cc194806102e6007c87e82171e560c041758301049609de2098918842f410c78082cb1d0105ce3c186330652018400f85a908ee05cc13b821723f60a4472742b798a62034617429188ee0cca10bc01f0f0618cc1948061042e05cc23582911c8e1d7423b85a90f06125c45588a12102396c2e78c5323665842148c27708ee16a415b849684ef007c3c186330652018410b817304ee0a4415dc0111cd90a4623b85a9092e22b43f5829107160252148c4770b52125c4559121115a1fac008830106ee444a13bc1730eba16a423587831cd63bac01b82912639) (ReplayFast.packedGroup 6 0x1ae43074153a15e3a7c3938f20824318b46ce82c480df128c31682650b92149c2448167017e0bd4a1f806f228609140f884c329c20d141bf9439039d009e0608026822b3c7c7ec894d21b903fe12e8fd4804f03fc0a9802681ff012c01380ff022a3a0c2e9817c822b09cc2e9846b0e96584407480111f9242ec7bb82e1012e02fc78740ff84e6007c4458037002242cc08a9638804f012c01390e4810f0b743b14027804e422c74c85d308d61d2cb0880e905c202fc1d34027804e007c05f8e9921160b8485494830fd24484a6e8087129e055a043c0ff1e2d009e86c8027017e007c78d8e9929061fa4890894d1f723f0c4a78fd8804f35ec67785d302ce076cb0280db008244ac00f80bf091e048410d81d7262a0e7427b925706fe021c1478026824333bc0c8916308b258cc09042b9a82e02520fec19903f9088e12c908a8097012c11182598022420a111c04b2115083612c8094828b0b9494b413d929a1fa4ad2404b827a012c15741278b560512025c223041a012c09393d728b5049e166804b8572012c0a9813c809705dc11180d7027a012c10640eba5864312025c5cd01820dc401f846d08ee0b2c2d581bf2b8253945da88ab009607dc890852b033655cc97a80ad0abe1b6425c82f7101249ec4338027024e03aa165c0c100450ae609e828b81ae08ee0088f0e841b04f40bb8477041908e60b385cf032a48a40f391c51a5a1372106c2e30022125445687eb012a3a3209ec13d21c1067ea878092827b067ca2d81770446067c1064135819e17bc19e8927261e0f4411c823b027a04d41d883af0516200a106c20d059509ae30b811083fb458c9f0965503f9083615c826b05c6010c06b950701360832135c2d5203209ac74c42d585ca3a6215cc0d70856532c35682e305722db2163d66127fd0ae60cd81f70a66133a135c89f2151067e0cf822304d60ae49eb8e9884d7023c695419fa1ca035c78d82230ba203040bb826b033e3a641718313032a2d920cfc5d1033e2d92135c0c11d3200dca8e87e9224225347ea819521524ff40d7856d16be072c914423387263c220a2c1452a65088e1198223055d08ce870822384d605dc11980d7058e088c16a8f2508ee408cae081bf11564484af680ad2ad243d216ac223058e035c13581770466030423b8f251c5e0b4e0188141064a5532111c2d328b609ac1698233058e05dc2d180d705aa0bb4171822317f90b56a9e88ab0a2252b430a953d1156448445692a7008e090495d82f7171a4cf4025804d1bd20f5c0788dd685a709ac0bb8233018211dc2d1953d115a4a9c8f882e30a7a2114a5d85fb1f5210c41dd42cd8856532c62242c7846610aca65800905be2ffc04d8b6c84d74344135945b058e0b2e06b8f1a858f05dc11982c7008e09ac56c8e251af60134176848501161444171873d1102438c961862d061e0c2c17b8343288202ac3fb92a701e23e0c0ce827f09862a8c60042c784d60ae61df82c10856532c5ee4143828657b2135d0d102ee035c1358f1b04524062135c0c1046708cc0bb827308ee00dc008826b25e508ce74c90d102ee0b9404a80d701121fa442b82b921520b9430c861b0c2e1134288823305ca025428887ef228e1fa444c91210fe221fc39e95f90a8a12c42568f1b0e4e01649fe82f90ada111c374945c85731444ae590cb11510a4614880e0856f144417280950fde451c3f48f1b295a3e0c9ba84b325c90abe00890c2855300448594291927215dc822428980120cf47c6427b86ce0c5a139c0111d1909ae2d190b282b74f840ad424b827633f2119d54122d508a60df91dc841b55cc29981f71739044e099811283c323449de41cb804200520c3c47b10e105de03090d880ef17bc01e807727aa0cac197884882e714fc987407785be17bc03b405585ca185c180848718e62afc89b8939129e4114abb866b051254dc02a83ef2615056682281438ffe01e2095c1b31739041e00f90c481c7004486240838f0600bc041812b01c6405c8448419020e109c0a7846f05e207945f882db20b5041e80b820d030d038e095802f0286053c3c1802f0256050c07185b5020e11bc31382f102e614020a1c02f0f06175407185b5020d04ae041812b21b1050601896148257020c071801f21fa03b40088e8a81db00dc09540e3805e40ac041c02f0f06020c071814301da109c0a0814f85e202d60cd852b04e248540648759016a118a0a0c7830ad60bc42358783003e2c3ca26934d0b5a423c7ec8f8702824f9a076c083005e038c0a180ed029e1e0c2b584270eba11ac00f8c3b0e461de48d986550d521acc9c0414f81da1d742358783003e2c3c213856b187503b62d68783003e423c74e841902b23f64295814f02ee0b6404a87ef084e37bc1078211035e4a147c381cb01da4c4439195a7221d03b63c18b41067e2cc462a8c2b074a03b460b41cb98621c8c8d9849e82ef11ac00f8b0f084e0b845fa414f803e423c0ac8fd9083216b43c1817705b202543f78def084e083c0d7857b250a053c59d8c2d067e139c77a417788321e0c21382e117e105668c886fa8287038c2d681ca81c700bc80c8083805e1e0c00f808301c611bc0ac841902861d7421381768287020c0ac80110832038c2d4802f0f06007c0a184272b8222d441c90f11f9a07360cd8b3a839700bc3c181878baa)) (q (ReplayFast.packedGroup 6 0x26c58140ffad0a0c04485856907c903ee04e8aec813f1cf42f793ff013e225422893ba813f526c9ff408580ba07b414c841680f707b403d82c9295500be2d3802e80fb0fc41fa92a480f714c462d406d85e64de4021916f0482082407e8789034e03ec0a6402f837e0d6caf64027802241fa00ac01504b2422c00ac015018209cc2818015817e01b4021802f004e01ec00a823b002a11ec00f80c1020901ee120833700aa1a4c2e8807a802b01b401782410086009c19b80550ba20054349807b88d6189c177916f0e9602149bd8789062e17dc2fa92b706f60d9c8a5833926b100561708f1b012a1fa4890801505ee44948544015812a1fa4316916d224201f42e8824121524ff40d7888321b207247ea81950312471400a809f00f5021e1398e9880db02fc043806d013303041394097832a0ee4a49934e80db01b40438099005e009c02d846b002201543c185d10e9658441bb80110a6e080407f80e9012d03fe01b884d1dd9025e01b80930fd244843f8921b00223c3c6ab90c51f923ddc98e9045060257ac04b81c3038e55dc15295e480db026403640878132021c28140a5855e4382050c0cf011a03d40ba8249014a1f4a04cc01f01420abc06080a100223a3405080ff005e173c060801f0132009c008805529963c3c7e4820d027a084c44190ba81ff00bc2e780c1003e02640ca82af00223a34a65820c814300bc060801f05ea0264050810301fe18b400f8e9b1e3a3f5c7c290ab011200dc04a80cf0e4e01643f6918f0f9d03fe01785cf02ce030400f809905ea009c034801f0a6e080402a842b01fe532c3c18213044e2fbc54e8bfb1736103c2df88eb28f9040e017801f0182026487085cf032a030407fd4cb041a3a62050c62d00824e4c0ec829f01d100be06080bf005d01b63498026805f01b4017801f04e60b8401b884d02a501b6017806d020a09ca017c0c1005d020635486b30bf2020202ac699003e1a5a017c0bf1d3200bc1708f1b003e021c23a90a8805f009c34980bf005e3a64013869905c23c6c02a90a88067532c422402f9d32434417080950fd200dca6e84ab096600bc78e90db033e3e14b028fd6805f073cb0280fe804f009c12c908b004f00cc00f8027005e040c05080bf00223c3c2e2846b0f06038c08a81e503ba514c0f3811f0472137c2cc4115860211ec00880c1022a39b4a108d38822b0c04008837704ed040e019801f004e00bc0608103008602fc08a4103814200440138033017e007c0908e491dda3c2c78985af02050486050802704e60044091904d006e0482091c2dd222d048623d826e814300cc0508027005e02fc019801f0086009c08ac78322de046c12082ef0b9203f41fe827904c6461c09140a1818200cc05f801f1d32021e11990a90012021c87140338182028412c80328143028475680a101ae00cc0088f1108f6041600880371b62337a081c47923f50286171803304e600cc06b80111e1e217c019d08b018200cc05f8f1a806700cc05090ab020a3e1474d848102060b8490887630fd2439c216862d049a11c2082c0a1215600cc8b281039d360b84393876305ee439c244812081433a6401387830066104c171873702fa14dc2b2820100d202543f8859d243621fc45393ef0c7618fc193832307b2186c128828705fa0e1415a884b10a621548f388e7125e1da42dc94750f3500ce0b380270f0606ac0c280331d36434c86d90ab1f0a173c050867d1fad028685580590146532486d819509da06bc11a922925ce072c8c0807a806706140138103020a00cc72f8e970cfa3a1a019c1050826028c0a28033042e1fc43f4811505ee21fc16283ad014104167c08e55027a3cf2081c027020a173c0ca878316ca040c5bc87950f0e2cec5bd821b23024b9a081c1950f06104c59d821b04424b9c0818266820b1e0c3aa84130e6e04120c2c1ab004e1e0c0eb90d3004e1e0c0c281d78082059c9ae4185808206ac0b380271d2a429486780372a3a01643f887e910fe448499593fd1fa206bc895820306760eb40c241cf9f020adc72a41ab804e104c39c85370f0605f63aa810595f22de2013c0c1004e09cc0138105003e02fc662815380223c4c09bcfe926e104160828027055e009c0088e8d006e3784013410584b2009e060908b1d320b84013406f881e0aac18f4027804e0a9c05f8f1b0ec642a202ac76f0b96120415c8095035e1fa40828914804f422c74c802705c202fc87180551e3a1d8c8554055817e438c0368f1b0c2e0b8404a87f10fd2486c48891210b02253c6a68054804f01bc013862d026e01bc01380bf214643a486b90af1d3e3c841728481049e13f209bc62d091202fc3b7928b19460a741878137110608c40d781531a9e35fc6a28cad191e0b9415c41378ede17248698e95210e359c8528f17026e0b94b3b81af0571017e240805e82af08bc747415383be1724293848906fa48b4382831080df009c03780bf091214dc238842f0a5a101431683ff01ce06ac09082f706160c3c0ab81371d3e160c0a941378b92149c3b78137083e23941bf415781ce14dc3578d7f098e1d5caef406f804e172405f806f1f0a39547b38f891ee63af4172876f090218b404a805f0fd101be29b802708e201bc1208489085e18b48b282650b92149c05f817b05b2048417b830b02a61dbc09b8685245a) (q (ReplayFast.packedGroup 6 0x54b47d68b731a2a3d6208cc0a90022046409280eb2105049608c80a9057e0c0409d4119815211ec00082590602049c00482730232104416d95752afa216c42c921b00ea44844599137092e002c102930f1f262dccac3411984e602a4004825918da0c04008847b08220b6caba957d10b6216490d8075224222cc89b8497001608149878f7681d707d49b982dd0fe21fa490d912101d5044601b82852099041e008810700030044861801101ae000478740eb8602411410383228003331400040c7802a028c04fc08f018d01de7d4851d02b10186236852b0249000600080d704e601dc030809f01d6046408895c1116a20e42d5846d21e2586476a40eb813e000413980612b8222ac89081bf29ea0bdc008807704b2049c075409f84e60b2c016407781ae02a404f8077023204460888f2480ef018400480a92b8222ac04f88ad254e47c442188a1111e4ffc00494cb2a4e364403b409f801200b400a80d700c202a4ae088ad111e4ffc25591f10022532c23682e90c7e1cb49e681f7013e3c3a054c1370059027e0df810481330ba4259809e80ef539400682e9035605f449384510c32186c39d8165087101ce23682ed04824b0c316957305ad000601680150002035c01182a904b200440c38f0e80031494000848900e609ca000c0990002038c12c807701ae0b8c008802d007e0bb4ab986931e1e008c008830117ce3f241ae812a80ef035c00886170a4a008c09885c118da02a403b8eed194e32a475d8411035609ac48289070956231488a8dc125ea04d4766407780ee0c04008847908da344c20887152afa5a0c0d9872d1f5a04960cd855e8153004430b8479207a3bec7b285ef03564b8c48089052242231488a892702e6003410280a8800304940088e7b190e322c06b80011c91026604c802c826f0054011413185d20b8c81e412d9166486c84183012ae904863ae81888227448414841118b620b8c430887081fb122412082ed085e10b40bd40b58a620fa2028c24122de03f43c4804f84f64d62016c121016a516c0288b8124b212ac23d80b501ae00440278495115644848f2802d026e173c97a8c6a809f01445c09259095602d401694771a5500b6100825900a22e0492c8031086e013423d808b016a035c008804f055e51aca3485e92bf604c4096849505ee0be415888ab116a44848f28117005a04dc0a0811102250506961904c8227045c25995c319960a0a016c47b006200b4a35801120aa42dc169814c822304cc10084ab0062039c20e819d021603343e987dd02d101ce236842e80a302d4145404f816a516c0a080b504b2035c039804f1b8e014430b813708f205146e2846d0342054c6dd85cf25ea12ac088811282a711b406b808d0a3a21ac0894145870254f2039c0b500e6516a0a0c05104b20c040278e530dd231c4000407384b204dc039947709560044028861702220684236804f259237e2089d2c91b7901ce0288259009e01cc0088e1518ce0e22039c0b501ae013c6e44051816a38f4027c13704b202d4a2d803108f21cd42559371115e47d4459921b115a035c4558141263e013ca358051034211b4924850f0a56317404692c91d91014698f85bb1e49013e36584ab1086207406b8145042a0684a3b8f2d009e4d0c76b404f88da32fc65d84ab006202340ea851d084a187432582ad285601cc0058051009e044c76284af027e1a940ba953902f1044ea2682d90225051665f8cbb04021b2c255881d095a12cc762815d008a06742c4810b1dae033425386150c3a187c34d881103be3bdcaac930080030c04045801108f24dc41d18c5d1ca622cc00080571222585439a89390bda17a4a9a849d106504ee2088216826f34ac05ac0111c3204ec0f2813702a6060c06480110046007c22582f1217e513405a8f7b274a3f3209dc1e504b204dc0a98183019211e40a09371116a20e42f3802308d60044313844b05e248ec0ee944d016a1d343a59203069e109c20882cf002e45dc2aa814517da304c09d82531eb1060e139801f00224314018847903064dc20a9c25903ca07b406480230022007c0a990b71abe0eac0f8812920a907c620882db24b9054e23c81410bce48ec9b888b32436008c00881f1075634540a98d171eb1054e9b888b3243611e40a085e708de00441788b7302a6345c7d641f18022345c82641ed83ca02f40f681e50022007c78990b717024c843068f7a83db09640f280bd002200c423c931f0e6a3c2c25994f71d75079600881371d19077e15682db28560c9c039804f081e051a0eec6272801060e39a88ad0956223c0d0846b0c4e0bc49bb81830c81076e08d916f07da0fe499f4113855a50ac0898072826f004400f81372189075e177811b22de4d041a6824307f2542a0e7c6e70dd219ba0d5c2e91b4d067e255872d032b0ba42f782c683131a4c0254183a42a005c901818328a50616024916f069a0d04221417da99618fa0b3c62707d1055e23681a11c3a51dc36c85c50a4a1224204925102ae11a2033c06707ad054e24988ad254e145caeb84a6829b2c2401880111d22321c6458e4926e2022cb0a8735115a317456091f10a7505162b58210827b4acc486412388da102425185c10c521cbc97a41218022386208fc24505a104569ea91f320890416a65842b020a026c56141058856532c5cd410397ca) (ReplayFast.packedGroup 6 0x67e1c08099856a026408ec073015f088c0ac80312a3a1fb48fa87e911324484172804d0116120439393fd1d0a0bf417c811d0062062c44c82e526624cbc3e894dd087e33841589108813301cc11182b502b2021c0bb92d50062144c0d581a10cfa02bc2e78098815f11b41a74099890200c4026808b25ea0184255872d086a225444688970b3a448444c818b0fce02aca8f8e8523420be418c84cb0c76029c31f407380e60752040c46d28a6067c0304073856a01cc0408015035605640478471006e01649c58ab9044210b40bb408180e600540d5815924221fa4890803700b24e2c9fe8ab9044206bc0bb852b09121704441862d00aa0164240912111324ff489281af05ee08aa039c08700e6029415a8015010202bc0838099042d02be04080af029a02640b440af81020054240805904e612cc04c873d024a4e8c9ef82e30412049c29880af04d21fda0bcc755084e09bc59f4081802a02040d540fb802a06aa040c08102b2005417692c305ee0c3c1858223224a1ff490d80fd05c6104418f80fb054628340fd8ded24d102be9fe81af1eea1d54213856b167d02060408145029a08a40bc4081a5860bdc0409419224902061178285037e02bc99a4073810e00542368081053e0a6402c80730ade0a9400a8299051e0a44051829d037e4e543fb881d27ce084c0cd810308220cf455b8809070901ce23680fd051e0a7423e950900e6012a040c2b5010e00540d5846d0ade02040e685cd039a1e0c025801506fa028c1118411070e0e144fc8060870f561c0fb8104810300fc31682ed25860d0cab9808125f5073600a80a300aa109c2b581cd2b0e07dc5d74385807e028c0cd852b2ae6040c93d8b1700320cf4a818127037e2aea1c0c17704e64fc40d5425b801a096a192d58706490df617182e902490de6580888c86ef18b4176905115f90dce0ef911b046909be39b873d04dd0dc600a812a86c30054131435f8a560fa21adc8c5272d01f602280db00fa065c1d0435985da0904964842f032e05ea1a7d2c904110d3657683fb15650d2606d9495062e0de4266407f8c2e0c04243841105c601fc1f2957d10b621640df81bd23e24484451863b1b124e1c89b8b99127217a402b95a311f2182a1a3c7f7226d044e4518112868b129c3fb942e809f189c177811b22de09049bd83f9009d0cc619880790ffe0caa19fc5ef27fe0ba431e40e18a2e038205ac627080a02d41994339856a002404c80a4814300e4050413585d204d2089c4870225048ea08812280df0b6c03741b5882606d219ac5ad22ad01ce023807286670bbca8c40978c62025a10cc565010507762338218832311bc0ee4171807605c20c0c4850301056e0c8815a82d712cc0b540e1890e038213ec27d26360a02198c4870116185c43793fe865f44941a5432b824a4b340884329a91e226a193c1af250a0e0a192c38304c903bea6b87f4806b00d40774323ac160fcc203410388da0d3c36d86e1279903ae10081b301d60fec08141678a62059a0fec52b03f90c76156810686274b24088400180020efa188c001079d0c1600083588607000456642ff8002361a17ac00121cd0bae00090e285cf00046bb42dd8002323a16bc0011d390b560008d5085a700046a742cf80024072166c0011b190b2e0008cce859300046c242c780023472162c00119fd0afe0008db28577000473242b98002397a15bc0011d3d0ad60008f82855f000468042a9800216f2153c0011c4d0a96000905e853f0004855429d8002436a14cc00120350a460008f84851f0004846428b8002423a142c001210d0a0e0008d3a84f7000474a42798002434a13bc0011acd09ce00090d084df000486b426780023a5a132c001202d098e0008e2284bb0004668425980023e02129c0011f0d09460008dd0849f000472a424d80023e22124c00119a508ee0008f4a84730004666423580023d9a119c0011c5108c600090d4845f0004844422780023fea110c0011fa9085e0009014842b000479e421380023f5a106c0011fb108260008fae840f0004674420380023f4a0fac0011fa107c60008fda83db00046f241e580023f0a0efc0011f7107560008e248357000480c4187800235d20c1c0011af505f600090ac82f30004853417580023dca0b9c0011c2505a6000904a82b30004854415380023a1a0a6c00121490516000907c828300046a9413b800242ba09bc0011c4104c60008e2a825b00046f8412b8002381a093c00120b50496000903e823300048314111800237ea083c0011fdd03b6000905881c700047ad40a9800239ba04fc00120c101460008d1a805b0004649402780023af2011c0011e35004600080151ff50006000801f01c6009c0288037002200b400a847921660a14011402780a200dc008802d002a11e40118027217616acb1c402780a200446ac802d002a008c000846b004e18cc194848b0a4a087c1f480ed0c461cbca8b4051805a009c05d8272804f004478780a90402028c04f8273020e0004013827305e60142083c001004e02a4100802d0146041a028d44d005a009c02180a30002007c02840ed81da431a083c01f00d903aea2c8b92804f041c09281190152004423d802701d60442013c47b288a009a092c0a9024a0464008847b024e04b424b41278b620aa2092c2bb023202a40088001209a)))) (q (q (ReplayFast.packedGroup 6 0x448406f830101fe0cba055c0df000e5a14116802f00fa0a72002c0f1014a037c0558301002a0014026825100b20d845db81ed03264de4088937908de0bc43138ae9001f4c9c9af865c800b037c0558301000e028c0ad8005018e04f2002c0ab05e2056c06f91370fee11bc00a8487011601641828157000a074410a400585b6037c89b87fd24361fdc4218301176e53540c08251001e00141568255077a47b20abc05901560bc40ad846f02ae096209ec13d0411056e0c993790156037c89b87f7108601d4237801505e204240ad8361024e096416d82ad02e1056e06f91370fee121c045851103a2038c16d8e7715cd02ae07880df090e022c11a8371051e0164026846f045e14441b98193081602ac3fb82f103a103c606f8617020a08d402c822f190608bc46780f0820b005406f968512024484966810482af0c1406f848701160d84966814d83a21fda09ec0e300b22edc093411f898a047c35d407d814a01f40d5813d0012037c0a682db044505360a68411044505361118159027f0c045d6413d823a01f40038537014601b406440ef894e3ea203ec08f010e01661118015000e03bc119817300b204f4128834723e204fc0f694e900f904fe40e8075254e00ec2598517019e528a09ec015000e03bc0b980590466022c8b2819d03da145c1a38f6b0b1903be0779321111a2b5c17540ef80620bac0518487259a03bc3fb82b522ca05b411080a50c2e129a091c08f000e3aba08ec08f010d042e02683012aa104260c992150c6d031e023804e811f031c04740c58a22581a047c08f01460312082c94f02e50406a6a8fa881fb1ba4375844705a9039600382f50602449486140df800e0baa06cc01503a9029e00a8232813b0b8492f409985e2069c1e4817a80fb0a9cb42823280e74cc40a64067888a34ca031c049030a018c0eb400782b2007c00386610446029402c8481006e022c172951d29ba247c39387e90d9617a417c8899031610fc74285630936472c05388f7246620fc387869a804b24dc1544007804a007c0038087014a019c039819d002a007c21582c10002532c56d406780e605746b2819d008a17248b28489003e18b407e82ed258609041a1845924a60c3c1858cc31ada16542cd827f0d6658b48b08341050100ce224850c800f00940438073033a011400a801f02ba00cc03e8099014a0054039815d04e605dc0038067019a2dbc110400780e6098c09581ed0222001c2f780cd027a211204cc015003e026414e8279054e084c026940f1f6e060204cc073033a0054139873d0c5a0bb4961824120a20bdc185830f19861ac413f84ab01320274279822e813b0134182873d090a02ac3fb92a70a89026639e84f3025501f60ae819d008a173c26081d9097a0364224855680cf01cc085810909560cec03380090bde4ffc16f82ad0611019e09281df06f24ffa003c1110bde04ac16f810b021212ac19d93ff112a211c000800680bf098c0f681c92c2d00ce039815d0b1212ec022819d01b64dac6b28015014600cc232836906d60d9c9a786bb048a019a019c073008a05740ce80db26d607646b2801f0c5a4d3c96192c90eae0c2c22a845902b64afc3768cf1043a086c90e8054804b007c0128087014a027403e807318da02642e3876f044609cc31680331202017c0ac409d80fa01cc636809d042609e414f80df0531027663681ab0912039404e835881cb039417181010e7a0dda080c2e30822028c0fa81b305da0d32072c1df028a0a1406fc48100b203947db8344813306ac06f82e3028a0264142407d80e60404215945b0a62036c0cb818d008a31b40b0936b021201f45519593023a0294a658104823b171c3b787c2820b0c441378c34820301cc0cb80a306a2516c244956308b6512c0f481ef0a62036c0cb818d008a31b40b083b702be4dac03e8aa3020201542e3876f2496151a080ccf12ca20dfc92b82970202450c15040df862205e204cc1df2146529c9ed8668804b15e400f80990146021c064802501be0a7414c8213051e07e413c40df835605dc01280df0452549c5b481de81bf121405181f7064a0a1420882e32afa0bdc9618104804b01cc1db84ab004a0a7414c828f04f206fc2d381e11ab5009603983b70956028c0cb8351008a047415782170e7a065408382ed0bbe090406f8024823b05dc03983b7095609cc11493df015f01640a2409980e6130404c80870346516c0b0938f00aa072c2e6855d0f5a142204cc0a300e6130404c808728b6058411081ab00961e0ca26846d03460564086833b05b2529c3fb87f910f622742b1860303ba158439680a186220f6204cc0f703fa0afa039c01f014a0ad403980af00e6026408e81230b9205649f184890141048e9f181aa823b0474091815702a5048e13985c9091200c40cf8086823b1224026811d2242447413985250b820acc928834b02a64e6409181e4823b1f7c92381aa81434c8444688991d0a1324240843f112e1f9c4498bc300620134045818b223a44842598565294a4ff489295f523420474a59850f038e070c143813f019e1864050883d047a4c220abc2d302ae05320cfc52528ee52946b4411da7fa44949c191b52341026615a811d056a05dc0cf809900e6088c04382730a22073488d8220839b12cc0c982e30e7a0ed419c85e7008e0bb4120827d15e1) (q (ReplayFast.packedGroup 6 0x42c3ae856500d900460028273001a04740088565002e001c051802f01ee0a2c0ef8617015e503a008c011001a005c0038005011e0b5c13d82bf2726005415c803d057500460068007000a028c0088137019208cc23681a3098205742c48058802300340028015002206fc19382168023003400c80392726004201cc019001a00fc0d18038807f005c0038005046200f40fa40398146159400a81f7002e18cc0038693158d006600b8015001a001c0028217059e583403b4011800a001c0228230801b00141398017023a003415a8007009600fc00c82cf0c2e01e4ab982d9002200e402f83110e5a17340304019837e012c00b800d023a0ad42428565000e01d46d482ff05161044171957d05ee00641068453129a4f4c402884110f204d404f4019802e001c14582e3082200fc23680a3033614acab992c924f6027c0818019067a2adc751802880eb0ad40df811d002e0034242861708a601d4022846d03be58640924045808a005a03ac0170c2e01d408a81de80eb0ba41238075020617341888427005101e62428565064a4c0c7d44075a5ea0184255872d067d012e0068572808b0c04022400d801a088a017c0c10255003600b86330aca001c006802f0242012a02cc015090a005c04581ed0a3a21ac189404b802e24e448987ff00b100be003800d056a029c88d820c801b04742b28017000e18cc0c98075002a1a54006804b005e11b42e794532c2212ac396807901024b2404f4079802a00bc2368017009b09ac027402f802e001c002802e801b351400b84850c6600141b882852146013423685cf28a6584425c84bf0e5a0034904939f03cd003600b80070516185c002828505061fdc3fe91f1122218ec00682d905ee025c08f402f846204dc30b802e80eb15943c1801700db001c3198188809f005c17192c9009d017e00b968302262402027c017000e027c19591f32d050116a0c95ec807b14740a14039802e4b64089885880530cf458b809b17d1003e0078bb8802f047402280a5008e11bc0038247014600e4178862726ee09c400b80c905a20bdc7d9831706f600a414580a7007a0134156835f08e60b6c69740298c4e0bc49bb801705a2028c0038fb3062e0decac282f708de09c40648029242a504c24385cf007a14ac9a7961128a648a408485e10e5e06bc2c380ad0c8a00043fc808323ea4684098403d8b9e189c1789377002e504c237803d2406475a01cc04f0336068c003803904a608d410a848706020b6c20881b32af900e6027819b000e00e410681df05b6104409f81e480730cf401c82470346015c31382f1009e066c0d0846f014606cc02f8075172a01b45d18311079a1d2c5d44075800e028c1ae8b5d046e4ba40a2406d884e0fec3a5865d175258bc1e394731741017e16d8411172a0fec5f44057a6be4c9c0c8404f8336068c0d08007059e08ec1138fa900720cf418082db019e535413285250696253c3fb8075047e04fc25594290621011600480a5011e021c0228047800a09ca022c2f3008e513400380a3009d00f6359862f198500be3ae810a800b023c0028086801b185c931400581be00341808005090e00f40178045289606bc2c280ac808b00bc00680df2d0a041407f890102260992017c03d005e0054002800d008a037c5b982a702ba4b3494687f7095624f2017c005007a01f400680df16e60a740178298807b003406f803d2d0a041407f890101c23ea201ec07d007a037c0068301000a001c29b80a3053a080c17894fd044a0674036832503ee099402b841105b62e5c19180ea807b003406f80590fee47c401e805f2d0a084a02fc007007a159406f800d00b21fec46e8487039203140c4403d81be003401e805986024b34822936d03da00541c1403d807a0cb41d6800d01be001401786330a221594180804501ce121c00380a30fee1ff43fd92a7103a486c46e8059039224341d780c5019a035406994f703ee0bc408d80c904ae0a6c02b81612c160c5c16d806f01de2e5c2008a93028e0f045cf880f0a8a12c40594059808a016201ec00d01be001401785110602011401e818100b350f47d4403d8aca002c026805f002a0402006c00501be121c003853701460034147807d16e60bc4a7e822f060a077c112819d07062534008806d0876210446785a7024a083c01e84b70e5a0f041e583cd032206042f3825a801b0a0c6a28005008a037c00380a30c2e1cf400681df032e016411380c901ca0edc11784ab06920cfc2ef812480b300140cb80db01be185c1418d45008a121c0459165002a05741b8822f251a4dac0268511095612ec26292a106621ffc97092ba801b037c30b800d06e20164026940f045d003606f82270a2e185c243834500f2002c4129100800b00340638125000a089c11a80ab0c6601f4117846f01be121c04582f101964e540058306819714440a640c7801a00141138235015618cc03e822f019604ac0038537014601b2006c0ab0c66001400380a3001a031c02bc0df020e00bc03e8126801b02ac00281ab01be18cc01780f101be0c04006911510ba55d2006c039067a104416d80df0602121caba957d10b621640d981bd037221ec89088a307b20f4489b81cf0e620cb41d9800d00ae21dc12a82ab107503c603e825881570014055822281cb549c64188ce815702ac480912101ca) (ReplayFast.packedGroup 6 0x2e245e88bcf0552238c47091a3104e09d41a98355000900f601c802903c6172c3c180bf0402159427584ef00020b045c48a9717a22f3c08b82a911c623844098827162600145e28353231a04ba01cc03903c6172c2cc87710916235c05f803d15061c14224850a807b0bdc00bc0bd017e00a40008009002e021a01cc1e30b9616643b8848b11ae0552014c029017a12ac019c929010d00a606b8029016245ba014c0d72a2e00cc01482768067078c2e588d70072122c22c9583007a135c05f8d3302aa242438280328073035c245803902ce0cca01ec1e30b96122c2cb8459016a035a01dc01d017e122c0ea82c9040e023405e82d305ba00ac04887e91f3e02d46bf4029817a10a416e8049265a0b2a010c13b056e046499890a2801f002c05d803c8017008400880bb05e2090c01d8057001e080400580410052189c008846f091610cc04c83e88053104400c802901c6082412581268053104400c8201055a0b6c014821504b206dc0218bbb172e559448182bc808749140fd80f9170500a6100833d005249145dc4041803204940ef8285046a112c1ef822f2bfe201201dc627002211bc315400f802202f400882f10c4e02ec2378227047604b4083803b067a0b6c160800e80432dcc010403b863a089a010c46f0076004405e80bb007e015c1608001035611240108289178900fe0088183025100ee00880bd029d00e6245821e804f014c01884110fc601c200cc1d5004e088c00c82e1010d009e00c80390956537404340218022008401d80bb004d00ee05d800c8043002c01d8021010e12ccaf781768043002c01080d68077035c12794830fde451c0108259277a12ac01c800c804f33ec0ea40218916059a005c00b0022008400e82528043088401084b30442035c00f80bb00760b5a010ccdb03a9002e11082b5004e0754330800b0956008401dc03b0a2e520c49094c70fda08141ad4021804e00840ea402780d2336c0068026807b039c0064005800a074a013c005004d00e600580378022007600f80d6801700540d5801100ba006400e8015001606b40d480850446008417080db00820584087833b00d209cc20880950fe21fbc90d887f1bde0f441ec871102ee0eb420882e1035205bc0d680e70b4e356c10881af038206ec69b83b308be21dc05c881305ee05241c8831e80170044011801d00160064008801501ce069429580d7285200be02a808303fd002e00a81ab003a0064005802f049e066415c402f803a002c00c80350022005402e8039034a00bc0718043048205fa017c01504460074a4187ef1bde00bc12c800b006e1fc4453921b003200d40d2852b04ba08e42089429049a16b43ae833501e61ccc69c80c304221e6c17d82ab0ce100e60cc8220806f094c0cc820c80170bac00c800b0fd2520c043400b804200bc01a94830fde37bc0bb8899223a006400a801d02de0694020822308224ed41ab815121e2033400583ad02661684087811b2b2614247d08158806b035c008402f8022008e22580d680430064043401d8032021c010824704460b8401b801d0022024c3f6915b118a1fc443f884701ae016c0118273005e0cf40da817109664a0c07a8b190be217ac06893272b262d645ab87310dca58ec339402f803a0ad2011c01101ae189c11182e1006e007400a80930fde37bc3f888a708d6112c011823b04a60964017872d0e960cd4126402fa7ca15741af85a121e20852011c2230022035c170803701261fc443f87e9004211ac3f78def0fda231490d805d067a008c9f2855d0ac20d7c2d0850f005e356c0d7820b017100be19e911d006e004406b805b0112005402e8069058a0b3c1328483084a3ea441f92eb019e08fc30e81af038a00d420d80b910220bdc037814a80470054396874b0141008600880d704460b8400e802104a6027c177802315e212cc1394023a2de02dc0ed402184460b8401b801d0022005404987ef228e1fb446287e9223a1fc445380d70032008408380e3004609cc259933502d62bc4093807b0411008e235844b024e4f9c104852b0ac21cb43a583350231008600880d704460b8400e916f05de0ad457884b3016e076c139401d8032021c88c822100d20074139822305c200dc008809302c204349c88021019a1fa488e80fb0822035c0738015295e06c41708037067634441d6811b03d6564c1868e63150a2cd43698b3c803b00540d5801101ae006488c9391019a112c00e826705724ed488e882f036e00640798295056d007600880d722324e44066844b006e008c0f98295003a07c2011c01101ae00442258176803b015404140198176004200bd153044500460028022801b003406b81d50356004400b82490252038a00bc46f0c4e2dcc315800880230044169817502a605040b48de300c50046043801f0112016c91b89290d561fa43f684ad0962179c44c91f5225257d41518139002e12d412e801104a5005e44c84b1095a0b1c04f801191b211fcaa78917107e572c302851501b900360d581d50446104416d8159055a1f8c8974007803a07aa002c047023a037c002846d0446005c00380c1034251dc70e84ab0e5a0132003c0df0356088c03f8016800b05dc0178223002201a40068007000a028c00c823108da068c26080c92bc203a4324872d048e013a017c1230033004411180170c2e))) (q (ReplayFast.packedGroup 5 0x11fcab887e90fda22648fa915b2a3e5224afa84350bca175c09c86cb274e10940b24007806e0064111809d0446001401a805b0356006400885370056039c3f887e90fda21fc44c91f522b644a4afa84350bca0a8c09984ab0bce1b2ca4b914d000e0cec20882e111160f6468894892a3e1c442eb81648023001400c806901ce00341394005806a006c0ae80350002007c445801503aa00c400b804900a6174c00e84490a1a141c38284c903960044220889b111e001421b401d895600d4a7b8032803700040174017802a0754111803529ee0024998808680230a4c161400f801e0042006c00d0021004e0318010800f4b1c00840058bce12d2000c011017a021c00e8005017e075406b800107fa001c145817d2662046c04f400784460b8401180bf03aa497c3f889112436001406b8013002e02fc0ea8005003a00041fe875b0236006c17b80071a65006e336832108fe4b2a00bc05b00421ce409d40138036008c05f81d524be007400280d70b9200041fe86ef002e078c245805b004204ec01295b90052046c3ba816900260ab40334021889a1fb48ad87e9113200ac0298437266210d407e9220803702fc0ea801d000a035c00083fd0036046c010401b80021d6c01180bf03aa022492f87ed22b61fc445389110fd200ac00d847f265e10d441f866d063614e43cc401b83c60004002801d07fa008c05f81d501ae497c3f8921b0b921bbc00b848b004a56e40148775002634cc17b837480271fbc8a387f12436006c009826d031e079428b8545095612cc0ba8163089e05a2014c3fd0ef6493c2008006804b0074002800107fa119c297877b249e10045774023804a008c05e827a804b00941428371003a4864264828b00520512012c0bf03aa00940118072804b001400e800107fa008c01240298652245a012cae501d900060028055017e00a400080248053035c2e4930503c659dc00b846711ae0c54994402595ea078c2e493050a5e1a0c05f8005040215941608b8f17b22f8c0148be111122f1c01c82a9004a238c5e491a3280a53ac1b2917d17bd00e63c591e117bd00a63c3826129f20aa200bc005003a02fc0f1836306da0dbc35b83371a8a327c3bd8af51afa0b3413b85c9060659dc01d82bd00a20ab45ec8be30f1e108c5e6400585ce00e401e84e109ae138c01481e30b96235c3c1801d017e08042b280010582005c17b8d3300ca1844916800505522e2c5ed8bd715320fac3728395051a045c0c38e88800b238c47091a3104e01040028355022e1bfc54d404195222e1c5c8838d0dfd00161f58004807b00a42e58783017e078c1008565007a0004160844917a6) (q (ReplayFast.packedGroup 3 0x1404382e1000a021c01580010956474c92f4001800250a402a400180020804001800c8003000423580030446002c0d58087000e0b8412f8009001e0362000c74b000207fa007d25f0fda23148fa87f1108e0cf4035942a8003086400c8003001649d40008176801b002c93a8018800f000c15a40058016000e0ac8223000a06ac0018019055a0b6c0134003806a003c001803f000a0064003806901ce003413d4003806a001c5ad802d05ba000c009400f800e0014054800f29fa068c0764007800a006403480e7000e088c0089331001a03b2008c223000e00140d580e70a6e00640158089006a016c998801f013e) (ReplayFast.packedGroup 1 0x600d40058001010e4cb4003400184e600d4000852b0a520ccc1118005010e0b8400c8007001e0022000c0190446)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39304 : (runProg 6 (evenMask 217) (s39304,get4 s39304 0) p39304).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3902 := (m.poolC true [13] [4, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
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
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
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
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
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
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [51] [24, 58] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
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
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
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
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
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
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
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
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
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
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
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
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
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
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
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
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h14 h30 h34 h36 h38 h52 h56 h72 h85 h88 h94 h98 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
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
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s39304 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3403,(R (R (R Z7430 u52 52) u88 88) u116 116),(R u1 Z3 1)⟩,⟨Z777,Z4464,Z777,Z777⟩,⟨(R u91 Z1597 91),(R Z5504 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2593 u98 98) u116 116),(R (R Z6802 u52 52) u116 116),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩⟩,⟨⟨(R u72 Z184 72),Z3604,(R (R Z7655 u88 88) u99 99),(R u72 Z184 72)⟩,⟨Z934,Z4732,Z934,Z934⟩,⟨(R u37 Z1971 37),Z6038,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2850,(R Z6977 u88 88),Z2850,Z2850⟩⟩,⟨⟨Z498,Z3810,Z7846,Z498⟩,⟨Z1158,(R Z5103 u14 14),Z1158,Z1158⟩,⟨(R u108 Z2268 108),(R Z6320 u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u108 Z3090 108),(R Z7113 u88 88),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z654,(R Z4144 u14 14),Z654,Z654⟩,⟨Z1394,(R Z5192 u14 14),Z1394,Z1394⟩,⟨Z2407,(R Z6619 u104 104),Z2407,Z2407⟩,⟨Z3263,(R Z7267 u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3446,Z7474,(R u65 Z31 65)⟩,⟨(R u72 Z814 72),Z4536,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R (R Z1653 u88 88) u94 94),(R Z5671 u36 36),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u101 Z2729 101),(R Z6857 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z298 u69 69),Z3663,(R (R (R Z7683 u52 52) u88 88) u116 116),(R Z298 u69 69)⟩,⟨Z985,Z4983,Z985,Z985⟩,⟨(R u121 Z2100 121),Z6112,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2925 57),(R (R Z7023 u52 52) u116 116),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u91 Z544 91),Z3854,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5127 u14 14),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u37 Z2296 37),Z6377,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3138 121),(R Z7151 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z712,Z4220,Z712,Z712⟩,⟨(R u91 Z1426 91),Z5235,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2435,(R (R Z6689 u52 52) u116 116),Z2435,Z2435⟩,⟨Z3294,(R Z7295 u88 88),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3488,(R Z7506 u88 88),(R u65 Z63 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4596,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R Z5770 u36 36) u56 56),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2781,(R (R Z6880 u52 52) u116 116),Z2781,Z2781⟩⟩,⟨⟨(R u72 Z390 72),Z3716,(R Z7790 u99 99),(R u72 Z390 72)⟩,⟨(R (R Z1038 u88 88) u116 116),(R Z5066 u14 14),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u108 Z2156 108),Z6163,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 Z2948 57),Z7048,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z582,Z3882,Z582,Z582⟩,⟨Z1347,(R Z5147 u14 14),Z1347,Z1347⟩,⟨(R (R Z2351 u14 14) u38 38),(R Z6473 u88 88),(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,⟨Z3186,Z7185,Z3186,Z3186⟩⟩,⟨⟨Z734,Z4292,Z734,Z734⟩,⟨(R u30 Z1504 30),Z5340,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u108 Z2462 108),(R Z6739 u99 99),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3312,(R Z7341 u88 88),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3551,(R Z7544 u104 104),(R u65 Z117 65)⟩,⟨Z911,Z4664,Z911,Z911⟩,⟨(R u101 Z1896 101),Z5973,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2806,(R (R Z6928 u52 52) u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z447 65),Z3758,(R (R (R Z7812 u52 52) u104 104) u116 116),(R u65 Z447 65)⟩,⟨(R u30 Z1109 30),(R Z5085 u14 14),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u108 Z2252 108),Z6237,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2982 121),Z7076,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u108 Z606 108),Z4080,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u27 Z1377 27),(R Z5171 u14 14),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2380,(R Z6598 u99 99),Z2380,Z2380⟩,⟨Z3232,Z7212,Z3232,Z3232⟩⟩,⟨⟨Z758,Z4380,Z758,Z758⟩,⟨(R u27 Z1559 27),(R Z5413 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2523 121),(R Z6767 u88 88),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3352,(R (R Z7388 u52 52) u116 116),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3415,(R Z7455 u99 99),(R u1 Z8 1)⟩,⟨Z796,Z4480,Z796,Z796⟩,⟨(R u30 Z1609 30),(R Z5550 u36 36),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R Z2616 u52 52),(R Z6823 u88 88),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3619,(R (R Z7662 u88 88) u104 104),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u27 Z945 27),(R Z4916 u14 14),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1998 101),(R Z6066 u99 99),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2855,(R Z7003 u99 99),Z2855,Z2855⟩⟩,⟨⟨Z506,Z3816,Z506,Z506⟩,⟨(R u85 Z1186 85),(R Z5108 u14 14),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2272 108),(R (R Z6334 u52 52) u116 116),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3105,(R (R Z7137 u99 99) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R Z666 u69 69),(R Z4160 u14 14),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1398 27),(R Z5198 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2418,(R Z6624 u104 104),Z2418,Z2418⟩,⟨Z3268,(R Z7271 u104 104),Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z35,Z3463,Z7478,Z35⟩,⟨(R u72 Z818 72),Z4552,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R Z1657 u88 88),(R Z5721 u56 56),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u101 Z2738 101),(R Z6861 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z322 u8 8),Z3670,(R (R (R (R Z7772 u52 52) u99 99) u104 104) u116 116),(R Z322 u8 8)⟩,⟨Z995,Z4996,Z995,Z995⟩,⟨Z2112,(R Z6135 u99 99),Z2112,Z2112⟩,⟨(R u121 Z2931 121),Z7029,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z554 91),Z3861,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1254,(R Z5133 u14 14),Z1254,Z1254⟩,⟨(R u101 Z2310 101),(R (R Z6385 u52 52) u116 116),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3150 121),Z7161,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z721 u94 94),Z4236,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u91 Z1430 91),Z5245,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2443,(R (R Z6693 u52 52) u116 116),Z2443,Z2443⟩,⟨Z3299,(R (R Z7303 u52 52) u116 116),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3496,(R Z7510 u88 88),(R u65 Z69 65)⟩,⟨Z885,Z4612,Z885,Z885⟩,⟨(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116),(R (R Z5785 u36 36) u56 56),(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116),(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116)⟩,⟨Z2792,(R Z6892 u99 99),Z2792,Z2792⟩⟩,⟨⟨(R (R (R u72 Z404 72) u88 88) u104 104),Z3722,(R Z7794 u99 99),(R (R (R u72 Z404 72) u88 88) u104 104)⟩,⟨(R u85 Z1070 85),(R Z5070 u14 14),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2170,(R Z6187 u88 88),Z2170,Z2170⟩,⟨(R u57 Z2952 57),Z7054,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z589 u44 44),Z3886,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1355 u94 94),(R (R (R Z5153 u14 14) u36 36) u56 56),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2358,(R (R (R Z6480 u52 52) u88 88) u116 116),Z2358,Z2358⟩,⟨Z3196,(R Z7193 u99 99),Z3196,Z3196⟩⟩,⟨⟨Z739,Z4312,Z739,Z739⟩,⟨(R u30 Z1511 30),(R Z5359 u56 56),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R u108 Z2468 108),(R (R Z6744 u52 52) u116 116),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3316,(R (R (R Z7366 u52 52) u99 99) u116 116),Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z141,Z3572,Z7554,Z141⟩,⟨Z920,(R Z4680 u56 56),Z920,Z920⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5997 u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R Z2827 u56 56),(R (R Z6942 u52 52) u116 116),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z463,Z3763,(R Z7816 u104 104),Z463⟩,⟨(R u30 Z1113 30),(R Z5089 u14 14),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u108 Z2256 108),(R Z6262 u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7081,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u108 Z610 108),Z4096,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1381 91),(R Z5176 u14 14),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2387,(R Z6607 u104 104),Z2387,Z2387⟩,⟨Z3237,(R Z7232 u88 88),Z3237,Z3237⟩⟩,⟨⟨Z763,Z4396,Z763,Z763⟩,⟨(R u27 Z1566 27),Z5432,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u34 Z2547 34),(R (R Z6775 u52 52) u116 116),(R u34 Z2547 34),(R u34 Z2547 34)⟩,⟨Z3372,Z7395,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3433,(R Z7459 u99 99),(R (R u1 Z18 1) u33 33)⟩,⟨(R (R Z803 u8 8) u14 14),Z4504,(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R u30 Z1620 30),Z5600,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z6827 u88 88),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z3635,(R Z7673 u88 88),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨(R u91 Z967 91),Z4921,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z6071 u104 104),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2887,(R Z7007 u99 99),Z2887,Z2887⟩⟩,⟨⟨Z510,Z3824,Z510,Z510⟩,⟨(R u85 Z1190 85),(R Z5113 u14 14),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z2278 37),Z6345,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3112 57),(R Z7142 u99 99),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z698,(R Z4180 u14 14),Z698,Z698⟩,⟨(R u27 Z1402 27),Z5205,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2427,(R (R Z6657 u52 52) u116 116),Z2427,Z2427⟩,⟨Z3276,Z7281,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3470,Z7482,(R u34 (R u1 Z39 1) 34)⟩,⟨Z822,(R Z4568 u36 36),Z822,Z822⟩,⟨(R u34 Z1732 34),Z5737,(R u34 Z1732 34),(R u34 Z1732 34)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6871,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u72 Z332 72),Z3692,(R Z7782 u99 99),(R u72 Z332 72)⟩,⟨Z1006,(R Z5057 u14 14),Z1006,Z1006⟩,⟨(R u34 Z2134 34),(R Z6140 u104 104),(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨(R u121 Z2935 121),(R (R Z7033 u52 52) u116 116),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z560,Z3866,Z560,Z560⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5137 u14 14),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2317 101),Z6394,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u30 Z3168 30),Z7166,(R u30 Z3168 30),(R u30 Z3168 30)⟩⟩,⟨⟨Z725,Z4252,Z725,Z725⟩,⟨(R u30 Z1457 30),(R (R Z5273 u36 36) u56 56),(R u30 Z1457 30),(R u30 Z1457 30)⟩,⟨Z2450,(R Z6722 u99 99),Z2450,Z2450⟩,⟨Z3304,Z7314,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3512,(R (R (R Z7535 u52 52) u99 99) u116 116),(R u1 Z91 1)⟩,⟨Z898,Z4632,Z898,Z898⟩,⟨(R u37 Z1885 37),(R Z5847 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2797,Z6899,Z2797,Z2797⟩⟩,⟨⟨(R u1 Z415 1),Z3743,(R (R (R Z7804 u52 52) u104 104) u116 116),(R u1 Z415 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5075 u14 14),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R Z2194 u44 44),(R Z6203 u104 104),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2974 121),Z7062,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u108 Z595 108),(R Z3902 u14 14),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1362 27),(R Z5158 u14 14),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2368,(R (R Z6571 u99 99) u104 104),Z2368,Z2368⟩,⟨(R Z3206 u94 94),(R (R Z7198 u52 52) u116 116),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z747,(R Z4332 u36 36),Z747,Z747⟩,⟨(R u30 (R Z1521 u14 14) 30),(R Z5375 u36 36),(R u30 (R Z1521 u14 14) 30),(R u30 (R Z1521 u14 14) 30)⟩,⟨Z2477,(R Z6756 u104 104),Z2477,Z2477⟩,⟨Z3322,(R Z7371 u104 104),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3578,Z7558,(R (R Z164 u8 8) u36 36)⟩,⟨Z926,Z4700,Z926,Z926⟩,⟨(R (R Z1957 u98 98) u104 104),(R (R Z6013 u52 52) u116 116),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2834,Z6953,Z2834,Z2834⟩⟩,⟨⟨(R Z481 u14 14),Z3780,Z7836,(R Z481 u14 14)⟩,⟨(R u85 Z1131 85),(R Z5093 u14 14),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u108 Z2260 108),(R (R Z6280 u52 52) u116 116),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7089,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z630,Z4112,Z630,Z630⟩,⟨(R u91 Z1385 91),(R Z5181 u14 14),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2392,(R Z6611 u104 104),Z2392,Z2392⟩,⟨Z3247,(R Z7236 u88 88),Z3247,Z3247⟩⟩,⟨⟨Z768,Z4424,Z768,Z768⟩,⟨(R u91 Z1580 91),(R Z5460 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u34 Z2561 34),(R Z6785 u104 104),(R u34 Z2561 34),(R u34 Z2561 34)⟩,⟨Z3378,Z7405,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3439,(R (R (R Z7464 u52 52) u104 104) u116 116),(R u65 Z23 65)⟩,⟨(R u72 Z808 72),Z4520,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1626,(R Z5616 u36 36),Z1626,Z1626⟩,⟨(R u37 Z2706 37),(R (R (R Z6852 u52 52) u99 99) u116 116),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u72 Z285 72),Z3642,(R (R (R Z7678 u52 52) u88 88) u116 116),(R u72 Z285 72)⟩,⟨(R u91 Z977 91),Z4945,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z6086 u52 52) u116 116),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z7012 u52 52) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u27 Z522 27),Z3835,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1202,(R Z5118 u14 14),Z1202,Z1202⟩,⟨(R u37 Z2287 37),(R Z6369 u104 104),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z3123 57),(R Z7147 u104 104),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z704,Z4196,Z704,Z704⟩,⟨(R u91 Z1422 91),Z5215,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2431,Z6664,Z2431,Z2431⟩,⟨(R Z3288 u56 56),(R (R Z7288 u52 52) u116 116),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3475,Z7486,(R u1 Z43 1)⟩,⟨(R u1 Z833 1),(R Z4580 u36 36),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u36 36),(R Z5748 u56 56),(R (R u34 (R Z1736 u33 33) 34) u36 36),(R (R u34 (R Z1736 u33 33) 34) u36 36)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6876,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R Z352 u69 69),Z3708,(R Z7786 u99 99),(R Z352 u69 69)⟩,⟨Z1018,(R Z5061 u14 14),Z1018,Z1018⟩,⟨(R u108 Z2144 108),(R (R Z6156 u52 52) u116 116),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2943 121),(R Z7041 u88 88),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z570,Z3875,Z570,Z570⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5141 u14 14),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2330,(R (R Z6462 u88 88) u104 104),Z2330,Z2330⟩,⟨(R u30 Z3174 30),Z7174,(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨Z729,(R Z4276 u36 36),Z729,Z729⟩,⟨(R u85 Z1493 85),Z5314,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R Z2457 u44 44),Z6731,(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨Z3308,(R (R Z7335 u88 88) u104 104),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3545,(R Z7540 u104 104),(R u1 Z101 1)⟩,⟨Z906,Z4648,Z906,Z906⟩,⟨(R u101 Z1891 101),(R Z5871 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2802,(R (R Z6913 u52 52) u116 116),Z2802,Z2802⟩⟩,⟨⟨(R u65 Z434 65),Z3749,(R (R (R Z7808 u52 52) u104 104) u116 116),(R u65 Z434 65)⟩,⟨Z1095,(R Z5081 u14 14),Z1095,Z1095⟩,⟨Z2209,Z6221,Z2209,Z2209⟩,⟨(R u121 Z2978 121),Z7066,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z602,Z4056,Z602,Z602⟩,⟨(R u27 Z1368 27),(R Z5163 u14 14),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2376,(R (R (R Z6588 u52 52) u99 99) u116 116),Z2376,Z2376⟩,⟨(R Z3210 u94 94),(R Z7206 u99 99),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z752,(R Z4356 u56 56),Z752,Z752⟩,⟨(R u30 (R Z1526 u14 14) 30),(R Z5399 u56 56),(R u30 (R Z1526 u14 14) 30),(R u30 (R Z1526 u14 14) 30)⟩,⟨(R u57 Z2493 57),Z6761,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3340,(R Z7375 u104 104),Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3598,(R (R Z7563 u52 52) u116 116),(R u72 Z173 72)⟩,⟨Z930,(R Z4716 u56 56),Z930,Z930⟩,⟨(R u37 Z1961 37),Z6019,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2841,Z6957,Z2841,Z2841⟩⟩,⟨⟨Z488,Z3787,Z7840,Z488⟩,⟨Z1154,(R (R Z5098 u14 14) u56 56),Z1154,Z1154⟩,⟨(R u108 Z2264 108),(R Z6313 u99 99),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R Z3074 u52 52),Z7093,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R Z643 u14 14),(R Z4128 u14 14),(R Z643 u14 14),(R Z643 u14 14)⟩,⟨(R u91 Z1390 91),(R (R Z5188 u14 14) u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2399,(R (R (R Z6615 u52 52) u104 104) u116 116),Z2399,Z2399⟩,⟨Z3258,(R Z7262 u99 99),Z3258,Z3258⟩⟩,⟨⟨Z773,Z4444,Z773,Z773⟩,⟨(R u91 Z1590 91),(R Z5472 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2588 u98 98) u116 116),(R Z6797 u99 99),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3385,Z7409,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3408,(R Z7431 u88 88),(R u1 Z4 1)⟩,⟨Z783,Z4468,Z783,Z783⟩,⟨(R u91 Z1598 91),Z5526,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2594,Z6804,Z2594,Z2594⟩⟩,⟨⟨(R u72 Z185 72),Z3613,(R (R (R (R Z7656 u52 52) u88 88) u99 99) u116 116),(R u72 Z185 72)⟩,⟨Z935,(R Z4905 u14 14),Z935,Z935⟩,⟨(R u37 Z1972 37),Z6042,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2852,(R (R (R Z6978 u52 52) u88 88) u116 116),Z2852,Z2852⟩⟩,⟨⟨Z499,Z3811,Z7848,Z499⟩,⟨Z1167,(R Z5104 u14 14),Z1167,Z1167⟩,⟨(R u108 Z2269 108),Z6325,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u108 Z3094 108),(R (R (R Z7114 u52 52) u88 88) u116 116),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z656,(R Z4148 u14 14),Z656,Z656⟩,⟨(R u27 Z1395 27),Z5193,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2411,(R Z6621 u104 104),Z2411,Z2411⟩,⟨Z3264,(R (R (R Z7268 u52 52) u104 104) u116 116),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3447,(R (R Z7475 u52 52) u116 116),(R u65 Z32 65)⟩,⟨Z815,(R Z4540 u56 56),Z815,Z815⟩,⟨(R (R Z1654 u88 88) u94 94),Z5695,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u101 Z2732 101),(R Z6858 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z300,Z3665,(R (R (R Z7684 u52 52) u88 88) u116 116),Z300⟩,⟨Z989,Z4985,Z989,Z989⟩,⟨(R u121 Z2102 121),Z6114,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2926 57),Z7024,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u91 Z546 91),Z3858,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5129 u14 14),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2299,Z6380,Z2299,Z2299⟩,⟨(R u121 Z3142 121),Z7158,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z715,Z4224,Z715,Z715⟩,⟨(R u91 Z1427 91),Z5236,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2437,(R (R Z6690 u52 52) u116 116),Z2437,Z2437⟩,⟨Z3295,(R Z7298 u99 99),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3489,(R Z7507 u88 88),(R u65 Z64 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4600,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z5773 u36 36),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2784,Z6881,Z2784,Z2784⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z3718,(R (R (R Z7791 u52 52) u99 99) u116 116),(R (R u72 Z400 72) u88 88)⟩,⟨(R (R Z1040 u88 88) u116 116),(R Z5067 u14 14),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u108 Z2159 108),Z6173,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z2949 57),(R (R Z7049 u52 52) u116 116),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z586,Z3883,Z586,Z586⟩,⟨Z1348,(R (R Z5148 u14 14) u36 36),Z1348,Z1348⟩,⟨(R (R Z2353 u14 14) u38 38),(R (R (R Z6477 u52 52) u88 88) u116 116),(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,⟨Z3187,Z7186,Z3187,Z3187⟩⟩,⟨⟨Z735,(R Z4300 u56 56),Z735,Z735⟩,⟨(R u30 Z1505 30),Z5341,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2464,(R Z6740 u104 104),Z2464,Z2464⟩,⟨Z3313,(R (R Z7362 u99 99) u104 104),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3563,(R Z7545 u104 104),(R u65 Z125 65)⟩,⟨Z913,Z4668,Z913,Z913⟩,⟨(R u101 Z1898 101),Z5975,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2817,(R Z6937 u99 99),Z2817,Z2817⟩⟩,⟨⟨(R u65 Z450 65),Z3760,(R (R (R Z7813 u52 52) u104 104) u116 116),(R u65 Z450 65)⟩,⟨(R u30 Z1110 30),(R Z5086 u14 14),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u108 Z2253 108),(R Z6245 u88 88),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z2998,(R (R Z7078 u52 52) u116 116),Z2998,Z2998⟩⟩,⟨⟨(R u108 Z607 108),(R Z4084 u36 36),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1378 91),(R Z5172 u14 14),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2381,(R Z6600 u99 99),Z2381,Z2381⟩,⟨Z3233,Z7214,Z3233,Z3233⟩⟩,⟨⟨Z759,(R Z4384 u36 36),Z759,Z759⟩,⟨(R u27 Z1560 27),(R Z5414 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2529 121),(R Z6770 u99 99),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3353,Z7390,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3417,(R Z7456 u99 99),(R u1 Z9 1)⟩,⟨(R (R Z798 u8 8) u14 14),Z4484,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨Z1614,(R Z5583 u56 56),Z1614,Z1614⟩,⟨(R Z2618 u52 52),(R Z6824 u88 88),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3620,(R (R (R (R Z7663 u52 52) u88 88) u104 104) u116 116),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z951 27),(R (R Z4917 u14 14) u56 56),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u101 Z1999 101),(R Z6067 u99 99),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2856,(R Z7004 u99 99),Z2856,Z2856⟩⟩,⟨⟨Z507,Z3817,Z507,Z507⟩,⟨(R u85 Z1187 85),(R Z5109 u14 14),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2274 108),(R (R Z6336 u52 52) u116 116),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z3106 57),(R Z7139 u99 99),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z668 u69 69),(R Z4164 u14 14),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1399 27),Z5201,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2420,(R Z6625 u104 104),Z2420,Z2420⟩,⟨Z3270,Z7278,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3464,(R (R Z7479 u52 52) u116 116),(R u1 Z36 1)⟩,⟨Z819,(R Z4556 u36 36),Z819,Z819⟩,⟨(R (R Z1658 u88 88) u94 94),Z5724,(R (R Z1658 u88 88) u94 94),(R (R Z1658 u88 88) u94 94)⟩,⟨(R u101 Z2740 101),(R Z6862 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z323 u8 8),Z3689,(R (R Z7773 u99 99) u104 104),(R Z323 u8 8)⟩,⟨Z1000,Z4999,Z1000,Z1000⟩,⟨Z2117,(R Z6137 u104 104),Z2117,Z2117⟩,⟨(R u121 Z2932 121),Z7030,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z555 91),Z3862,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z5134 u14 14) u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2311 101),(R (R Z6386 u52 52) u116 116),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3155,(R (R Z7163 u52 52) u116 116),Z3155,Z3155⟩⟩,⟨⟨(R Z722 u94 94),(R Z4240 u56 56),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1446,Z5247,Z1446,Z1446⟩,⟨Z2444,(R (R Z6696 u52 52) u116 116),Z2444,Z2444⟩,⟨Z3300,(R Z7308 u88 88),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z88,Z3508,(R (R Z7531 u99 99) u104 104),Z88⟩,⟨Z887,Z4616,Z887,Z887⟩,⟨(R u37 Z1879 37),(R Z5787 u36 36),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2794,(R Z6893 u104 104),Z2794,Z2794⟩⟩,⟨⟨(R (R (R u72 Z405 72) u88 88) u104 104),Z3724,(R Z7795 u99 99),(R (R (R u72 Z405 72) u88 88) u104 104)⟩,⟨(R u85 Z1073 85),(R Z5071 u14 14),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z2181,(R Z6199 u99 99),Z2181,Z2181⟩,⟨(R u57 Z2954 57),(R Z7056 u88 88),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z590 u44 44),Z3888,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1356 u94 94),(R (R Z5154 u14 14) u36 36),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2361,(R Z6487 u88 88),Z2361,Z2361⟩,⟨Z3198,(R Z7194 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z742,Z4320,Z742,Z742⟩,⟨(R u30 Z1513 30),Z5360,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2471,Z6745,Z2471,Z2471⟩,⟨Z3317,(R Z7367 u99 99),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z149,Z3574,Z7555,Z149⟩,⟨Z921,Z4684,Z921,Z921⟩,⟨(R u101 Z1939 101),(R Z5998 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2829 u56 56),(R Z6947 u88 88),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z473,Z3764,(R Z7817 u104 104),Z473⟩,⟨(R u30 Z1115 30),(R Z5090 u14 14),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u108 Z2257 108),(R Z6264 u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7083 u88 88),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4100,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1382 91),(R Z5177 u14 14),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2388,(R Z6608 u104 104),Z2388,Z2388⟩,⟨Z3239,(R Z7233 u88 88),Z3239,Z3239⟩⟩,⟨⟨Z764,Z4412,Z764,Z764⟩,⟨(R u27 Z1570 27),(R Z5454 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u34 Z2551 34),Z6776,(R u34 Z2551 34),(R u34 Z2551 34)⟩,⟨Z3373,(R Z7399 u88 88),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3434,(R Z7460 u99 99),(R u65 Z19 65)⟩,⟨(R u72 Z805 72),Z4508,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R u30 Z1621 30),Z5601,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨(R Z2646 u99 99),(R (R Z6848 u99 99) u104 104),(R Z2646 u99 99),(R Z2646 u99 99)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3637,(R (R (R Z7674 u52 52) u88 88) u116 116),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z970 91),Z4922,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6072 u104 104),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z7008 u99 99),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z511,Z3825,Z511,Z511⟩,⟨Z1193,(R Z5114 u14 14),Z1193,Z1193⟩,⟨(R u37 Z2281 37),(R Z6365 u99 99),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z3116 57),(R Z7143 u99 99),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z699,(R Z4184 u14 14),Z699,Z699⟩,⟨(R u27 Z1403 27),Z5208,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2428,(R (R Z6658 u52 52) u116 116),Z2428,Z2428⟩,⟨Z3277,(R (R Z7283 u52 52) u116 116),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3471,(R (R Z7483 u52 52) u116 116),(R u1 Z40 1)⟩,⟨(R u72 Z823 72),(R Z4572 u36 36),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R Z5739 u56 56),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨Z2753,Z6872,Z2753,Z2753⟩⟩,⟨⟨(R u72 Z334 72),Z3694,(R (R (R Z7783 u52 52) u99 99) u116 116),(R u72 Z334 72)⟩,⟨(R Z1011 u52 52),(R Z5058 u14 14),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u34 Z2135 34),(R (R Z6153 u52 52) u116 116),(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R u121 Z2939 121),Z7037,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z565,Z3868,Z565,Z565⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5138 u14 14) u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2320 101),(R (R Z6457 u88 88) u99 99),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u30 Z3171 30),(R (R Z7167 u52 52) u116 116),(R u30 Z3171 30),(R u30 Z3171 30)⟩⟩,⟨⟨Z726,Z4256,Z726,Z726⟩,⟨(R Z1473 u21 21),(R Z5276 u36 36),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2451,(R Z6723 u104 104),Z2451,Z2451⟩,⟨Z3305,(R (R Z7316 u52 52) u116 116),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3514,(R Z7536 u99 99),(R u1 Z92 1)⟩,⟨Z901,(R Z4636 u56 56),Z901,Z901⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R Z5849 u56 56),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2798,(R Z6908 u99 99),Z2798,Z2798⟩⟩,⟨⟨(R u1 Z417 1),Z3745,(R Z7805 u104 104),(R u1 Z417 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5076 u14 14),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R Z2195 u44 44),(R Z6204 u104 104),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2975 121),Z7063,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z596,(R Z3934 u36 36),Z596,Z596⟩,⟨(R u27 Z1363 27),(R Z5159 u14 14),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2369,(R (R Z6572 u99 99) u104 104),Z2369,Z2369⟩,⟨(R Z3207 u94 94),Z7199,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z749,Z4336,Z749,Z749⟩,⟨(R u30 Z1522 30),(R Z5379 u36 36),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u108 Z2480 108),Z6758,(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3327,(R Z7372 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3579,Z7559,(R (R Z166 u8 8) u36 36)⟩,⟨Z927,Z4704,Z927,Z927⟩,⟨Z1958,(R (R Z6014 u52 52) u116 116),Z1958,Z1958⟩,⟨Z2837,Z6954,Z2837,Z2837⟩⟩,⟨⟨(R Z482 u14 14),Z3783,(R (R Z7837 u52 52) u116 116),(R Z482 u14 14)⟩,⟨Z1140,(R Z5094 u14 14),Z1140,Z1140⟩,⟨(R u108 Z2261 108),Z6293,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7090,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z639 u14 14),Z4116,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨(R u91 Z1387 91),(R Z5182 u14 14),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2394,(R Z6612 u104 104),Z2394,Z2394⟩,⟨Z3251,(R (R Z7257 u99 99) u104 104),Z3251,Z3251⟩⟩,⟨⟨Z770,Z4428,Z770,Z770⟩,⟨(R u91 Z1584 91),Z5462,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2563 u52 52),(R (R Z6789 u52 52) u116 116),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3380,Z7406,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3441,(R Z7465 u104 104),(R u65 Z25 65)⟩,⟨(R u72 Z811 72),Z4524,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1631,(R Z5634 u56 56),Z1631,Z1631⟩,⟨(R u37 Z2708 37),(R Z6853 u99 99),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u72 Z287 72),Z3644,(R Z7679 u88 88),(R u72 Z287 72)⟩,⟨(R u91 Z979 91),Z4949,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u57 Z2067 57),(R (R Z6087 u52 52) u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2914 57),(R Z7013 u104 104),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u27 Z524 27),Z3839,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1206,(R Z5119 u14 14),Z1206,Z1206⟩,⟨(R u37 Z2290 37),(R Z6370 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3132 121),(R (R (R Z7148 u52 52) u104 104) u116 116),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z706,Z4208,Z706,Z706⟩,⟨(R u91 Z1423 91),Z5216,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2432,Z6672,Z2432,Z2432⟩,⟨(R Z3289 u56 56),(R (R Z7289 u52 52) u116 116),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3479,Z7488,(R u34 (R u1 Z44 1) 34)⟩,⟨(R u1 Z840 1),(R Z4584 u36 36),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R Z5749 u56 56),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6877,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u72 Z380 72),Z3712,(R (R (R Z7787 u52 52) u99 99) u116 116),(R u72 Z380 72)⟩,⟨Z1029,(R Z5062 u14 14),Z1029,Z1029⟩,⟨(R u108 Z2147 108),Z6157,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2945 121),(R Z7044 u99 99),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z576,Z3876,Z576,Z576⟩,⟨Z1307,(R (R Z5144 u14 14) u56 56),Z1307,Z1307⟩,⟨Z2335,(R (R Z6464 u88 88) u104 104),Z2335,Z2335⟩,⟨(R u30 Z3176 30),(R Z7176 u88 88),(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩,⟨⟨Z731,Z4280,Z731,Z731⟩,⟨(R Z1496 u94 94),Z5316,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2458 u44 44),Z6732,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3309,(R Z7337 u88 88),Z3309,Z3309⟩⟩⟩,⟨⟨⟨Z113,Z3546,(R Z7541 u104 104),Z113⟩,⟨Z908,Z4652,Z908,Z908⟩,⟨(R u101 Z1892 101),(R (R Z5939 u52 52) u116 116),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2803,(R Z6920 u88 88),Z2803,Z2803⟩⟩,⟨⟨(R u65 Z437 65),Z3750,(R Z7809 u104 104),(R u65 Z437 65)⟩,⟨(R u30 Z1106 30),(R Z5082 u14 14),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R Z2222 u99 99),Z6223,(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u121 Z2979 121),Z7068,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z603,Z4060,Z603,Z603⟩,⟨(R u27 Z1369 27),(R Z5164 u14 14),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2377,(R Z6593 u99 99),Z2377,Z2377⟩,⟨Z3211,(R Z7207 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z753,Z4360,Z753,Z753⟩,⟨Z1553,Z5400,Z1553,Z1553⟩,⟨(R u57 Z2499 57),Z6762,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3341,(R Z7376 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3599,Z7564,(R u72 Z174 72)⟩,⟨Z931,(R Z4720 u56 56),Z931,Z931⟩,⟨(R u37 Z1962 37),Z6021,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2842,(R (R Z6973 u88 88) u99 99),Z2842,Z2842⟩⟩,⟨⟨Z491,Z3789,(R (R Z7843 u52 52) u116 116),Z491⟩,⟨Z1155,(R Z5099 u14 14),Z1155,Z1155⟩,⟨(R u108 Z2265 108),(R Z6315 u99 99),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R Z3075 u44 44),(R (R Z7109 u88 88) u99 99),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z644,(R Z4132 u14 14),Z644,Z644⟩,⟨(R u91 Z1391 91),(R (R Z5189 u14 14) u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2401,(R (R (R Z6616 u52 52) u104 104) u116 116),Z2401,Z2401⟩,⟨Z3259,(R Z7263 u99 99),Z3259,Z3259⟩⟩,⟨⟨Z774,Z4448,Z774,Z774⟩,⟨(R u91 Z1591 91),Z5488,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2590 u98 98) u116 116),(R Z6798 u104 104),(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,⟨Z3386,(R (R Z7426 u88 88) u104 104),Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3412,(R Z7432 u88 88),(R u1 Z5 1)⟩,⟨Z784,Z4472,Z784,Z784⟩,⟨Z1606,Z5529,Z1606,Z1606⟩,⟨Z2606,Z6805,Z2606,Z2606⟩⟩,⟨⟨(R u72 Z186 72),Z3614,(R (R Z7658 u88 88) u99 99),(R u72 Z186 72)⟩,⟨Z936,(R Z4910 u14 14),Z936,Z936⟩,⟨(R u37 Z1973 37),(R Z6053 u88 88),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2853,(R Z6979 u88 88),Z2853,Z2853⟩⟩,⟨⟨Z501,Z3813,(R (R Z7849 u52 52) u116 116),Z501⟩,⟨Z1168,(R Z5106 u14 14),Z1168,Z1168⟩,⟨(R u108 Z2270 108),Z6329,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u108 Z3097 108),(R Z7115 u88 88),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z660,(R (R Z4152 u14 14) u36 36),Z660,Z660⟩,⟨(R u27 Z1396 27),Z5196,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2414,(R Z6622 u104 104),Z2414,Z2414⟩,⟨Z3265,(R Z7269 u104 104),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3449,Z7476,(R u65 Z33 65)⟩,⟨Z816,Z4544,Z816,Z816⟩,⟨(R Z1655 u94 94),(R (R Z5713 u36 36) u56 56),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u101 Z2734 101),(R (R (R Z6859 u52 52) u104 104) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z317,Z3666,(R (R Z7770 u99 99) u104 104),Z317⟩,⟨Z990,Z4988,Z990,Z990⟩,⟨(R u121 Z2106 121),(R Z6124 u88 88),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2929 57),Z7025,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z548 91),Z3859,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5131 u14 14),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u101 Z2304 101),Z6381,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3143 121),(R (R Z7159 u52 52) u116 116),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z718 u94 94),Z4228,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u91 Z1428 91),(R Z5243 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2438,(R (R Z6691 u52 52) u116 116),Z2438,Z2438⟩,⟨Z3297,(R Z7299 u104 104),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3491,(R (R (R Z7508 u52 52) u88 88) u116 116),(R u65 Z66 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4604,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R (R Z1789 u33 33) u36 36),(R (R Z5775 u36 36) u56 56),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨Z2790,Z6887,Z2790,Z2790⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z3719,(R (R (R Z7792 u52 52) u99 99) u116 116),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R (R Z1041 u88 88) u116 116),(R Z5068 u14 14),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨Z2162,Z6177,Z2162,Z2162⟩,⟨(R u57 Z2950 57),Z7050,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z587 u44 44),Z3884,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1349,(R (R Z5149 u14 14) u36 36),Z1349,Z1349⟩,⟨(R (R Z2354 u14 14) u38 38),(R (R (R Z6478 u52 52) u88 88) u116 116),(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,⟨Z3192,Z7188,Z3192,Z3192⟩⟩,⟨⟨Z737,Z4304,Z737,Z737⟩,⟨(R u30 Z1507 30),(R Z5342 u36 36),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2465,Z6742,Z2465,Z2465⟩,⟨Z3314,(R Z7364 u99 99),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3564,Z7552,(R u65 Z126 65)⟩,⟨Z914,Z4672,Z914,Z914⟩,⟨(R u101 Z1899 101),(R Z5984 u88 88),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2819,(R Z6938 u104 104),Z2819,Z2819⟩⟩,⟨⟨Z455,Z3761,(R (R (R Z7814 u52 52) u104 104) u116 116),Z455⟩,⟨Z1111,(R Z5087 u14 14),Z1111,Z1111⟩,⟨(R u108 Z2254 108),(R Z6247 u88 88),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7079,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z608,Z4088,Z608,Z608⟩,⟨(R u91 Z1379 91),(R (R Z5174 u14 14) u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2382,(R Z6605 u104 104),Z2382,Z2382⟩,⟨Z3234,(R (R Z7229 u88 88) u99 99),Z3234,Z3234⟩⟩,⟨⟨Z760,Z4388,Z760,Z760⟩,⟨(R u27 Z1564 27),Z5420,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2537,(R Z6771 u104 104),Z2537,Z2537⟩,⟨Z3355,(R (R Z7392 u52 52) u116 116),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3420,(R (R (R Z7457 u52 52) u99 99) u116 116),(R u1 Z10 1)⟩,⟨(R (R Z799 u8 8) u14 14),Z4488,(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨Z1615,Z5592,Z1615,Z1615⟩,⟨(R (R Z2641 u99 99) u116 116),(R (R (R Z6825 u52 52) u88 88) u116 116),(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3632,(R (R Z7664 u88 88) u104 104),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z954 27),(R Z4918 u14 14),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z2000 101),(R Z6068 u99 99),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2857,(R (R (R Z7005 u52 52) u99 99) u116 116),Z2857,Z2857⟩⟩,⟨⟨Z508,Z3818,Z508,Z508⟩,⟨(R u85 Z1188 85),(R Z5110 u14 14),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2275 108),Z6341,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z3110 57),(R Z7140 u99 99),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4168 u14 14),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1400 27),Z5202,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2424,(R Z6626 u104 104),Z2424,Z2424⟩,⟨Z3271,(R (R Z7279 u52 52) u116 116),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3465,Z7480,(R u1 Z37 1)⟩,⟨(R u72 Z820 72),(R Z4560 u36 36),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5728 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6869,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R Z324 u8 8),Z3690,(R (R Z7774 u99 99) u104 104),(R Z324 u8 8)⟩,⟨Z1001,(R Z5008 u56 56),Z1001,Z1001⟩,⟨(R u34 Z2122 34),(R Z6138 u104 104),(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨(R u121 Z2933 121),(R (R Z7031 u52 52) u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z557 91),Z3863,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5135 u14 14),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2313 101),(R (R Z6387 u52 52) u116 116),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3158,Z7164,Z3158,Z3158⟩⟩,⟨⟨(R Z723 u94 94),Z4244,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1447,(R Z5254 u56 56),Z1447,Z1447⟩,⟨Z2445,Z6717,Z2445,Z2445⟩,⟨Z3301,(R Z7311 u99 99),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3509,(R Z7533 u99 99),(R u1 Z89 1)⟩,⟨Z894,Z4620,Z894,Z894⟩,⟨(R u37 Z1880 37),(R Z5788 u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2795,Z6896,Z2795,Z2795⟩⟩,⟨⟨Z406,Z3738,(R Z7796 u99 99),Z406⟩,⟨(R u85 Z1079 85),(R Z5072 u14 14),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z2188,(R Z6201 u104 104),Z2188,Z2188⟩,⟨(R u57 Z2956 57),(R Z7059 u99 99),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z591 u44 44),Z3890,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1357,(R (R Z5155 u14 14) u36 36),Z1357,Z1357⟩,⟨Z2362,(R (R Z6569 u99 99) u104 104),Z2362,Z2362⟩,⟨Z3201,Z7196,Z3201,Z3201⟩⟩,⟨⟨Z744,Z4324,Z744,Z744⟩,⟨(R u30 Z1515 30),(R Z5369 u56 56),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u108 Z2473 108),Z6750,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3319,(R Z7368 u99 99),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3575,Z7556,(R Z162 u8 8)⟩,⟨Z924,Z4688,Z924,Z924⟩,⟨(R u101 Z1940 101),(R Z5999 u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2830 u56 56),(R Z6950 u99 99),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z475,Z3775,(R (R Z7833 u52 52) u116 116),Z475⟩,⟨(R u85 Z1127 85),(R Z5091 u14 14),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u108 Z2258 108),(R (R Z6277 u52 52) u116 116),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7086 u99 99),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z612,Z4104,Z612,Z612⟩,⟨(R u91 Z1383 91),(R (R Z5179 u14 14) u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2389,(R Z6609 u104 104),Z2389,Z2389⟩,⟨Z3240,(R (R (R Z7234 u52 52) u88 88) u116 116),Z3240,Z3240⟩⟩,⟨⟨Z765,Z4416,Z765,Z765⟩,⟨(R u27 Z1571 27),Z5457,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u34 Z2558 34),(R Z6781 u88 88),(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3375,(R Z7402 u99 99),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3436,(R Z7462 u104 104),(R u65 Z21 65)⟩,⟨Z806,Z4512,Z806,Z806⟩,⟨(R u30 Z1622 30),(R Z5604 u56 56),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2700,(R Z6850 u99 99),Z2700,Z2700⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),Z3639,(R Z7675 u88 88),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨(R u91 Z971 91),Z4940,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6082,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7010 u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z512,Z3830,Z512,Z512⟩,⟨Z1194,(R Z5115 u14 14),Z1194,Z1194⟩,⟨(R u37 Z2284 37),(R Z6366 u99 99),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z3117 57),(R Z7144 u99 99),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z701,(R Z4188 u14 14),Z701,Z701⟩,⟨(R u27 Z1404 27),Z5209,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2429,(R (R Z6659 u52 52) u116 116),Z2429,Z2429⟩,⟨Z3280,Z7284,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3472,(R (R Z7484 u52 52) u116 116),(R u1 Z41 1)⟩,⟨Z826,(R (R Z4573 u36 36) u56 56),Z826,Z826⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),Z5741,(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,⟨Z2758,(R (R Z6874 u52 52) u116 116),Z2758,Z2758⟩⟩,⟨⟨(R u72 Z335 72),Z3696,(R Z7784 u99 99),(R u72 Z335 72)⟩,⟨(R Z1013 u52 52),(R Z5059 u14 14),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u34 Z2137 34),(R (R Z6154 u52 52) u116 116),(R u34 Z2137 34),(R u34 Z2137 34)⟩,⟨(R u121 Z2940 121),Z7038,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z566,Z3873,Z566,Z566⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5139 u14 14),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2322 101),(R (R Z6460 u88 88) u99 99),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3172,(R (R Z7168 u52 52) u116 116),Z3172,Z3172⟩⟩,⟨⟨Z727,Z4264,Z727,Z727⟩,⟨(R u85 Z1487 85),(R Z5294 u56 56),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2455,Z6725,Z2455,Z2455⟩,⟨Z3306,Z7317,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3515,(R Z7537 u99 99),(R u1 Z99 1)⟩,⟨Z904,Z4640,Z904,Z904⟩,⟨(R u101 Z1889 101),(R Z5869 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2800,(R Z6909 u104 104),Z2800,Z2800⟩⟩,⟨⟨(R u1 Z424 1),Z3746,(R Z7806 u104 104),(R u1 Z424 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z5078 u14 14) u36 36),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u108 Z2197 108),(R (R Z6217 u52 52) u116 116),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2976 121),(R (R Z7064 u52 52) u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u108 Z598 108),Z3966,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1365 27),(R (R Z5161 u14 14) u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2371,(R (R (R Z6585 u52 52) u99 99) u116 116),Z2371,Z2371⟩,⟨(R Z3208 u94 94),Z7200,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z750,Z4340,Z750,Z750⟩,⟨(R u30 (R Z1524 u14 14) 30),(R Z5381 u36 36),(R u30 (R Z1524 u14 14) 30),(R u30 (R Z1524 u14 14) 30)⟩,⟨(R Z2485 u104 104),Z6759,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3337,(R (R (R Z7373 u52 52) u104 104) u116 116),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3589,(R (R Z7561 u52 52) u116 116),(R (R Z167 u8 8) u36 36)⟩,⟨Z928,Z4708,Z928,Z928⟩,⟨(R u37 Z1959 37),(R (R Z6016 u52 52) u116 116),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2839,(R (R Z6955 u52 52) u116 116),Z2839,Z2839⟩⟩,⟨⟨(R Z484 u14 14),Z3784,(R (R Z7838 u52 52) u116 116),(R Z484 u14 14)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z5095 u14 14),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u108 Z2262 108),Z6295,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨Z3052,(R (R Z7091 u52 52) u116 116),Z3052,Z3052⟩⟩,⟨⟨(R Z640 u14 14),Z4120,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨(R u91 Z1388 91),(R Z5184 u14 14),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2395,(R (R (R Z6613 u52 52) u104 104) u116 116),Z2395,Z2395⟩,⟨Z3253,(R Z7260 u99 99),Z3253,Z3253⟩⟩,⟨⟨Z771,(R Z4432 u36 36),Z771,Z771⟩,⟨(R u91 Z1585 91),Z5463,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2574,Z6791,Z2574,Z2574⟩,⟨Z3382,(R (R Z7407 u52 52) u116 116),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3443,(R Z7466 u104 104),(R u65 Z26 65)⟩,⟨(R u72 Z812 72),Z4528,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1642,(R Z5649 u56 56),Z1642,Z1642⟩,⟨(R u37 Z2712 37),(R Z6854 u99 99),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u72 Z288 72),Z3645,(R Z7680 u88 88),(R u72 Z288 72)⟩,⟨(R u91 Z980 91),Z4960,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u57 Z2070 57),(R (R Z6088 u52 52) u116 116),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2917 57),(R Z7014 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u27 Z531 27),Z3840,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1212,(R Z5122 u14 14),Z1212,Z1212⟩,⟨(R u37 Z2291 37),(R Z6371 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3136 121),(R Z7149 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z708,Z4212,Z708,Z708⟩,⟨(R u91 Z1424 91),(R Z5218 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2433,(R (R Z6674 u52 52) u116 116),Z2433,Z2433⟩,⟨Z3291,Z7290,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3483,(R (R Z7503 u88 88) u99 99),(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z852 u21 21),(R Z4588 u36 36),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1782,(R Z5760 u36 36),Z1782,Z1782⟩,⟨(R Z2778 u38 38),(R (R Z6878 u52 52) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u72 Z381 72),Z3713,(R Z7788 u99 99),(R u72 Z381 72)⟩,⟨(R Z1036 u88 88),(R (R Z5063 u14 14) u36 36),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2150,Z6158,Z2150,Z2150⟩,⟨Z2946,(R Z7045 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z577,Z3880,Z577,Z577⟩,⟨(R u30 Z1324 30),(R Z5145 u14 14),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2341,(R Z6469 u88 88),Z2341,Z2341⟩,⟨(R u30 Z3178 30),(R Z7180 u104 104),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨Z732,Z4284,Z732,Z732⟩,⟨(R u30 Z1501 30),(R Z5317 u36 36),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R Z2460 u44 44),Z6734,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3310,(R Z7338 u88 88),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3547,(R (R (R Z7542 u52 52) u104 104) u116 116),(R u65 Z115 65)⟩,⟨Z909,Z4656,Z909,Z909⟩,⟨(R u101 Z1894 101),Z5958,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2804,(R Z6923 u99 99),Z2804,Z2804⟩⟩,⟨⟨(R u65 Z441 65),Z3754,(R Z7810 u104 104),(R u65 Z441 65)⟩,⟨Z1107,(R Z5083 u14 14),Z1107,Z1107⟩,⟨(R u108 Z2250 108),Z6232,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2980 121),(R Z7073 u99 99),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u108 Z604 108),Z4072,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u27 Z1372 27),(R Z5165 u14 14),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2378,(R Z6595 u99 99),Z2378,Z2378⟩,⟨Z3219,Z7209,Z3219,Z3219⟩⟩,⟨⟨Z754,Z4364,Z754,Z754⟩,⟨(R u27 Z1554 27),(R Z5404 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2503 57),Z6763,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3343,(R (R Z7384 u52 52) u116 116),Z3343,Z3343⟩⟩⟩,⟨⟨⟨Z177,Z3602,(R (R (R Z7652 u88 88) u99 99) u104 104),Z177⟩,⟨Z932,Z4724,Z932,Z932⟩,⟨(R u37 Z1969 37),Z6023,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2847,(R (R Z6974 u88 88) u104 104),Z2847,Z2847⟩⟩,⟨⟨Z495,Z3791,(R (R Z7844 u52 52) u116 116),Z495⟩,⟨Z1156,(R Z5100 u14 14),Z1156,Z1156⟩,⟨(R u108 Z2266 108),(R Z6317 u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z7110 u88 88) u104 104),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z647,(R Z4136 u14 14),Z647,Z647⟩,⟨(R u91 Z1392 91),(R Z5190 u14 14),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2404,(R Z6617 u104 104),Z2404,Z2404⟩,⟨Z3260,(R Z7264 u99 99),Z3260,Z3260⟩⟩,⟨⟨Z775,(R Z4456 u56 56),Z775,Z775⟩,⟨(R u91 Z1592 91),(R Z5490 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2591 u98 98) u116 116),Z6800,(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,⟨Z3388,(R Z7428 u88 88),Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3413,(R (R Z7453 u99 99) u104 104),(R u1 Z6 1)⟩,⟨Z787,(R Z4476 u36 36),Z787,Z787⟩,⟨(R u30 Z1608 30),(R Z5538 u56 56),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2613,(R (R Z6821 u88 88) u104 104),Z2613,Z2613⟩⟩,⟨⟨Z191,Z3616,(R (R Z7661 u88 88) u104 104),Z191⟩,⟨(R u27 Z941 27),(R (R Z4911 u14 14) u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1974 37),(R Z6065 u99 99),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2854,(R (R Z7001 u99 99) u104 104),Z2854,Z2854⟩⟩,⟨⟨Z504,Z3814,Z504,Z504⟩,⟨(R Z1174 u21 21),(R Z5107 u14 14),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u108 Z2271 108),(R (R Z6333 u52 52) u116 116),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3100 u116 116),(R Z7116 u88 88),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4156 u14 14),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1397 27),Z5197,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2416,(R Z6623 u104 104),Z2416,Z2416⟩,⟨Z3267,(R Z7270 u104 104),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3460,Z7477,(R (R u65 Z34 65) u69 69)⟩,⟨(R u72 Z817 72),Z4548,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5716 u36 36),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z6860 u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R Z321 u8 8),Z3668,(R (R Z7771 u99 99) u104 104),(R Z321 u8 8)⟩,⟨Z992,Z4994,Z992,Z992⟩,⟨(R u121 Z2109 121),(R Z6133 u99 99),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2930 121),(R (R Z7027 u52 52) u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z550 91),Z3860,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5132 u14 14),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z2307 101),Z6384,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3144 121),Z7160,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z720 u94 94),Z4232,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u91 Z1429 91),Z5244,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2439,(R (R Z6692 u52 52) u116 116),Z2439,Z2439⟩,⟨Z3298,Z7301,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3495,(R Z7509 u88 88),(R u65 Z67 65)⟩,⟨Z883,(R Z4608 u56 56),Z883,Z883⟩,⟨(R Z1791 u33 33),(R Z5778 u36 36),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2791,(R Z6889 u88 88),Z2791,Z2791⟩⟩,⟨⟨(R (R (R u72 Z403 72) u88 88) u104 104),Z3721,(R (R (R Z7793 u52 52) u99 99) u116 116),(R (R (R u72 Z403 72) u88 88) u104 104)⟩,⟨(R u85 Z1069 85),(R (R Z5069 u14 14) u56 56),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R Z2168 u98 98),(R Z6185 u88 88),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 Z2951 57),Z7051,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z588 u44 44),Z3885,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1354 u94 94),(R (R Z5150 u14 14) u36 36),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R (R Z2355 u14 14) u38 38),(R (R (R Z6479 u52 52) u88 88) u116 116),(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,⟨Z3195,(R Z7190 u88 88),Z3195,Z3195⟩⟩,⟨⟨Z738,Z4308,Z738,Z738⟩,⟨(R u30 Z1509 30),(R Z5348 u56 56),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u108 Z2467 108),Z6743,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3315,(R Z7365 u99 99),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3566,(R (R Z7553 u52 52) u116 116),(R Z139 u99 99)⟩,⟨Z918,Z4676,Z918,Z918⟩,⟨(R u101 Z1901 101),(R Z5993 u99 99),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2824,Z6940,Z2824,Z2824⟩⟩,⟨⟨Z459,Z3762,(R Z7815 u104 104),Z459⟩,⟨(R u30 Z1112 30),(R Z5088 u14 14),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u108 Z2255 108),(R Z6261 u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7080,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u108 Z609 108),Z4092,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1380 91),(R Z5175 u14 14),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2386,(R Z6606 u104 104),Z2386,Z2386⟩,⟨Z3236,(R (R Z7230 u88 88) u104 104),Z3236,Z3236⟩⟩,⟨⟨Z761,Z4392,Z761,Z761⟩,⟨(R u27 Z1565 27),(R Z5427 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2541,Z6773,Z2541,Z2541⟩,⟨Z3359,(R (R Z7393 u52 52) u116 116),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3432,(R Z7458 u99 99),(R u1 Z15 1)⟩,⟨(R (R Z801 u8 8) u14 14),(R Z4500 u56 56),(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨(R u30 Z1617 30),Z5595,(R u30 Z1617 30),(R u30 Z1617 30)⟩,⟨(R (R Z2644 u99 99) u116 116),(R Z6826 u88 88),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩⟩,⟨⟨Z247,Z3633,(R (R Z7665 u88 88) u104 104),Z247⟩,⟨(R u91 Z964 91),(R Z4919 u14 14),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z2009 u99 99) u104 104),(R Z6070 u104 104),(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,⟨Z2858,(R Z7006 u99 99),Z2858,Z2858⟩⟩,⟨⟨Z509,Z3823,Z509,Z509⟩,⟨(R u85 Z1189 85),(R Z5112 u14 14),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2276,Z6343,Z2276,Z2276⟩,⟨(R u57 Z3111 57),(R (R (R Z7141 u52 52) u99 99) u116 116),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z670 u69 69),(R (R Z4176 u14 14) u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1401 27),(R Z5204 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2425,(R Z6627 u104 104),Z2425,Z2425⟩,⟨Z3274,Z7280,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3469,Z7481,(R u1 Z38 1)⟩,⟨(R u72 Z821 72),(R Z4564 u36 36),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5734 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z6870 u52 52) u116 116),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z326,Z3691,(R (R Z7775 u99 99) u104 104),Z326⟩,⟨Z1003,(R Z5020 u36 36),Z1003,Z1003⟩,⟨(R u34 Z2126 34),(R Z6139 u104 104),(R u34 Z2126 34),(R u34 Z2126 34)⟩,⟨(R u121 Z2934 121),(R (R Z7032 u52 52) u116 116),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z558 91),Z3864,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5136 u14 14),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2316 101),(R (R Z6388 u52 52) u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u30 Z3167 30),Z7165,(R u30 Z3167 30),(R u30 Z3167 30)⟩⟩,⟨⟨Z724,Z4248,Z724,Z724⟩,⟨(R u30 Z1450 30),(R Z5264 u56 56),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2449,(R Z6719 u88 88),Z2449,Z2449⟩,⟨Z3303,(R Z7312 u104 104),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3510,(R Z7534 u99 99),(R u1 Z90 1)⟩,⟨Z896,Z4624,Z896,Z896⟩,⟨(R u37 Z1881 37),Z5829,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2796,(R (R Z6897 u52 52) u116 116),Z2796,Z2796⟩⟩,⟨⟨(R u1 Z411 1),Z3742,(R Z7803 u104 104),(R u1 Z411 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5074 u14 14),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R Z2193 u44 44),(R Z6202 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2973 121),(R Z7060 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z593,Z3891,Z593,Z593⟩,⟨(R Z1358 u94 94),(R (R Z5156 u14 14) u36 36),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2365,(R (R Z6570 u99 99) u104 104),Z2365,Z2365⟩,⟨Z3205,Z7197,Z3205,Z3205⟩⟩,⟨⟨Z745,Z4328,Z745,Z745⟩,⟨(R u30 Z1518 30),(R Z5373 u36 36),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u108 Z2474 108),(R Z6752 u88 88),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3321,(R Z7369 u99 99),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3577,(R (R Z7557 u52 52) u116 116),(R (R Z163 u8 8) u36 36)⟩,⟨Z925,Z4692,Z925,Z925⟩,⟨(R u101 Z1941 101),Z6005,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2831 u56 56),(R Z6951 u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R Z480 u14 14),Z3776,Z7835,(R Z480 u14 14)⟩,⟨(R u85 Z1128 85),(R (R Z5092 u14 14) u36 36),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u108 Z2259 108),(R (R Z6278 u52 52) u116 116),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7087 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z618,(R Z4108 u56 56),Z618,Z618⟩,⟨(R u91 Z1384 91),(R Z5180 u14 14),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2390,(R Z6610 u104 104),Z2390,Z2390⟩,⟨Z3245,(R Z7235 u88 88),Z3245,Z3245⟩⟩,⟨⟨Z766,Z4420,Z766,Z766⟩,⟨(R u27 Z1572 27),Z5458,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u34 Z2560 34),(R Z6784 u99 99),(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3376,(R Z7403 u104 104),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3437,(R Z7463 u104 104),(R u65 Z22 65)⟩,⟨Z807,(R Z4516 u36 36),Z807,Z807⟩,⟨Z1623,Z5607,Z1623,Z1623⟩,⟨(R u37 Z2703 37),(R Z6851 u99 99),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z3641,(R Z7676 u88 88),(R (R Z272 u14 14) u38 38)⟩,⟨(R u91 Z973 91),(R Z4942 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z6085 u52 52) u116 116),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z7011 u104 104),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u27 Z518 27),Z3833,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1199 u88 88),(R Z5116 u14 14),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u37 Z2285 37),(R Z6367 u99 99),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3118 57),(R Z7146 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z702,Z4192,Z702,Z702⟩,⟨(R u91 Z1421 91),Z5211,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2430,(R (R Z6660 u52 52) u116 116),Z2430,Z2430⟩,⟨Z3283,(R (R Z7287 u52 52) u116 116),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3473,(R (R Z7485 u52 52) u116 116),(R u34 (R u1 Z42 1) 34)⟩,⟨Z830,(R (R Z4576 u36 36) u56 56),Z830,Z830⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R Z5747 u56 56),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨Z2771,Z6875,Z2771,Z2771⟩⟩,⟨⟨(R u72 Z336 72),Z3707,(R Z7785 u99 99),(R u72 Z336 72)⟩,⟨(R Z1014 u52 52),(R Z5060 u14 14),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z2140 u44 44),(R (R Z6155 u52 52) u116 116),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2941 121),Z7039,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z567,Z3874,Z567,Z567⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5140 u14 14),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2329,(R (R Z6461 u88 88) u104 104),Z2329,Z2329⟩,⟨(R u30 Z3173 30),(R (R Z7169 u52 52) u116 116),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨Z728,Z4272,Z728,Z728⟩,⟨Z1489,(R Z5308 u56 56),Z1489,Z1489⟩,⟨(R Z2456 u44 44),(R (R Z6727 u52 52) u116 116),(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3307,(R (R Z7334 u88 88) u99 99),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3539,(R Z7538 u99 99),(R u1 Z100 1)⟩,⟨Z905,Z4644,Z905,Z905⟩,⟨(R u101 Z1890 101),(R Z5870 u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2801,Z6911,Z2801,Z2801⟩⟩,⟨⟨Z429,Z3747,(R Z7807 u104 104),Z429⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5079 u14 14),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u108 Z2203 108),(R (R Z6218 u52 52) u116 116),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2977 121),Z7065,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4052 u14 14),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1367 27),(R Z5162 u14 14),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2374,(R (R (R Z6587 u52 52) u99 99) u116 116),Z2374,Z2374⟩,⟨(R Z3209 u94 94),(R Z7203 u88 88),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z751,Z4348,Z751,Z751⟩,⟨(R u30 (R Z1525 u14 14) 30),Z5398,(R u30 (R Z1525 u14 14) 30),(R u30 (R Z1525 u14 14) 30)⟩,⟨(R u57 Z2490 57),(R (R Z6760 u52 52) u116 116),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3339,(R Z7374 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3593,(R (R Z7562 u52 52) u116 116),(R u72 Z172 72)⟩,⟨Z929,(R Z4712 u56 56),Z929,Z929⟩,⟨(R u37 Z1960 37),Z6017,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2840,Z6956,Z2840,Z2840⟩⟩,⟨⟨(R Z485 u14 14),Z3786,(R (R Z7839 u52 52) u116 116),(R Z485 u14 14)⟩,⟨Z1148,(R Z5096 u14 14),Z1148,Z1148⟩,⟨(R u108 Z2263 108),(R Z6301 u88 88),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7092,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R Z642 u14 14),(R Z4124 u14 14),(R Z642 u14 14),(R Z642 u14 14)⟩,⟨(R u91 Z1389 91),(R (R Z5187 u14 14) u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2398,(R (R (R Z6614 u52 52) u104 104) u116 116),Z2398,Z2398⟩,⟨Z3257,(R (R (R Z7261 u52 52) u99 99) u116 116),Z3257,Z3257⟩⟩,⟨⟨Z772,Z4436,Z772,Z772⟩,⟨(R u91 Z1586 91),(R Z5466 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2585,(R Z6794 u88 88),Z2585,Z2585⟩,⟨Z3384,Z7408,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3445,(R Z7467 u104 104),(R u65 Z27 65)⟩,⟨Z813,Z4532,Z813,Z813⟩,⟨Z1651,(R Z5659 u56 56),Z1651,Z1651⟩,⟨(R u37 Z2714 37),(R Z6855 u99 99),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u72 Z289 72),Z3661,(R (R (R Z7682 u52 52) u88 88) u116 116),(R u72 Z289 72)⟩,⟨(R u91 Z982 91),Z4967,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u121 Z2093 121),Z6094,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2918 57),(R Z7015 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u91 Z541 91),Z3841,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1222 u8 8),(R Z5126 u14 14),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u37 Z2294 37),(R Z6372 u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3137 121),(R Z7150 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z710,(R Z4216 u36 36),Z710,Z710⟩,⟨(R u91 Z1425 91),Z5221,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2434,(R (R Z6676 u52 52) u116 116),Z2434,Z2434⟩,⟨Z3292,Z7291,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3486,(R (R Z7504 u88 88) u104 104),(R u65 Z62 65)⟩,⟨(R u65 Z859 65),Z4592,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z5767 u36 36),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z6879 u52 52) u116 116),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u72 Z384 72),Z3715,(R Z7789 u99 99),(R u72 Z384 72)⟩,⟨(R (R Z1037 u88 88) u116 116),(R Z5065 u14 14),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u108 Z2155 108),Z6159,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2947 57),Z7047,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z579,Z3881,Z579,Z579⟩,⟨Z1331,(R Z5146 u14 14),Z1331,Z1331⟩,⟨(R Z2350 u38 38),(R Z6471 u88 88),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3179,(R (R Z7184 u52 52) u116 116),Z3179,Z3179⟩⟩,⟨⟨Z733,Z4288,Z733,Z733⟩,⟨(R u30 Z1502 30),Z5328,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R Z2461 u44 44),(R Z6736 u88 88),(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3311,(R (R (R Z7339 u52 52) u88 88) u116 116),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3550,(R Z7543 u104 104),(R u65 Z116 65)⟩,⟨Z910,(R Z4660 u56 56),Z910,Z910⟩,⟨(R u101 Z1895 101),Z5965,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2805,(R Z6924 u104 104),Z2805,Z2805⟩⟩,⟨⟨(R u65 Z443 65),Z3756,(R Z7811 u104 104),(R u65 Z443 65)⟩,⟨Z1108,(R (R Z5084 u14 14) u56 56),Z1108,Z1108⟩,⟨(R u108 Z2251 108),Z6233,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2981 121),(R Z7074 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z605,Z4076,Z605,Z605⟩,⟨(R u27 Z1374 27),(R (R Z5168 u14 14) u56 56),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2379,(R Z6596 u99 99),Z2379,Z2379⟩,⟨Z3225,(R (R Z7211 u52 52) u116 116),Z3225,Z3225⟩⟩,⟨⟨Z757,Z4368,Z757,Z757⟩,⟨(R u27 Z1558 27),(R Z5412 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2516 121),Z6765,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3351,Z7386,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3603,(R (R Z7654 u88 88) u99 99),(R u72 Z180 72)⟩,⟨Z933,Z4728,Z933,Z933⟩,⟨(R u37 Z1970 37),Z6030,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2849,(R Z6976 u88 88),Z2849,Z2849⟩⟩,⟨⟨Z497,Z3792,(R (R Z7845 u52 52) u116 116),Z497⟩,⟨Z1157,(R Z5101 u14 14),Z1157,Z1157⟩,⟨(R u108 Z2267 108),(R Z6319 u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z7112 u88 88),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z650,(R Z4140 u14 14),Z650,Z650⟩,⟨(R u91 Z1393 91),(R Z5191 u14 14),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2406,(R Z6618 u104 104),Z2406,Z2406⟩,⟨Z3262,(R Z7266 u104 104),Z3262,Z3262⟩⟩,⟨⟨Z776,Z4460,Z776,Z776⟩,⟨(R u91 Z1596 91),(R Z5495 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2592 u98 98),Z6801,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3390,(R Z7429 u88 88),Z3390,Z3390⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39304 ok39304)
