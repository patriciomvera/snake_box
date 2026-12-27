import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s30836 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539321) (lf 57349) (lf 57349)) (node (lf 59927477723173) (lf 1080989267981631588) (lf 59927477723173) (lf 59927477723173)) (node (lf 5839167571) (lf 1071934784626606094) (lf 5839167571) (lf 5839167571)) (node (lf 16980549861) (lf 882786896194338836) (lf 16980549861) (lf 16980549861))) (node (node (lf 1155211) (lf 123155772432480) (lf 1155211) (lf 1155211)) (node (lf 9002857884217955877012) (lf 1135030261064368224) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 191323345518676) (lf 107760126132292) (lf 191323345518676) (lf 191323345518676)) (node (lf 1148555360443547838) (lf 891802891542118436) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10268893331) (lf 1116987274916986924) (lf 10268893331) (lf 10268893331)) (node (lf 11658900736126696767540) (lf 1135039057962696816) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 9003074083391570215076) (lf 639588121490604044) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326235) (lf 1071986461069115472) (lf 3326235) (lf 3326235))) (node (node (lf 6509813785) (lf 1026926277485690944) (lf 6509813785) (lf 6509813785)) (node (lf 1728707) (lf 9371972933313251541088) (lf 1728707) (lf 1728707)) (node (lf 69826572574823) (lf 6936669404126758780942) (lf 69826572574823) (lf 69826572574823)) (lf 3342667))) (node (node (node (lf 1138823) (lf 107212988088350) (lf 1138823) (lf 1138823)) (node (lf 7449468943) (lf 1144046256076603504) (lf 7449468943) (lf 7449468943)) (node (lf 117112149942421) (lf 1071955127537877012) (lf 117112149942421) (lf 117112149942421)) (node (lf 13872528070710259515448) (lf 999880489727410196) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 25840603750407) (lf 837756401438113822) (lf 25840603750407) (lf 25840603750407)) (node (lf 1564823) (lf 138548935098408) (lf 1564823) (lf 1564823)) (node (lf 140202699579551) (lf 108859637760070) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889525345) (lf 882808886426894396) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 1253525) (lf 1026927929101942830) (lf 1253525) (lf 1253525)) (node (lf 106115557073053) (lf 1008900880973791272) (lf 106115557073053) (lf 106115557073053)) (node (lf 16644882660) (lf 8781343810401557757964) (lf 16644882660) (lf 16644882660)) (lf 3522857)) (node (node (lf 29140078370853) (lf 125357412614216) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027736550504451858498) (lf 806229005090111500) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 8855513644349823500462) (lf 7231970431693979353102) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3244381))) (node (node (node (lf 4630683653) (lf 131951060148336) (lf 4630683653) (lf 4630683653)) (node (lf 16174653585) (lf 125354795728996) (lf 16174653585) (lf 16174653585)) (node (lf 16711868629) (lf 882803944261713956) (lf 16711868629) (lf 16711868629)) (node (lf 17114816731) (lf 7305793443383040573466) (lf 17114816731) (lf 17114816731))) (node (node (lf 1812127763) (lf 9328721960) (lf 1812127763) (lf 1812127763)) (node (lf 12416622745) (lf 1116988375569465390) (lf 12416622745) (lf 12416622745)) (node (lf 794705) (lf 122053777408080) (lf 794705) (lf 794705)) (node (lf 3416479) (lf 999902479959965756) (lf 3416479) (lf 3416479))) (node (node (lf 8043618172539877081226) (lf 1026927929504596020) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4228341807) (lf 864785691287486508) (lf 4228341807) (lf 4228341807)) (node (lf 16846282987) (lf 846753704350023692) (lf 16846282987) (lf 16846282987)) (lf 3424567)) (node (node (lf 6912548903) (lf 1035944475614822484) (lf 6912548903) (lf 6912548903)) (node (lf 181426532859970) (lf 1062947927746248716) (lf 181426532859970) (lf 181426532859970)) (node (lf 958515) (lf 8781541969884674048014) (lf 958515) (lf 958515)) (lf 3408231))) (node (node (node (lf 9666409167489918418951) (lf 86871888715806) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 1482805) (lf 1008900884195442732) (lf 1482805) (lf 1482805)) (node (lf 745555) (lf 103366106153020) (lf 745555) (lf 745555)) (node (lf 139104664527037) (lf 8781650062872800903194) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10182981059645284720644) (lf 139647305891880) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1126004373065261234) (lf 138548935098440) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 59930162274341) (lf 135804585246814) (lf 59930162274341) (lf 59930162274341)) (node (lf 3260687) (lf 8781713136357328388164) (lf 3260687) (lf 3260687))) (node (node (lf 4228112399) (lf 1026927929907249210) (lf 4228112399) (lf 4228112399)) (node (lf 9371810785588751483038) (lf 8855446060660679245876) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 139104127639781) (lf 8707863078881247084556) (lf 139104127639781) (lf 139104127639781)) (lf 3547567)) (node (node (lf 7181033517) (lf 1026943869671735392) (lf 7181033517) (lf 7181033517)) (node (lf 15906480325) (lf 882803942785318926) (lf 15906480325) (lf 15906480325)) (node (lf 9224480056518695862450) (lf 8781343814799604269076) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3482023)))) (node (node (node (node (lf 155655) (lf 3391869) (lf 155655) (lf 155655)) (node (lf 11611185293) (lf 1135032463510175844) (lf 11611185293) (lf 11611185293)) (node (lf 14430150867) (lf 806234503185203220) (lf 14430150867) (lf 14430150867)) (node (lf 16443547829) (lf 882786899415564308) (lf 16443547829) (lf 16443547829))) (node (node (lf 17985282052) (lf 126454307315814) (lf 17985282052) (lf 17985282052)) (node (lf 417831) (lf 8855446045267516456984) (lf 417831) (lf 417831)) (node (lf 69825498701855) (lf 1112511166905303108) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023841393) (lf 891802894763343908) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 10671546503) (lf 1144008872681259052) (lf 10671546503) (lf 10671546503)) (node (lf 106115557187765) (lf 1144052854287220860) (lf 106115557187765) (lf 106115557187765)) (node (lf 13208400238163494748198) (lf 7305577262904345001996) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3277089) (lf 1062971566440939614) (lf 3277089) (lf 3277089))) (node (node (lf 1297089473536049176) (lf 1080969473014235200) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 11953940565910847266882) (lf 9372026976508780085344) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 69826438291503) (lf 8191048001141289992206) (lf 69826438291503) (lf 69826438291503)) (lf 3260753))) (node (node (node (lf 1204363) (lf 107214061830190) (lf 1204363) (lf 1204363)) (node (lf 12819226767) (lf 1144050654123114616) (lf 12819226767) (lf 12819226767)) (node (lf 134704470204565) (lf 882803943590625306) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712114361) (lf 6936714446720102334490) (lf 16712114361) (lf 16712114361))) (node (node (lf 1215997190170861574) (lf 954870333990141982) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1515577) (lf 864785696924631084) (lf 1515577) (lf 1515577)) (node (lf 9371954918371161194654) (lf 1062958370958917683) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926621089857) (lf 882808889648119868) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 50031738740763) (lf 1080971124630487086) (lf 50031738740763) (lf 50031738740763)) (node (lf 139100905971885) (lf 1026943867054456872) (lf 139100905971885) (lf 139100905971885)) (node (lf 7449976939) (lf 7305649320498383061004) (lf 7449976939) (lf 7449976939)) (lf 3260715)) (node (node (lf 88253503491431971867082756) (lf 136348770959432) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035945575865442498) (lf 882782497342382092) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1974385) (lf 8707709957593427836942) (lf 1974385) (lf 1974385)) (lf 3162463))) (node (node (node (lf 1351813) (lf 138551552508028) (lf 1351813) (lf 1351813)) (node (lf 131953073684624) (lf 774706006990356510) (lf 131953073684624) (lf 131953073684624)) (node (lf 16711868569) (lf 98417297195044) (lf 16711868569) (lf 16711868569)) (node (lf 2072701) (lf 8781532969282489057306) (lf 2072701) (lf 2072701))) (node (node (lf 10403094675) (lf 117657073008680) (lf 10403094675) (lf 10403094675)) (node (lf 16711622809) (lf 1135006072613863476) (lf 16711622809) (lf 16711622809)) (node (lf 1859683) (lf 135805524607056) (lf 1859683) (lf 1859683)) (node (lf 3383707) (lf 891820483728162884) (lf 3383707) (lf 3383707))) (node (node (lf 103914386137229) (lf 1116999922052169780) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523341871) (lf 1135001672419442732) (lf 8523341871) (lf 8523341871)) (node (lf 68726792478821) (lf 8707745985290935238668) (lf 68726792478821) (lf 68726792478821)) (lf 3359035)) (node (node (lf 15503515811) (lf 1117009268907638868) (lf 15503515811) (lf 15503515811)) (node (lf 1925325) (lf 1071933685114978316) (lf 1925325) (lf 1925325)) (node (lf 2056437) (lf 1071934784022380558) (lf 2056437) (lf 2056437)) (lf 3178861))) (node (node (node (lf 1630343) (lf 13087506472) (lf 1630343) (lf 1630343)) (node (lf 93091568025198314593337364) (lf 98965710766132) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967070931) (lf 1062952878165819452) (lf 14967070931) (lf 14967070931)) (node (lf 139105000063164) (lf 7231970443788607258660) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 117110136316053) (lf 878300894926897196) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548349) (lf 1117009266290393172) (lf 1548349) (lf 1548349)) (node (lf 15906676963) (lf 130850474541107) (lf 15906676963) (lf 15906676963)) (node (lf 3178773) (lf 1062958370958999622) (lf 3178773) (lf 3178773))) (node (node (lf 122606218076311) (lf 1116999922454822970) (lf 122606218076311) (lf 122606218076311)) (node (lf 8657575997) (lf 8412724209487914467392) (lf 8657575997) (lf 8657575997)) (node (lf 139104127590573) (lf 1062926486464200716) (lf 139104127590573) (lf 139104127590573)) (lf 3260741)) (node (node (lf 1342130966160048162) (lf 1080987065200279648) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 14966972615) (lf 891811142040076302) (lf 14966972615) (lf 14966972615)) (node (lf 8121131093) (lf 7305649324896429572116) (lf 8121131093) (lf 8121131093)) (lf 3391859)))) (node (node (node (node (lf 548883) (lf 3383707) (lf 548883) (lf 548883)) (node (lf 15906218125) (lf 1080990367493259366) (lf 15906218125) (lf 15906218125)) (node (lf 5704933445) (lf 891811142442729492) (lf 5704933445) (lf 5704933445)) (node (lf 974951) (lf 8781541973183208931348) (lf 974951) (lf 974951))) (node (node (lf 95118293082253) (lf 138548935221372) (lf 95118293082253) (lf 95118293082253)) (node (lf 1564857) (lf 1008893188419354654) (lf 1564857) (lf 1564857)) (node (lf 12913153249393756520478) (lf 1112518863486812228) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 70927023808609) (lf 90168544067620) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1253401) (lf 878307492130979886) (lf 1253401) (lf 1253401)) (node (lf 103916399665325) (lf 8412490003615593103390) (lf 103916399665325) (lf 103916399665325)) (node (lf 16040911015) (lf 8781316788803793485836) (lf 16040911015) (lf 16040911015)) (lf 3260709)) (node (node (lf 1335331) (lf 1135012668542779456) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 9298276037806919712880) (lf 125908377247941) (lf 125908377247941)) (node (lf 13503584177088541540398) (lf 6936714440123032567822) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3359063))) (node (node (node (lf 1597587) (lf 107215269789760) (lf 1597587) (lf 1597587)) (node (lf 12953444525) (lf 86871888756766) (lf 12953444525) (lf 12953444525)) (node (lf 12618104422856248672278) (lf 84670381948954) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615675) (lf 8191093043734633545754) (lf 8389615675) (lf 8389615675))) (node (node (lf 7600842271574514024582) (lf 1116979578335592478) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8120639541) (lf 1008900885000749100) (lf 8120639541) (lf 8120639541)) (node (lf 1843297) (lf 1071965570347876403) (lf 1843297) (lf 1843297)) (node (lf 116061638510497148659564608) (lf 8781541995173441486908) (lf 116061638510497148659564608) (lf 116061638510497148659564608))) (node (node (lf 1270064576834289691) (lf 1144009972192886830) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 9298023808194401697964) (lf 6862999537914772619308) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8255299691) (lf 8781388846397831544844) (lf 8255299691) (lf 8255299691)) (lf 3440943)) (node (node (lf 125906229436549) (lf 139647305891912) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486466157489704943750) (lf 891811141905858572) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 70926084186193) (lf 882783597659455502) (lf 70926084186193) (lf 70926084186193)) (lf 3342687))) (node (node (node (lf 13221601413) (lf 878307490654584856) (lf 13221601413) (lf 13221601413)) (node (lf 434227) (lf 963857191340261406) (lf 434227) (lf 434227)) (node (lf 16711950489) (lf 1112518861339328548) (lf 16711950489) (lf 16711950489)) (node (lf 8658067573) (lf 8707755000186771390490) (lf 8658067573) (lf 8658067573))) (node (node (lf 1220629) (lf 125357412614184) (lf 1220629) (lf 1220629)) (node (lf 4094124059) (lf 1008908581582143546) (lf 4094124059) (lf 4094124059)) (node (lf 15504023779) (lf 12013535312) (lf 15504023779) (lf 15504023779)) (node (lf 3195149) (lf 891820486949388356) (lf 3195149) (lf 3195149))) (node (node (lf 846763051944411276) (lf 1144021519816441908) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575583) (lf 9298167914032467279916) (lf 12953575583) (lf 12953575583)) (node (lf 62129722662957) (lf 8191246158425383026700) (lf 62129722662957) (lf 62129722662957)) (lf 3178813)) (node (node (lf 1035923583015338118) (lf 1008923977362178134) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1925327) (lf 666610813599121422) (lf 1925327) (lf 1925327)) (node (lf 2023651) (lf 999877191192526862) (lf 2023651) (lf 2023651)) (lf 3309933))) (node (node (node (lf 10268844167) (lf 107214867234874) (lf 10268844167) (lf 10268844167)) (node (lf 103915996881045) (lf 1008908580776837178) (lf 103915996881045) (lf 103915996881045)) (node (lf 16846119067) (lf 103366106546236) (lf 16846119067) (lf 16846119067)) (node (lf 70927023726687) (lf 8707709969688055742500) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 7822230220957885309074) (lf 107213927022636) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 33539064504365) (lf 1080987066341130336) (lf 33539064504365) (lf 33539064504365)) (node (lf 16443613413) (lf 6051171644292049518604) (lf 16443613413) (lf 16443613413)) (node (lf 3375385) (lf 8781650087062056714310) (lf 3375385) (lf 3375385))) (node (node (lf 122606218043535) (lf 105562444988480) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953559225) (lf 9150666030031676768320) (lf 12953559225) (lf 12953559225)) (node (lf 9298240007368016167084) (lf 6936642382528994508814) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3227975)) (node (node (lf 1417261) (lf 1117015865977405536) (lf 1417261) (lf 1417261)) (node (lf 14966972559) (lf 78073312182286) (lf 14966972559) (lf 14966972559)) (node (lf 8389566517) (lf 7231970434992514236436) (lf 8389566517) (lf 8389566517)) (lf 3539315)))) (node (node (node (node (lf 1138821) (lf 107212585435160) (lf 1138821) (lf 1138821)) (node (lf 1062952877763625100) (lf 1117024658312331376) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7852433429) (lf 999897533499818004) (lf 7852433429) (lf 7852433429)) (node (lf 2023655) (lf 1071938082557263892) (lf 2023655) (lf 2023655))) (node (node (lf 7526974222789667537028) (lf 774706006654812190) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1564851) (lf 95667980976168) (lf 1564851) (lf 1564851)) (node (lf 140202833862871) (lf 1112519962998456388) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023611969) (lf 8781713118765142343716) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 10268893333) (lf 963865987097739310) (lf 10268893333) (lf 10268893333)) (node (lf 139100906021021) (lf 8412670147600688250910) (lf 139100906021021) (lf 139100906021021)) (node (lf 16712081639) (lf 7305604284502109274124) (lf 16712081639) (lf 16712081639)) (lf 3408169)) (node (node (lf 11208532131) (lf 116561319460936) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276495052932) (lf 135805658841139) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407411994799) (lf 8191093037137563779086) (lf 131407411994799) (lf 131407411994799)) (lf 3490135))) (node (node (node (lf 1409392645) (lf 123154967126112) (lf 1409392645) (lf 1409392645)) (node (lf 16174817455) (lf 98966516662324) (lf 16174817455) (lf 16174817455)) (node (lf 14967038151) (lf 1071955127940530202) (lf 14967038151) (lf 14967038151)) (node (lf 17114833147) (lf 846761397710192666) (lf 17114833147) (lf 17114833147))) (node (node (lf 1187981) (lf 95666840125480) (lf 1187981) (lf 1187981)) (node (lf 3825541145) (lf 1135001674567352364) (lf 3825541145) (lf 3825541145)) (node (lf 70925010329681) (lf 108860242059334) (lf 70925010329681) (lf 70925010329681)) (node (lf 3227907) (lf 1071960072789819452) (lf 3227907) (lf 3227907))) (node (node (lf 6862900449933387776138) (lf 954870335466537012) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362592315) (lf 7084387488397454164012) (lf 4362592315) (lf 4362592315)) (node (lf 16040960235) (lf 846753701128798220) (lf 16040960235) (lf 16040960235)) (lf 3424565)) (node (node (lf 8412526040113556504708) (lf 1008922877850550356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 180325276262468) (lf 76973800554508) (lf 180325276262468) (lf 180325276262468)) (node (lf 16175194349) (lf 882783600880680974) (lf 16175194349) (lf 16175194349)) (lf 3391845))) (node (node (node (lf 1105927) (lf 1026927927625547800) (lf 1105927) (lf 1105927)) (node (lf 1482931) (lf 9664266280) (lf 1482931) (lf 1482931)) (node (lf 136354475983000) (lf 882808893070671932) (lf 136354475983000) (lf 136354475983000)) (node (lf 8389566573) (lf 1062934181703188506) (lf 8389566573) (lf 8389566573))) (node (node (lf 10182836929063844724740) (lf 136348770959400) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 138001528627387) (lf 1135009371148746810) (lf 138001528627387) (lf 138001528627387)) (node (lf 59930162520133) (lf 1062971565836959838) (lf 59930162520133) (lf 59930162520133)) (node (lf 3326221) (lf 107760730112068) (lf 3326221) (lf 3326221))) (node (node (lf 2080595983) (lf 954870335869190202) (lf 2080595983) (lf 2080595983)) (node (lf 17114325179) (lf 9298023799943902789678) (lf 17114325179) (lf 17114325179)) (node (lf 13429734148749317144620) (lf 999876089399083020) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3326269)) (node (node (lf 1333096278779019300) (lf 1080981571400237142) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1925339) (lf 806234502782550030) (lf 1925339) (lf 1925339)) (node (lf 2056371) (lf 6051225691885624573972) (lf 2056371) (lf 2056371)) (lf 3309935))) (node (node (node (lf 9664774276) (lf 116558702665812) (lf 9664774276) (lf 9664774276)) (node (lf 6936804533563976614036) (lf 1144031962760986710) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1567320846489043028) (lf 891820490371940420) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 140204578824383) (lf 8191237164420267802660) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 2080579607) (lf 1026915282369413164) (lf 2080579607) (lf 2080579607)) (node (lf 68723839311925) (lf 1135032460892930148) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443547813) (lf 639588118269378572) (lf 16443547813) (lf 16443547813)) (node (lf 3195163) (lf 1071965571556163654) (lf 3195163) (lf 3195163))) (node (node (lf 999903581552459918) (lf 963875882702389312) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 581699) (lf 9371954912317672259668) (lf 581699) (lf 581699)) (node (lf 9298240007367613317292) (lf 8191020979543525720078) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3162443)) (node (node (lf 4094009357) (lf 1144037463741677664) (lf 4094009357) (lf 4094009357)) (node (lf 184724396580936) (lf 1062947927880466446) (lf 184724396580936) (lf 184724396580936)) (node (lf 16980582645) (lf 8707709960891962720276) (lf 16980582645) (lf 16980582645)) (lf 3424633))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (node (lf 59926403915789) (lf 1117018061242564708) (lf 59926403915789) (lf 59926403915789)) (node (lf 5704933395) (lf 78073915924494) (lf 5704933395) (lf 5704933395)) (node (lf 16980549845) (lf 8191237155624174780436) (lf 16980549845) (lf 16980549845))) (node (node (lf 1171595) (lf 123158389817440) (lf 1171595) (lf 1171595)) (node (lf 466995) (lf 1144037460319125600) (lf 466995) (lf 466995)) (node (lf 1826911) (lf 135802840023108) (lf 1826911) (lf 1826911)) (node (lf 1148553160883421374) (lf 8191246171619522560036) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10671562903) (lf 1116999921515298860) (lf 10671562903) (lf 10671562903)) (node (lf 11658900736126696767532) (lf 1144046257217454192) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1892455) (lf 5682263784414951669772) (lf 1892455) (lf 1892455)) (node (lf 3178785) (lf 129750962896976) (lf 3178785) (lf 3178785))) (node (node (lf 6510092319) (lf 1026927930309902400) (lf 6510092319) (lf 6510092319)) (node (lf 1859779) (lf 8855473106447699329120) (lf 1859779) (lf 1859779)) (node (lf 62129856897071) (lf 7231817309306648477710) (lf 62129856897071) (lf 62129856897071)) (lf 3178833))) (node (node (node (lf 1204359) (lf 13087408168) (lf 1204359) (lf 1204359)) (node (lf 11142328850567594819598) (lf 1144046259834699888) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443416773) (lf 98416223846420) (lf 16443416773) (lf 16443416773)) (node (lf 1693419988264583224) (lf 8781713109969049321492) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 148436083138566) (lf 837756396606275614) (lf 148436083138566) (lf 148436083138566)) (node (lf 2023615) (lf 783720903631814700) (lf 2023615) (lf 2023615)) (node (lf 140202699514015) (lf 135802974240838) (lf 140202699514015) (lf 140202699514015)) (node (lf 70926889525313) (lf 8191237177614407335996) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 12416393365) (lf 1035923581135798318) (lf 12416393365) (lf 12416393365)) (node (lf 139101174472877) (lf 1008911876090232872) (lf 139101174472877) (lf 139101174472877)) (node (lf 16644964582) (lf 693631317019148300) (lf 16644964582) (lf 16644964582)) (lf 3162411)) (node (node (lf 55528357437477) (lf 126456924258376) (lf 55528357437477) (lf 55528357437477)) (node (lf 12027664485213765386246) (lf 806234502648332300) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9372026984762365821102) (lf 7305757407988951777294) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3277149))) (node (node (node (lf 4630814725) (lf 131954482741360) (lf 4630814725) (lf 4630814725)) (node (lf 16174817425) (lf 131951865495664) (lf 16174817425) (lf 16174817425)) (node (lf 14430150809) (lf 1112496871106445348) (lf 14430150809) (lf 14430150809)) (node (lf 17114816699) (lf 882790194729222170) (lf 17114816699) (lf 17114816699))) (node (node (lf 5570256915) (lf 13086818344) (lf 5570256915) (lf 5570256915)) (node (lf 16711622837) (lf 1135002774078980142) (lf 16711622837) (lf 16711622837)) (node (lf 1056865) (lf 129749620490291) (lf 1056865) (lf 1056865)) (node (lf 3482023) (lf 8781713131959281877052) (lf 3482023) (lf 3482023))) (node (node (lf 86322065875085) (lf 1080962875944468532) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228341791) (lf 8265006130714777223212) (lf 4228341791) (lf 4228341791)) (node (lf 1941613) (lf 7305793435686459179020) (lf 1941613) (lf 1941613)) (lf 3473719)) (node (node (lf 3154436131) (lf 1080980468130512980) (lf 3154436131) (lf 3154436131)) (node (lf 1695949) (lf 1112518859728715788) (lf 1695949) (lf 1695949)) (node (lf 811059) (lf 891790800135438350) (lf 811059) (lf 811059)) (lf 3457383))) (node (node (node (lf 1171591) (lf 86871888125982) (lf 1171591) (lf 1171591)) (node (lf 31339638464533) (lf 1080958478233501740) (lf 31339638464533) (lf 31339638464533)) (node (lf 1007707) (lf 103362079621180) (lf 1007707) (lf 1007707)) (node (lf 139105000128748) (lf 999883788262293530) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 99516339658901) (lf 139651063988264) (lf 99516339658901) (lf 99516339658901)) (node (lf 9224227824150620029082) (lf 1008922875233304660) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 64328208785445) (lf 1071986461069115443) (lf 64328208785445) (lf 64328208785445)) (node (lf 3326223) (lf 1062957272789778500) (lf 3326223) (lf 3326223))) (node (node (lf 6375596047) (lf 1080966174479351866) (lf 6375596047) (lf 6375596047)) (node (lf 1581121) (lf 8855446063959214129210) (lf 1581121) (lf 1581121)) (node (lf 139104396091621) (lf 8781650055176219508748) (lf 139104396091621) (lf 139104396091621)) (lf 3178821)) (node (node (lf 7181131821) (lf 1026943873429831776) (lf 7181131821) (lf 7181131821)) (node (lf 13758931085) (lf 882783600276701198) (lf 13758931085) (lf 13758931085)) (node (lf 2007157) (lf 693635715065659412) (lf 2007157) (lf 2007157)) (lf 3506545)))) (node (node (node (node (lf 286727) (lf 3416479) (lf 286727) (lf 286727)) (node (lf 15906218149) (lf 1144039659006836836) (lf 15906218149) (lf 15906218149)) (node (lf 14698586323) (lf 846775146168942612) (lf 14698586323) (lf 14698586323)) (node (lf 16443416757) (lf 891794095449096212) (lf 16443416757) (lf 16443416757))) (node (node (lf 147337511018500) (lf 131951865454704) (lf 147337511018500) (lf 147337511018500)) (node (lf 417815) (lf 774706007795662878) (lf 417815) (lf 417815)) (node (lf 69825364451415) (lf 1062957271447273523) (lf 69825364451415) (lf 69825364451415)) (node (lf 70927023841377) (lf 999889283538616356) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 14429708439) (lf 1144021519279570988) (lf 14429708439) (lf 14429708439)) (node (lf 106115557187757) (lf 6862963501421172195358) (lf 106115557187757) (lf 106115557187757)) (node (lf 13208400242012120989734) (lf 666609716033650700) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3326241) (lf 1071978765695696990) (lf 3326241) (lf 3326241))) (node (node (lf 158336117375006) (lf 1080971125838446656) (lf 158336117375006) (lf 158336117375006)) (node (lf 11953868501719538221060) (lf 9298276029010826690656) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13503584177088541573222) (lf 8707556835206096961550) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3293521))) (node (node (node (lf 1335435) (lf 107214464483380) (lf 1335435) (lf 1335435)) (node (lf 16040583343) (lf 1144050657881211000) (lf 16040583343) (lf 16040583343)) (node (lf 1098995421161226388) (lf 891811142845382682) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2039993) (lf 7231862351899992031258) (lf 2039993) (lf 2039993))) (node (node (lf 6420178585566483398790) (lf 1008893187278503966) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4362543157) (lf 94568469561388) (lf 4362543157) (lf 4362543157)) (node (lf 9371954918371161129118) (lf 1062958375723958342) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926620958785) (lf 891816085681651772) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 50031738707987) (lf 1116988374428614702) (lf 50031738707987) (lf 50031738707987)) (node (lf 139100905971869) (lf 1080987063388209192) (lf 139100905971869) (lf 139100905971869)) (node (lf 7315742819) (lf 738667310071709708) (lf 7315742819) (lf 7315742819)) (lf 3309867)) (node (node (lf 88255274378863047984037892) (lf 136352529055816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 963883583311200390) (lf 882803942651101196) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 70926084202605) (lf 8781496933888400261134) (lf 70926084202605) (lf 70926084202605)) (lf 3211615))) (node (node (node (lf 1613957) (lf 139651064135806) (lf 1613957) (lf 1613957)) (node (lf 131954281660560) (lf 810734804009386014) (lf 131954281660560) (lf 131954281660560)) (node (lf 16711950549) (lf 135800692539428) (lf 16711950549) (lf 16711950549)) (node (lf 8658067579) (lf 882790197950447642) (lf 8658067579) (lf 8658067579))) (node (node (lf 14161191059) (lf 123154631229480) (lf 14161191059) (lf 14161191059)) (node (lf 1116998273120764056) (lf 864793393506025530) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 6913040483) (lf 130849266335795) (lf 6913040483) (lf 6913040483)) (node (lf 3424519) (lf 8191246189211708604484) (lf 3424519) (lf 3424519))) (node (node (lf 86321998758028) (lf 1135006071473012788) (lf 86321998758028) (lf 86321998758028)) (node (lf 8523341855) (lf 8412724198492798189612) (lf 8523341855) (lf 8523341855)) (node (lf 59930565189677) (lf 8781532961585907662860) (lf 59930565189677) (lf 59930565189677)) (lf 3391803)) (node (node (lf 11745419399) (lf 1135023667417153620) (lf 11745419399) (lf 11745419399)) (node (lf 1679499) (lf 1112519959240359948) (lf 1679499) (lf 1679499)) (node (lf 2007267) (lf 78073916162062) (lf 2007267) (lf 2007267)) (lf 3195245))) (node (node (node (lf 13355835527) (lf 107213927710764) (lf 13355835527) (lf 13355835527)) (node (lf 93091568007182266614972436) (lf 954862086713409588) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16846151899) (lf 1112518862949941308) (lf 16846151899) (lf 16846151899)) (node (lf 1139548161054703804) (lf 7305757420083579682852) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 117110136348821) (lf 878304193461829676) (lf 117110136348821) (lf 117110136348821)) (node (lf 35738222026805) (lf 1135023664799907924) (lf 35738222026805) (lf 35738222026805)) (node (lf 15369789637) (lf 130850474614894) (lf 15369789637) (lf 15369789637)) (node (lf 3195157) (lf 1071965570347958342) (lf 3195157) (lf 3195157))) (node (node (lf 105014032031887) (lf 1135014320964337722) (lf 105014032031887) (lf 105014032031887)) (node (lf 8657575993) (lf 8855446067257749012544) (lf 8657575993) (lf 8657575993)) (node (lf 130307497500845) (lf 1071933685718958092) (lf 130307497500845) (lf 130307497500845)) (lf 3293509)) (node (node (lf 1342130966965370924) (lf 1080987063388209219) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 16040714439) (lf 1112497969141694478) (lf 16040714439) (lf 16040714439)) (node (lf 8121131061) (lf 738671708118220820) (lf 8121131061) (lf 8121131061)) (lf 3424627)))) (node (node (node (node (lf 548899) (lf 3441023) (lf 548899) (lf 548899)) (node (lf 103915460010125) (lf 1117019160754192486) (lf 103915460010125) (lf 103915460010125)) (node (lf 5704933397) (lf 98416223453204) (lf 5704933397) (lf 5704933397)) (node (lf 974935) (lf 891794098670321684) (lf 974935) (lf 974935))) (node (node (lf 112711552868493) (lf 138551552606332) (lf 112711552868493) (lf 112711552868493)) (node (lf 1515687) (lf 1080950782457413662) (lf 1515687) (lf 1515687)) (node (lf 12913288357932669026334) (lf 1071964470836232243) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 70927023808577) (lf 8707863092075386617892) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 1677910037) (lf 95666840338478) (lf 1677910037) (lf 1677910037)) (node (lf 103916399665309) (lf 8412526032412612132894) (lf 103916399665309) (lf 103916399665309)) (node (lf 9076870067985174806694) (lf 666609719254876172) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309861)) (node (node (lf 303139) (lf 1135014321366990912) (lf 303139) (lf 303139)) (node (lf 1026937276964839618) (lf 9372063014101892137072) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 140203907735783) (lf 7231862345302922264590) (lf 140203907735783) (lf 140203907735783)) (lf 3408215))) (node (node (node (lf 1597603) (lf 9664815176) (lf 1597603) (lf 1597603)) (node (lf 11745468561) (lf 10470162472) (lf 11745468561) (lf 11745468561)) (node (lf 12618104419007622332438) (lf 999897533902471194) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8523833403) (lf 8707601877799440515098) (lf 8523833403) (lf 8523833403))) (node (node (lf 9731956877) (lf 1116999920575774750) (lf 9731956877) (lf 9731956877)) (node (lf 4362543145) (lf 1026915283510263852) (lf 4362543145) (lf 4362543145)) (node (lf 6510338129) (lf 1071965574978715718) (lf 6510338129) (lf 6510338129)) (node (lf 116061638501487749844697152) (lf 891816088902877244) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 1270064576834265106) (lf 864790093830291508) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 9298010295745849426076) (lf 7084360466799689891884) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 909419) (lf 738667313292935180) (lf 909419) (lf 909419)) (lf 3522863)) (node (node (lf 810742502000967812) (lf 139651063988296) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120453701) (lf 1112497969007476748) (lf 44535120453701) (lf 44535120453701)) (node (lf 1657395039200723052) (lf 8191237152325639897102) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3514795))) (node (node (node (lf 11074183301) (lf 107212584845336) (lf 11074183301) (lf 11074183301)) (node (lf 483379) (lf 1008893187614048286) (lf 483379) (lf 483379)) (node (lf 136354475983060) (lf 1071946878650048548) (lf 136354475983060) (lf 136354475983060)) (node (lf 8658067565) (lf 8781541976481743814682) (lf 8658067565) (lf 8658067565))) (node (node (lf 46730922074131) (lf 126453166161960) (lf 46730922074131) (lf 46730922074131)) (node (lf 8254890043) (lf 1026922980091658298) (lf 8254890043) (lf 8254890043)) (node (lf 15504007331) (lf 8590909520) (lf 15504007331) (lf 15504007331)) (node (lf 3244301) (lf 999906875724660804) (lf 3244301) (lf 3244301))) (node (node (lf 103364630315148) (lf 864793392365174842) (lf 103364630315148) (lf 103364630315148)) (node (lf 17114341567) (lf 9371954890327439704108) (lf 17114341567) (lf 17114341567)) (node (lf 68727060930605) (lf 8707754992490189996044) (lf 68727060930605) (lf 68727060930605)) (lf 3195197)) (node (node (lf 1333096278779019300) (lf 1026938372113596502) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1695883) (lf 806225706689396750) (lf 1695883) (lf 1695883)) (node (lf 2023603) (lf 8781713106670514438158) (lf 2023603) (lf 2023603)) (lf 3342701))) (node (node (node (lf 10268844165) (lf 105563586388032) (lf 10268844165) (lf 10268844165)) (node (lf 134702859460773) (lf 123154966773832) (lf 134702859460773) (lf 134702859460773)) (node (lf 1126021967331868826) (lf 103362683920444) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 115457138711704186634747966) (lf 846766898489557028) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 7822230218758660702340) (lf 954870334929666092) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 68723570860085) (lf 1117015863360159840) (lf 68723570860085) (lf 68723570860085)) (node (lf 15906676933) (lf 6936615359831718608908) (lf 15906676933) (lf 15906676933)) (node (lf 3408153) (lf 999907977518104646) (lf 3408153) (lf 3408153))) (node (node (lf 855771350710796430) (lf 107215269199936) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115624304824) (lf 9298239982621621616704) (lf 106115624304824) (lf 106115624304824)) (node (lf 8855504637150434525356) (lf 7231790287708884205582) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3375433)) (node (node (lf 4094009381) (lf 1135030260728823904) (lf 4094009381) (lf 4094009381)) (node (lf 16040714383) (lf 135799216144398) (lf 16040714383) (lf 16040714383)) (node (lf 7852564565) (lf 7305757411287486660628) (lf 7852564565) (lf 7852564565)) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 13087506576) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 1117024662070427760) (lf 1433647) (lf 1433647)) (node (lf 12544308434414017740820) (lf 1062947928283119636) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023639) (lf 81372451045396) (lf 2023639) (lf 2023639))) (node (node (lf 7527046280383705464964) (lf 878296495940796446) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466535) (lf 102265050841128) (lf 1466535) (lf 1466535)) (node (lf 123710025162911) (lf 135802840416324) (lf 123710025162911) (lf 123710025162911)) (node (lf 70926889590897) (lf 1062939680603734052) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 10268893333) (lf 1008901983371526190) (lf 10268893333) (lf 10268893333)) (node (lf 106115557138605) (lf 8855446048566051340318) (lf 106115557138605) (lf 106115557138605)) (node (lf 16712081637) (lf 693631313797922828) (lf 16712081637) (lf 16712081637)) (lf 3424553)) (node (node (lf 15235063971) (lf 117660831105096) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 806222408020246540) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140203773452463) (lf 8707601871202370748430) (lf 140203773452463) (lf 140203773452463)) (lf 3539287))) (node (node (node (lf 2483134469) (lf 123158389719136) (lf 2483134469) (lf 2483134469)) (node (lf 16174669969) (lf 102265051545658) (lf 16174669969) (lf 16174669969)) (node (lf 14967038103) (lf 1112519960179884058) (lf 14967038103) (lf 14967038103)) (node (lf 16980599019) (lf 8191201130125690634266) (lf 16980599019) (lf 16980599019))) (node (node (lf 1204243) (lf 107214463729704) (lf 1204243) (lf 1204243)) (node (lf 8120639529) (lf 1144008873822109740) (lf 8120639529) (lf 8120639529)) (node (lf 6510338129) (lf 135802974634054) (lf 6510338129) (lf 6510338129)) (node (lf 3252619) (lf 103362683600956) (lf 3252619) (lf 3252619))) (node (node (lf 8043492070650799079562) (lf 1008905281906409524) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362592303) (lf 837764093523214380) (lf 4362592303) (lf 4362592303)) (node (lf 15906726115) (lf 8191201122429109239820) (lf 15906726115) (lf 15906726115)) (lf 3473717)) (node (node (lf 1026919682631049348) (lf 1026937272601968724) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 745539) (lf 135799081926668) (lf 745539) (lf 745539)) (node (lf 16175194349) (lf 891790796914212878) (lf 16175194349) (lf 16175194349)) (lf 3457381))) (node (node (node (lf 1543626759) (lf 1080947482781679640) (lf 1543626759) (lf 1543626759)) (node (lf 1532083) (lf 123154966773800) (lf 1532083) (lf 1532083)) (node (lf 136354475966616) (lf 882808889044140092) (lf 136354475966616) (lf 136354475966616)) (node (lf 8389500989) (lf 1071941381092147226) (lf 8389500989) (lf 8389500989))) (node (node (lf 10182981044251920580612) (lf 136352529055784) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 138001394393243) (lf 1144016570403504186) (lf 138001394393243) (lf 138001394393243)) (node (lf 59930162520101) (lf 1071978764487606323) (lf 59930162520101) (lf 59930162520101)) (node (lf 3162383) (lf 8707863109667572662340) (lf 3162383) (lf 3162383))) (node (node (lf 6375596059) (lf 1008908580441292858) (lf 6375596059) (lf 6375596059)) (node (lf 12819226783) (lf 8412724199592309817390) (lf 12819226783) (lf 12819226783)) (node (lf 13429788193594314407980) (lf 1062926485121794060) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3350935)) (node (node (lf 162731479343142) (lf 1117010364661170262) (lf 162731479343142) (lf 162731479343142)) (node (lf 1794187) (lf 846754799298174990) (lf 1794187) (lf 1794187)) (node (lf 1859795) (lf 7231817312605183361044) (lf 1859795) (lf 1859795)) (lf 3375473))) (node (node (node (lf 10201645188) (lf 116561320050772) (lf 10201645188) (lf 10201645188)) (node (lf 9002857885867424759972) (lf 1035951069262037088) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 191321466421332) (lf 891820486345408580) (lf 191321466421332) (lf 191321466421332)) (node (lf 140203773386943) (lf 8707745998485074772004) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 5838675991) (lf 1026927928967725100) (lf 5838675991) (lf 5838675991)) (node (lf 68723570810925) (lf 1080990364876013670) (lf 68723570810925) (lf 68723570810925)) (node (lf 15369543845) (lf 8190993956846249820172) (lf 15369543845) (lf 15369543845)) (node (lf 3244315) (lf 1062971565098647632) (lf 3244315) (lf 3244315))) (node (node (lf 999903581552427150) (lf 963877535526600768) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 811075) (lf 9298185950421209350228) (lf 811075) (lf 811075)) (node (lf 1957999) (lf 8707529813608332689422) (lf 1957999) (lf 1957999)) (lf 3195211)) (node (node (lf 7315365933) (lf 1035953267949748324) (lf 7315365933) (lf 7315365933)) (node (lf 184725470322760) (lf 1062927585371848718) (lf 184725470322760) (lf 184725470322760)) (node (lf 16712114405) (lf 8781496937186935144468) (lf 16712114405) (lf 16712114405)) (lf 3449251))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 286725) (lf 286725)) (node (lf 59927477723149) (lf 1117018065000661092) (lf 59927477723149) (lf 59927477723149)) (node (lf 6107619411) (lf 98415821193230) (lf 6107619411) (lf 6107619411)) (node (lf 16980549813) (lf 8707745989688981749780) (lf 16980549813) (lf 16980549813))) (node (node (lf 1269899) (lf 125354795688036) (lf 1269899) (lf 1269899)) (node (lf 466983) (lf 774704908015599640) (lf 466983) (lf 466983)) (node (lf 69825498701911) (lf 999906881429028932) (lf 69825498701911) (lf 69825498701911)) (node (lf 9408965512754617893054) (lf 8707755005684329529380) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10671546515) (lf 1135001673426501676) (lf 10671546515) (lf 10671546515)) (node (lf 11658900734477227950124) (lf 1135043456009207928) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 61029808365639) (lf 6051198665889813790732) (lf 61029808365639) (lf 61029808365639)) (node (lf 3211553) (lf 130850474541136) (lf 3211553) (lf 3211553))) (node (node (lf 6510092313) (lf 1035933476740448320) (lf 6510092313) (lf 6510092313)) (node (lf 1613893) (lf 9150666047623862812768) (lf 1613893) (lf 1613893)) (node (lf 69826572574767) (lf 7305604285601620901902) (lf 69826572574767) (lf 69826572574767)) (lf 3211601))) (node (node (node (lf 1335431) (lf 107213927612460) (lf 1335431) (lf 1335431)) (node (lf 11745419407) (lf 1135043454868357240) (lf 11745419407) (lf 11745419407)) (node (lf 14295802005) (lf 806234503587856410) (lf 14295802005) (lf 14295802005)) (node (lf 1693423836756623416) (lf 1062930884510711828) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 148437156880390) (lf 878304192522305566) (lf 148437156880390) (lf 148437156880390)) (node (lf 2023575) (lf 810742501396086828) (lf 2023575) (lf 2023575)) (node (lf 9371954918371161194702) (lf 999907980940656710) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70926889394241) (lf 8707746011679214305340) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1515673) (lf 1035935128356700206) (lf 1515673) (lf 1515673)) (node (lf 139101174472861) (lf 1135012667535654952) (lf 139101174472861) (lf 139101174472861)) (node (lf 16644964580) (lf 6936714439023520940044) (lf 16644964580) (lf 16644964580)) (lf 3195179)) (node (node (lf 55528894308389) (lf 131950724382792) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027736542807803314182) (lf 1112479277309526028) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9372026984762097385646) (lf 846754800640425998) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3293533))) (node (node (node (lf 1155205) (lf 136349106659448) (lf 1155205) (lf 1155205)) (node (lf 105564794618000) (lf 136349912006776) (lf 105564794618000) (lf 105564794618000)) (node (lf 16711950551) (lf 891811143516471332) (lf 16711950551) (lf 16711950551)) (node (lf 16846250171) (lf 8191237158922709663770) (lf 16846250171) (lf 16846250171))) (node (node (lf 82814444134824463330082835) (lf 116557561364520) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12953526425) (lf 837768497206870068) (lf 12953526425) (lf 12953526425)) (node (lf 8657838161) (lf 129754385449040) (lf 8657838161) (lf 8657838161)) (node (lf 3514795) (lf 1062952874743267388) (lf 3514795) (lf 3514795))) (node (node (lf 103914386186389) (lf 1080971125033140276) (lf 103914386186389) (lf 103914386186389)) (node (lf 8523341883) (lf 9298023798844391161900) (lf 8523341883) (lf 8523341883)) (node (lf 62129722712165) (lf 882782498147827724) (lf 62129722712165) (lf 62129722712165)) (lf 3506487)) (node (node (lf 6912598055) (lf 1080980471888609364) (lf 6912598055) (lf 6912598055)) (node (lf 1679555) (lf 1071933684510515212) (lf 1679555) (lf 1679555)) (node (lf 111830139851395718072385586) (lf 999877188910710798) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3506535))) (node (node (node (lf 1237127) (lf 107212988186654) (lf 1237127) (lf 1237127)) (node (lf 33538661720085) (lf 1135001673762045996) (lf 33538661720085) (lf 33538661720085)) (node (lf 745499) (lf 135802303152188) (lf 745499) (lf 745499)) (node (lf 1139548161054703804) (lf 8781713113267584204826) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 117108525703317) (lf 783720902490964012) (lf 117108525703317) (lf 117108525703317)) (node (lf 1126003273486450842) (lf 1026937273742819412) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 13134604257418382426180) (lf 129750962896947) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3391763) (lf 1071964472044535876) (lf 3391763) (lf 3391763))) (node (node (lf 52228882915343) (lf 1080971125435793466) (lf 52228882915343) (lf 52228882915343)) (node (lf 8657575999) (lf 9298167921729048674362) (lf 8657575999) (lf 8657575999)) (node (lf 139104396091565) (lf 999876091680899084) (lf 139104396091565) (lf 139104396091565)) (lf 3195205)) (node (node (lf 7181131823) (lf 1035951068926492768) (lf 7181131823) (lf 7181131823)) (node (lf 15906480269) (lf 1112496869630050318) (lf 15906480269) (lf 15906480269)) (node (lf 8389599349) (lf 6936714443421567451156) (lf 8389599349) (lf 8389599349)) (lf 3539313)))) (node (node (node (node (lf 548871) (lf 3441021) (lf 548871) (lf 548871)) (node (lf 12684992653) (lf 1144039662764933220) (lf 12684992653) (lf 12684992653)) (node (lf 8043744303020015894674) (lf 882803943187972116) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 991351) (lf 8191246162823429537812) (lf 991351) (lf 991351))) (node (node (lf 17985536013) (lf 131954482839664) (lf 17985536013) (lf 17985536013)) (node (lf 93696104730989123072213014) (lf 810734804814692382) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825364418591) (lf 1062957276212330564) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023841345) (lf 1062939679261327396) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 14429642887) (lf 810743599766863918) (lf 14429642887) (lf 14429642887)) (node (lf 106115557187741) (lf 774706002158518302) (lf 106115557187741) (lf 106115557187741)) (node (lf 16040911075) (lf 8191020978444014092300) (lf 16040911075) (lf 16040911075)) (node (lf 3195173) (lf 1071986462277091436) (lf 3195173) (lf 3195173))) (node (node (lf 1297089473536049176) (lf 1116998270033264704) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 11953940559313576148996) (lf 9372063005305799114848) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13503521126143666995246) (lf 8781343811501069385742) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3342673))) (node (node (node (lf 1597579) (lf 107214867136570) (lf 1597579) (lf 1597579)) (node (lf 16040452239) (lf 1144052853146370172) (lf 16040452239) (lf 16040452239)) (node (lf 1761367) (lf 84667764465690) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 7305649328194964455450) (lf 2056315) (lf 2056315))) (node (node (lf 7600770206283894702214) (lf 1008913529518686238) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3825639465) (lf 954857689472204844) (lf 3825639465) (lf 3825639465)) (node (lf 9371954918370892693662) (lf 1062958371697426502) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926084087873) (lf 8191246184813662093372) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 1270046982769172498) (lf 1116999921649516590) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 139100905906333) (lf 1135030259721961512) (lf 139100905906333) (lf 139100905906333)) (node (lf 8255283307) (lf 8191093036038052151308) (lf 8255283307) (lf 8255283307)) (lf 3326251)) (node (node (lf 88255274414894044026257412) (lf 138547794247752) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1035941177349128326) (lf 882782500765073420) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856946257) (lf 846754803861651470) (lf 62129856946257) (lf 62129856946257)) (lf 3277151))) (node (node (node (lf 10000375941) (lf 107212853936152) (lf 10000375941) (lf 10000375941)) (node (lf 131954281644176) (lf 837756401773658142) (lf 131954281644176) (lf 131954281644176)) (node (lf 15101239449) (lf 999897534573559844) (lf 15101239449) (lf 15101239449)) (node (lf 8389615725) (lf 891797393983979546) (lf 8389615725) (lf 8389615725))) (node (node (lf 10403111059) (lf 123158389325864) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 102265050955834) (lf 1531963) (lf 1531963)) (node (lf 7181475939) (lf 130853897093200) (lf 7181475939) (lf 7181475939)) (node (lf 3490055) (lf 8707755023276515573828) (lf 3490055) (lf 3490055))) (node (node (lf 103364630364308) (lf 1135014320561684532) (lf 103364630364308) (lf 103364630364308)) (node (lf 12953575611) (lf 8855446056262632734764) (lf 12953575611) (lf 12953575611)) (node (lf 68726792478765) (lf 882782501369053196) (lf 68726792478765) (lf 68726792478765)) (lf 3440955)) (node (node (lf 15503581351) (lf 1144030866671910996) (lf 15503581351) (lf 15503581351)) (node (lf 1695939) (lf 98415686975500) (lf 1695939) (lf 1695939)) (node (lf 2007219) (lf 8707863079980758712334) (lf 2007219) (lf 2007219)) (lf 3244397))) (node (node (node (lf 13355901063) (lf 107214061928494) (lf 13355901063) (lf 13355901063)) (node (lf 103916265447573) (lf 1008905282241953844) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967070875) (lf 1071960072789655603) (lf 14967070875) (lf 14967070875)) (node (lf 139104597409980) (lf 846766895268331556) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 6641530511650192507012) (lf 864785695783780396) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35738222026797) (lf 1080981568782991446) (lf 35738222026797) (lf 35738222026797)) (node (lf 15369789605) (lf 5460875833932270125068) (lf 15369789605) (lf 15369789605)) (node (lf 3227925) (lf 108860241739846) (lf 3227925) (lf 3227925))) (node (node (lf 122606218076303) (lf 1144016569262653498) (lf 122606218076303) (lf 122606218076303)) (node (lf 11806492703664705601592) (lf 9150593972437638709312) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 139104127393965) (lf 5682263785514463297550) (lf 139104127393965) (lf 139104127393965)) (lf 3342661)) (node (node (lf 1342130966965354530) (lf 1080987068958376032) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 13893165199) (lf 78070694699022) (lf 13893165199) (lf 13893165199)) (node (lf 8389566565) (lf 8191093040436098662420) (lf 8389566565) (lf 8389566565)) (lf 3473779)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211649) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 130304812884133) (lf 1117019164512288870) (lf 130304812884133) (lf 130304812884133)) (node (lf 7852433477) (lf 135799618797588) (lf 7852433477) (lf 7852433477)) (node (lf 2040055) (lf 999880487445594132) (lf 2040055) (lf 2040055))) (node (node (lf 112711552966797) (lf 139648446849150) (lf 112711552966797) (lf 112711552966797)) (node (lf 1515671) (lf 1134993977985957918) (lf 1515671) (lf 1515671)) (node (lf 12913288357932668993566) (lf 1071964475467087940) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 70927023743073) (lf 8781650068370359042084) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 3825410069) (lf 107214061240366) (lf 3825410069) (lf 3825410069)) (node (lf 103916399599773) (lf 8412553054010376405022) (lf 103916399599773) (lf 103916399599773)) (node (lf 16175128805) (lf 6051225687487578062860) (lf 16175128805) (lf 16175128805)) (lf 3326245)) (node (node (lf 319523) (lf 1144019867797536832) (lf 319523) (lf 319523)) (node (lf 954875284410613892) (lf 9372081028500401651824) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 132507192058031) (lf 7305649321597894688782) (lf 132507192058031) (lf 132507192058031)) (lf 3424599))) (node (node (node (lf 7158066364012550996100) (lf 13087408200) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16174669997) (lf 94568470151212) (lf 16174669997) (lf 16174669997)) (node (lf 12618104422856248573974) (lf 1062947928685772826) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255266875) (lf 7231970438291049119770) (lf 8255266875) (lf 8255266875))) (node (node (lf 9731956877) (lf 1135014319085289502) (lf 9731956877) (lf 9731956877)) (node (lf 4362543129) (lf 1080958479038808108) (lf 4362543129) (lf 4362543129)) (node (lf 8657838175) (lf 108860241657907) (lf 8657838175) (lf 8657838175)) (node (lf 3162371) (lf 999902477678149692) (lf 3162371) (lf 3162371))) (node (node (lf 102815008792731) (lf 878307492533633076) (lf 102815008792731) (lf 102815008792731)) (node (lf 9298023808193998979228) (lf 8264952087519248678956) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 876643) (lf 7231970430594467725324) (lf 876643) (lf 876643)) (lf 3375413)) (node (node (lf 1026915284114751620) (lf 963886877818667092) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 180324806475844) (lf 76971183071244) (lf 180324806475844) (lf 180324806475844)) (node (lf 1657386792662171728) (lf 8707745986390446866446) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3309923))) (node (node (node (lf 13221666949) (lf 954870333587488792) (lf 13221666949) (lf 13221666949)) (node (lf 417827) (lf 1134993977180651550) (lf 417827) (lf 417827)) (node (lf 123159665344664) (lf 1071955128611618852) (lf 123159665344664) (lf 123159665344664)) (node (lf 70926889492541) (lf 891797397205205018) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 46732801122323) (lf 131950724382760) (lf 46732801122323) (lf 46732801122323)) (node (lf 94905178124558541550665754) (lf 1080966175620202554) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8634112179769926238370) (lf 16576938064) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3260685) (lf 1062957271447371844) (lf 3260685) (lf 3260685))) (node (node (lf 1302559) (lf 878307492936286266) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 9297969756748374245422) (lf 12819325103) (lf 12819325103)) (node (lf 68726792429613) (lf 8781541968785162420236) (lf 68726792429613) (lf 68726792429613)) (lf 3277117)) (node (node (lf 1333096278779019300) (lf 1026938375871692886) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1794243) (lf 806229005224329230) (lf 1794243) (lf 1794243)) (node (lf 2056419) (lf 1062927585975828494) (lf 2056419) (lf 2056419)) (lf 3211631))) (node (node (node (lf 83572548485252) (lf 107215269888064) (lf 83572548485252) (lf 83572548485252)) (node (lf 134702859460757) (lf 125353990062152) (lf 134702859460757) (lf 134702859460757)) (node (lf 8389353557) (lf 135802303545404) (lf 8389353557) (lf 8389353557)) (node (lf 115457138711701987074490430) (lf 7305793448880598712356) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 7822230220957683957892) (lf 1008900883859898412) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 68723570860077) (lf 1135030261869674592) (lf 68723570860077) (lf 68723570860077)) (node (lf 15906676901) (lf 7231763265011608305676) (lf 15906676901) (lf 15906676901)) (node (lf 3490073) (lf 8781713137456840015942) (lf 3490073) (lf 3490073))) (node (node (lf 999886538786652302) (lf 954868683447631936) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1597507) (lf 9298276011418640646208) (lf 1597507) (lf 1597507)) (node (lf 9298240007368015970476) (lf 7305577264003856629774) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3490121)) (node (node (lf 3020201997) (lf 1135030264486920288) (lf 3020201997) (lf 3020201997)) (node (lf 62128917192777) (lf 999897533097164814) (lf 62128917192777) (lf 62128917192777)) (node (lf 7852564533) (lf 846758099175309332) (lf 7852564533) (lf 7852564533)) (lf 3375481)))) (node (node (node (node (lf 1335429) (lf 86871083409438) (lf 1335429) (lf 1335429)) (node (lf 3154436111) (lf 1135039056821846128) (lf 3154436111) (lf 3154436111)) (node (lf 14295916741) (lf 1112518860265586708) (lf 14295916741) (lf 14295916741)) (node (lf 2039929) (lf 8707863083279293595668) (lf 2039929) (lf 2039929))) (node (node (lf 7527046286980775231620) (lf 783713205909569566) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466519) (lf 123155772080168) (lf 1466519) (lf 1466519)) (node (lf 140202833862863) (lf 108857020432435) (lf 140202833862863) (lf 140202833862863)) (node (lf 70926889590881) (lf 1071946879858491428) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1253527) (lf 1008913530592428078) (lf 1253527) (lf 1253527)) (node (lf 106115557138589) (lf 9298185920734395400222) (lf 106115557138589) (lf 106115557138589)) (node (lf 136355549855972) (lf 8191048000041778364428) (lf 136355549855972) (lf 136355549855972)) (lf 3457321)) (node (node (lf 1017911383462019235) (lf 123154631229512) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1630279) (lf 1112467182681440268) (lf 1630279) (lf 1630279)) (node (lf 9372026984762366017742) (lf 8781388847497343172622) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3178845))) (node (node (node (lf 4630618117) (lf 125353990381668) (lf 4630618117) (lf 4630618117)) (node (lf 12953428113) (lf 116558702706772) (lf 12953428113) (lf 12953428113)) (node (lf 9076798001593970114710) (lf 98416626499610) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 8707709964190497603610) (lf 16980599003) (lf 16980599003))) (node (node (lf 1812111379) (lf 105562444922920) (lf 1812111379) (lf 1812111379)) (node (lf 8120639513) (lf 1008901984512376878) (lf 8120639513) (lf 8120639513)) (node (lf 8657838175) (lf 122052099571763) (lf 8657838175) (lf 8657838175)) (node (lf 3318163) (lf 8707863105269526151228) (lf 3318163) (lf 3318163))) (node (node (lf 8043618172539944263818) (lf 1008913530995081268) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4362592287) (lf 8264979109117012951084) (lf 4362592287) (lf 4362592287)) (node (lf 16846266603) (lf 8707709956493916209164) (lf 16846266603) (lf 16846266603)) (lf 3359031)) (node (node (lf 1368103) (lf 1026937276360065108) (lf 1368103) (lf 1368103)) (node (lf 876611) (lf 999876089398845452) (lf 876611) (lf 876611)) (node (lf 1974511) (lf 8191246159524894654478) (lf 1974511) (lf 1974511)) (lf 3506533))) (node (node (node (lf 2617368583) (lf 1080971123154092056) (lf 2617368583) (lf 2617368583)) (node (lf 1466531) (lf 131951059927080) (lf 1466531) (lf 1466531)) (node (lf 1794139) (lf 891816092325429308) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419772) (lf 84670985928730) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10182981059645284720658) (lf 138547794247720) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 138001528610971) (lf 1008911880117026880) (lf 138001528610971) (lf 138001528610971)) (node (lf 55531981545509) (lf 1071978765091717214) (lf 55531981545509) (lf 55531981545509)) (node (lf 3211535) (lf 8781650085962545086532) (lf 3211535) (lf 3211535))) (node (node (lf 2080563215) (lf 1008913531397734458) (lf 2080563215) (lf 2080563215)) (node (lf 17114325167) (lf 8855446057362144362542) (lf 17114325167) (lf 17114325167)) (node (lf 13429788191944845590572) (lf 1071933684510752780) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3408193)) (node (node (lf 162731479343140) (lf 1117010368419266646) (lf 162731479343140) (lf 162731479343140)) (node (lf 1925259) (lf 846775145766289422) (lf 1925259) (lf 1925259)) (node (lf 1859763) (lf 7305604288900155785236) (lf 1859763) (lf 1859763)) (lf 3441009))) (node (node (node (lf 10201727110) (lf 117658214293590) (lf 10201727110) (lf 10201727110)) (node (lf 9002857885867424759956) (lf 1080987065535823968) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 191323345518682) (lf 1112497972765573188) (lf 191323345518682) (lf 191323345518682)) (node (lf 1148555360443678942) (lf 8781532974780047196196) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 2080563219) (lf 1080958477897957420) (lf 2080563219) (lf 2080563219)) (node (lf 11658630518499585720364) (lf 1135033560404557926) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 134706081079493) (lf 8707502790911056789516) (lf 134706081079493) (lf 134706081079493)) (node (lf 3277083) (lf 1071978764487606352) (lf 3277083) (lf 3277083))) (node (node (lf 8191210140077751713934) (lf 1008911878976176192) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1614019) (lf 9298239993616737894484) (lf 1614019) (lf 1614019)) (node (lf 69826572574827) (lf 8781316789903305113614) (lf 69826572574827) (lf 69826572574827)) (lf 3260747)) (node (node (lf 7315234829) (lf 1035953271707844708) (lf 7315234829) (lf 7315234829)) (node (lf 184725470445649) (lf 1071934784022142990) (lf 184725470445649) (lf 184725470445649)) (node (lf 16712114389) (lf 846758102396534804) (lf 16712114389) (lf 16712114389)) (lf 3473785))))) (node (node (node (node (node (lf 548869) (lf 3375485) (lf 548869) (lf 548869)) (node (lf 12684992677) (lf 1135032459752079460) (lf 12684992677) (lf 12684992677)) (node (lf 5839151123) (lf 806229005626982420) (lf 5839151123) (lf 5839151123)) (node (lf 16443547861) (lf 8781532965983954173972) (lf 16443547861) (lf 16443547861))) (node (node (lf 1155085) (lf 125357413072996) (lf 1155085) (lf 1155085)) (node (lf 516147) (lf 9298023787849274884120) (lf 516147) (lf 516147)) (node (lf 53332690001951) (lf 999906877402497092) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023841401) (lf 8781541981979301953572) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 14429642899) (lf 1135014320024813612) (lf 14429642899) (lf 14429642899)) (node (lf 11658900736126696718380) (lf 1144050655263965304) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 13208400242012121219110) (lf 7231790286609372577804) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3244321) (lf 8781713150650979549278) (lf 3244321) (lf 3244321))) (node (node (lf 158336117096472) (lf 1035935129564659776) (lf 158336117096472) (lf 158336117096472)) (node (lf 55531042054213) (lf 9298240000213807661152) (lf 55531042054213) (lf 55531042054213)) (node (lf 69826438324271) (lf 693632413309550606) (lf 69826438324271) (lf 69826438324271)) (lf 3244369))) (node (node (node (lf 1597575) (lf 95667176431662) (lf 1597575) (lf 1597575)) (node (lf 16040452263) (lf 1135043458626453624) (lf 16040452263) (lf 16040452263)) (node (lf 16443416725) (lf 846775146571595802) (lf 16443416725) (lf 16443416725)) (node (lf 2040053) (lf 1071938083765469204) (lf 2040053) (lf 2040053))) (node (node (lf 148437157003279) (lf 878307491057238046) (lf 148437157003279) (lf 148437157003279)) (node (lf 9076653869361316282518) (lf 837764099160358956) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8265145767599913156766) (lf 1112511167039520838) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70926621089889) (lf 8781532987974186729532) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 1269787) (lf 1080959577409585198) (lf 1269787) (lf 1269787)) (node (lf 103915996946589) (lf 123151745351720) (lf 103915996946589) (lf 103915996946589)) (node (lf 1925227) (lf 7231862344203410636812) (lf 1925227) (lf 1925227)) (lf 3244331)) (node (node (lf 55528894341157) (lf 131954482479176) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736550504384708614) (lf 846775145632071692) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9372022478413690945710) (lf 8191201123528620867598) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3342685))) (node (node (node (lf 1220741) (lf 136352529252472) (lf 1220741) (lf 1220741)) (node (lf 131954281660588) (lf 138548935262332) (lf 131954281660588) (lf 131954281660588)) (node (lf 15101255833) (lf 1112497970618089508) (lf 15101255833) (lf 15101255833)) (node (lf 9372081034554964132026) (lf 8707745992987516633114) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10134659219) (lf 116561319460904) (lf 10134659219) (lf 10134659219)) (node (lf 16711688377) (lf 864790094971142196) (lf 16711688377) (lf 16711688377)) (node (lf 1843422) (lf 129750358917200) (lf 1843422) (lf 1843422)) (node (lf 3358983) (lf 1071960073998024764) (lf 3358983) (lf 3358983))) (node (node (lf 103914386186381) (lf 1116991672963498036) (lf 103914386186381) (lf 103914386186381)) (node (lf 4228243487) (lf 9371810775139363586092) (lf 4228243487) (lf 4228243487)) (node (lf 68727060930667) (lf 8191237151226128269324) (lf 68727060930667) (lf 68727060930667)) (lf 3522871)) (node (node (lf 11745419427) (lf 1117009265149542484) (lf 11745419427) (lf 11745419427)) (node (lf 1794253) (lf 1071955127001006092) (lf 1794253) (lf 1794253)) (node (lf 2023669) (lf 1062927584633421838) (lf 2023669) (lf 2023669)) (lf 3539303))) (node (node (node (lf 1368199) (lf 10470121512) (lf 1368199) (lf 1368199)) (node (lf 93091568025198314593337380) (lf 837768496401563700) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6376087579) (lf 999902483382517820) (lf 6376087579) (lf 6376087579)) (node (lf 139105000128700) (lf 1071941382300352538) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 99516071190661) (lf 878297596391964716) (lf 99516071190661) (lf 99516071190661)) (node (lf 1126004372998078618) (lf 1080980469271363668) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13134604257418382426148) (lf 129750962987116) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3522835) (lf 999907975236288582) (lf 3522835) (lf 3522835))) (node (node (lf 87421577519247) (lf 1116994971498381370) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362575929) (lf 1008911876090298432) (lf 4362575929) (lf 4362575929)) (node (lf 139104127590605) (lf 8781713105571002810380) (lf 139104127590605) (lf 139104127590605)) (lf 3227973)) (node (node (lf 1342104577880981538) (lf 1035951072684589152) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 129756131000460) (lf 891790796242968590) (lf 129756131000460) (lf 129756131000460)) (node (lf 8121131109) (lf 7231862348601457147924) (lf 8121131109) (lf 8121131109)) (lf 3359091)))) (node (node (node (node (lf 286739) (lf 3359103) (lf 286739) (lf 286739)) (node (lf 15906349229) (lf 1080990363735162982) (lf 15906349229) (lf 15906349229)) (node (lf 1744981) (lf 891794094777851924) (lf 1744981) (lf 1744981)) (node (lf 1040503) (lf 8707754996888236507156) (lf 1040503) (lf 1040503))) (node (node (lf 147337511018500) (lf 136352529350776) (lf 147337511018500) (lf 147337511018500)) (node (lf 1515699) (lf 837756402578964510) (lf 1515699) (lf 1515699)) (node (lf 12913288357932669026390) (lf 1062957272185798724) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 70927023808625) (lf 1071946878650286116) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 7895918115861830975622) (lf 864786795295408174) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 139101174472891) (lf 8264916051025648255006) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040911047) (lf 8707529812508821061644) (lf 16040911047) (lf 16040911047)) (lf 3227941)) (node (node (lf 158336117375000) (lf 1116999922857476160) (lf 158336117375000) (lf 158336117375000)) (node (lf 11953940565910645915652) (lf 9372081019704308629600) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13503584177088541573166) (lf 693632416530776078) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3391829))) (node (node (node (lf 1335443) (lf 105562781081664) (lf 1335443) (lf 1335443)) (node (lf 1071961176664227982) (lf 1144052856904466556) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12618104422856248672326) (lf 98416626106394) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8523849851) (lf 738675006653104154) (lf 8523849851) (lf 8523849851))) (node (node (lf 7600842263877932630150) (lf 1026927928028200990) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3825639449) (lf 963864888726962220) (lf 3825639449) (lf 3825639449)) (node (lf 9371950412022486253726) (lf 1112518863621029958) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 116061638510497148659695712) (lf 8707755018878469062716) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 1270064574955216914) (lf 1135014320159031342) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 7084401006900703232156) (lf 8412499018511429255212) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 893035) (lf 8707601870102859120652) (lf 893035) (lf 893035)) (lf 3359023)) (node (node (lf 99517413499043) (lf 138551552344136) (lf 99517413499043) (lf 99517413499043)) (node (lf 1035945575395639430) (lf 1112496869495832588) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 70926084202577) (lf 7305793436785970806798) (lf 70926084202577) (lf 70926084202577)) (lf 3318163))) (node (node (node (lf 11074117765) (lf 878300893584719896) (lf 11074117765) (lf 11074117765)) (node (lf 1466419) (lf 86871082860574) (lf 1466419) (lf 1466419)) (node (lf 16711852185) (lf 1062947929356861476) (lf 16711852185) (lf 16711852185)) (node (lf 68727732019261) (lf 8191246166121964421146) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14161240211) (lf 125353654517800) (lf 14161240211) (lf 14161240211)) (node (lf 4228358203) (lf 954865386053599290) (lf 4228358203) (lf 4228358203)) (node (lf 106993846205060452603936802) (lf 135805658841168) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3178765) (lf 8781541999571487998020) (lf 3178765) (lf 3178765))) (node (node (lf 103364630364300) (lf 1144013270727770164) (lf 103364630364300) (lf 103364630364300)) (node (lf 12953575599) (lf 9150593961442522431532) (lf 12953575599) (lf 12953575599)) (node (lf 68727060930661) (lf 891789697402585100) (lf 68727060930661) (lf 68727060930661)) (lf 3522875)) (node (node (lf 15503515783) (lf 1008923973604081750) (lf 15503515783) (lf 15503515783)) (node (lf 1794255) (lf 135799082319884) (lf 1794255) (lf 1794255)) (node (lf 2056439) (lf 8781650056275731136526) (lf 2056439) (lf 2056439)) (lf 3260781))) (node (node (node (lf 13356032135) (lf 107214464581684) (lf 13356032135) (lf 13356032135)) (node (lf 101716973625493) (lf 1135006071808557108) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698569883) (lf 103362683437107) (lf 14698569883) (lf 14698569883)) (node (lf 2089087) (lf 8191201135623248773156) (lf 2089087) (lf 2089087))) (node (node (lf 7822122132367603810436) (lf 878307491996762156) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 68723839311931) (lf 1135024764311535702) (lf 68723839311931) (lf 68723839311931)) (node (lf 130307497681093) (lf 5682236762817187397644) (lf 130307497681093) (lf 130307497681093)) (node (lf 3277077) (lf 8707863110767084290118) (lf 3277077) (lf 3277077))) (node (node (lf 122608365592731) (lf 1144021520219095098) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953575613) (lf 9298167925027583557696) (lf 12953575613) (lf 12953575613)) (node (lf 9298240007368016167116) (lf 6051198666989325418510) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3162439)) (node (node (lf 1342130966965370914) (lf 1117015862219309152) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 16040845519) (lf 98415820800014) (lf 16040845519) (lf 16040845519)) (node (lf 8389566549) (lf 8707601874500905631764) (lf 8389566549) (lf 8389566549)) (lf 3506547)))) (node (node (node (node (lf 1106053) (lf 3309953) (lf 1106053) (lf 1106053)) (node (lf 130303739076749) (lf 1135033563021803622) (lf 130303739076749) (lf 130303739076749)) (node (lf 5704818709) (lf 999880487445356564) (lf 5704818709) (lf 5704818709)) (node (lf 2089207) (lf 1062930883168305172) (lf 2089207) (lf 2089207))) (node (node (lf 6346382602072256233604) (lf 139651064234110) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 2023609) (lf 94568469332008) (lf 2023609) (lf 2023609)) (node (lf 140202833862875) (lf 1071964471440556100) (lf 140202833862875) (lf 140202833862875)) (node (lf 70927023743041) (lf 999889285820432420) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 1261038683667218452) (lf 954870335063883822) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 139100906021037) (lf 1008893184392626206) (lf 139100906021037) (lf 139100906021037)) (node (lf 16711999717) (lf 7231817308207136849932) (lf 16711999717) (lf 16711999717)) (lf 3375401)) (node (node (lf 811043) (lf 1144021520621748288) (lf 811043) (lf 811043)) (node (lf 1026932878448541828) (lf 9372081032898448162936) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 140203907735727) (lf 738668409583337486) (lf 140203907735727) (lf 140203907735727)) (lf 3473751))) (node (node (node (lf 1089541) (lf 116561319952468) (lf 1089541) (lf 1089541)) (node (lf 12953444497) (lf 95667981778990) (lf 12953444497) (lf 12953444497)) (node (lf 14967038163) (lf 1071941381091909658) (lf 14967038163) (lf 14967038163)) (node (lf 8255135803) (lf 7305757414586021543962) (lf 8255135803) (lf 8255135803))) (node (node (lf 1187983) (lf 107213926793256) (lf 1187983) (lf 1187983)) (node (lf 8120705081) (lf 1116987276057837612) (lf 8120705081) (lf 8120705081)) (node (lf 794719) (lf 108863664685126) (lf 794719) (lf 794719)) (node (lf 3195139) (lf 1062952873400860732) (lf 3195139) (lf 3195139))) (node (node (lf 120407194837147) (lf 107214463893556) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564735) (lf 9297969755648862617644) (lf 1564735) (lf 1564735)) (node (lf 1007723) (lf 7305757406889440149516) (lf 1007723) (lf 1007723)) (lf 3391797)) (node (node (lf 1026919682161262724) (lf 963886881576763476) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 180325276262470) (lf 98415686582284) (lf 180325276262470) (lf 180325276262470)) (node (lf 1657395039200723024) (lf 8781532962685419290638) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 3375461))) (node (node (node (lf 13221798021) (lf 1008913529116033048) (lf 13221798021) (lf 13221798021)) (node (lf 417811) (lf 1144001176435408926) (lf 417811) (lf 417811)) (node (lf 136353804877976) (lf 882808885621522483) (lf 136353804877976) (lf 136353804877976)) (node (lf 8658067517) (lf 999883785980477466) (lf 8658067517) (lf 8658067517))) (node (node (lf 46732801155093) (lf 131954482479144) (lf 46732801155093) (lf 46732801155093)) (node (lf 105016045559963) (lf 1116994972639232058) (lf 105016045559963) (lf 105016045559963)) (node (lf 1876069) (lf 1062971569863491678) (lf 1876069) (lf 1876069)) (node (lf 3293453) (lf 1071964470836330564) (lf 3293453) (lf 3293453))) (node (node (lf 2080595991) (lf 107214866546746) (lf 2080595991) (lf 2080595991)) (node (lf 12819325087) (lf 9297996778346138517550) (lf 12819325087) (lf 12819325087)) (node (lf 13429788193594314408036) (lf 891789700623810572) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3309885)) (node (node (lf 162730472685604) (lf 1080981567642140758) (lf 162730472685604) (lf 162730472685604)) (node (lf 1925315) (lf 738668407637180430) (lf 1925315) (lf 1925315)) (node (lf 2056403) (lf 1071934785230585870) (lf 2056403) (lf 2056403)) (lf 3285391))) (node (node (node (lf 83572548485252) (lf 10470121544) (lf 83572548485252) (lf 83572548485252)) (node (lf 134702322458773) (lf 1008923973939626070) (lf 134702322458773) (lf 134702322458773)) (node (lf 8389402709) (lf 891820483057057843) (lf 8389402709) (lf 8389402709)) (node (lf 140204578824415) (lf 882795692287361060) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 7822230220957885309060) (lf 1008913530458210348) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35738221977645) (lf 1144037461124431968) (lf 35738221977645) (lf 35738221977645)) (node (lf 16443547845) (lf 7305550241306580729868) (lf 16443547845) (lf 16443547845)) (node (lf 3162395) (lf 1062958372301406278) (lf 3162395) (lf 3162395))) (node (node (lf 999903581552459926) (lf 954870336271843392) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 565315) (lf 8855446078252865290324) (lf 565315) (lf 565315)) (node (lf 9298226494919463764140) (lf 666610815545278478) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3539273)) (node (node (lf 7315234853) (lf 1144037459983581280) (lf 7315234853) (lf 7315234853)) (node (lf 1513271053890756680) (lf 1062927584633184270) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 7852433461) (lf 8191201126827155750932) (lf 7852433461) (lf 7852433461)) (lf 3408249)))) (node (node (node (node (lf 1597573) (lf 86871082819614) (lf 1597573) (lf 1597573)) (node (lf 4228243471) (lf 1135039060579942512) (lf 4228243471) (lf 4228243471)) (node (lf 14295916693) (lf 1071938082557026324) (lf 14295916693) (lf 14295916693)) (node (lf 1693423836756623476) (lf 8781650059574266019860) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1171471) (lf 878300893987373086) (lf 1171471) (lf 1171471)) (node (lf 1564839) (lf 131951865233448) (lf 1564839) (lf 1564839)) (node (lf 140202833862815) (lf 108863664291910) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889590849) (lf 7305793462074738245692) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 12416393365) (lf 1026916381881040942) (lf 12416393365) (lf 12416393365)) (node (lf 139101174472885) (lf 94562832187432) (lf 139101174472885) (lf 139101174472885)) (node (lf 16108011748) (lf 8707556834106585333772) (lf 16108011748) (lf 16108011748)) (lf 3506473)) (node (node (lf 1351717) (lf 123158389325896) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 806225706555179020) (lf 56630687899719) (lf 56630687899719)) (node (lf 9372026984762366017710) (lf 738668412804562958) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3195229))) (node (node (node (lf 2483200005) (lf 125357412974692) (lf 2483200005) (lf 2483200005)) (node (lf 16174817453) (lf 123155772473440) (lf 16174817453) (lf 16174817453)) (node (lf 15101255893) (lf 846766893926080548) (lf 15101255893) (lf 15101255893)) (node (lf 16980598971) (lf 846761400931418138) (lf 16980598971) (lf 16980598971))) (node (node (lf 5570207763) (lf 107215269134376) (lf 5570207763) (lf 5570207763)) (node (lf 12953526453) (lf 1035923582276649006) (lf 12953526453) (lf 12953526453)) (node (lf 8657838161) (lf 122057803939920) (lf 8657838161) (lf 8657838161)) (node (lf 3326211) (lf 8781650081564498575420) (lf 3326211) (lf 3326211))) (node (node (lf 8043618171440365453450) (lf 1026919680415924276) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8523358271) (lf 9297996777246626889772) (lf 8523358271) (lf 8523358271)) (node (lf 16040943843) (lf 8781496932788888633356) (lf 16040943843) (lf 16040943843)) (lf 3408183)) (node (node (lf 3154452519) (lf 1035944471856726100) (lf 3154452519) (lf 3154452519)) (node (lf 876635) (lf 999897532962947084) (lf 876635) (lf 876635)) (node (lf 1974509) (lf 8707754993589701623822) (lf 1974509) (lf 1974509)) (lf 3359079))) (node (node (node (lf 4764852231) (lf 1135014318682636312) (lf 4764852231) (lf 4764852231)) (node (lf 1466515) (lf 94567664255020) (lf 1466515) (lf 1466515)) (node (lf 778331) (lf 103359462211635) (lf 778331) (lf 778331)) (node (lf 139105067180221) (lf 8707863086577828479002) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10182981059645083369476) (lf 138551552344104) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 855787295844221082) (lf 1135012669683630144) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 64328745918533) (lf 122054381592670) (lf 64328745918533) (lf 64328745918533)) (node (lf 3244303) (lf 999906878006476868) (lf 3244303) (lf 3244303))) (node (node (lf 6375596055) (lf 1026922978950807610) (lf 6375596055) (lf 6375596055)) (node (lf 17114325151) (lf 9298167915131978907694) (lf 17114325151) (lf 17114325151)) (node (lf 13429788193594314358828) (lf 76974404534284) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3440961)) (node (node (lf 3959808045) (lf 1135024766928781398) (lf 3959808045) (lf 3959808045)) (node (lf 8634058124478226382986) (lf 882783596854009870) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1728691) (lf 693635711844433940) (lf 1728691) (lf 1728691)) (lf 3457393))) (node (node (node (lf 10201727108) (lf 117660831678550) (lf 10201727108) (lf 10201727108)) (node (lf 9002839869819446395028) (lf 1117015862554853472) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 191323345469524) (lf 107764152664132) (lf 191323345469524) (lf 191323345469524)) (node (lf 1148555360443678910) (lf 882795695508586532) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 5838725143) (lf 1080971124496269356) (lf 5838725143) (lf 5838725143)) (node (lf 95509714830349899919687724) (lf 1117024659453182064) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 130307497435301) (lf 8781289767206029213708) (lf 130307497435301) (lf 130307497435301)) (node (lf 3293467) (lf 122054381387856) (lf 3293467) (lf 3293467))) (node (node (lf 4362330137) (lf 1008913531800387648) (lf 4362330137) (lf 4362330137)) (node (lf 1630403) (lf 8855446079352376918102) (lf 1630403) (lf 1630403)) (node (lf 62129856929839) (lf 666610818766503950) (lf 62129856929839) (lf 62129856929839)) (lf 3293515)) (node (node (lf 33538124849165) (lf 1080989264223535204) (lf 33538124849165) (lf 33538124849165)) (node (lf 1513271053890756680) (lf 1071955127135223822) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16712114357) (lf 7305793440084505690132) (lf 16712114357) (lf 16712114357)) (lf 3506553))))))
set_option maxRecDepth 524288 in
private def p30836 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19fc34085970b2610ec2854029876e00a446c802d0b3620ca3efc7e10fbd166e30a84510892232c35686a1117a2374080c3530c720404340402d91c21a5446988ca80530edc2d4859b118a28a434a86970d1227bc4c68a25108a0f6c1e983cb005a00a401080191066148c29282c5089a111c1ca840d0756209a469c451106523164198451010a0204507814b11021a5444a459b8b3620ca458c5d9054d166e458859b06a60edc2d4802100320b1408e807906e608f411b890111a627bc35088c49203185c1ee83d30d021a0c2ec88e50b412316480892b144a0c3c4d2410187b60f4c0428083005a00ac0108019094e04040b948b18b360d4c1db85a907a600b40108833058a114422684470a4614941d589db138e134478b892b037e184c30b80850106283c08e8173116203fc46287170d921e4479184830d021a0c2ec88e58a220a9a462c1db03ae0ab40cf89471173182413f48418c2e0d7434086830bb2089c153459b8c2e0edc420835d0b3622e446286390d02234e1ed83d3010a020c010801900f604742248173094d166e420802100323dcc1ae8617076e16a44c686a3144a18e433f859b0a4521061db85a90042006403d8247108222e431388c1118b231435686a1132123164be86a313e5230631c8663041e199a45cc98d0d5a27ba420c3b70b520f2c016801908a211342918525131a0e5426886a3144a18e430085690cca081c28048278c02134430c83dd07a600ac00c8237047a168c289829b053e17841b9865f063e1bd60d985008a17074415343b790820214040850b076e16f44df46c58d8a1bd2285c92b1172249c28d85191246209c12082430a160acc487450b923e132c45c81c10c22244c00c802111ca068c0ea87170d921efc284839f1232112403d43b7876e286428589a882fb12840be450b91b2008400c88c10a2a284c03d80790c2206fc0428241048624044c682b303b61c5c36487bf118a276c1cf850b0b1228a40ef896704b6270a462c98d0c36111c4f78f590d4a289431c867d0942060c45848c19182008400c8521140618641c389c7108a090c03d898d07b60f4c221844d13de3d643528a250c7219f433f835f094d23062df83cb005a006446288c1072a13ac27b841d108a09041218901131a077c4b388c914521a34512863f0cc5232612d86170c861782462c3cb005a00641cb88c1810223041108d4b1dc207f44228241120123060418081004200647b18901048201e21dbc3d30796020c016802100323c7c28d8519072e0eb41db88d3119e23044198449089e23247ba88c49067008400c807a876f008478f801900f606fc01083d30a320eb41e58019005a146c1cb862707b600a4224844f08a21034419897112ea0acc0ed87170e3e1b2436287910f7e1dd41db897913f626ec4e989e10c2210041cf84b9085d25e64bc84bf13c925e630884cb0a120e7c26289ce92eb020c4c2898112f23dd44ba4971804200641218078906700b41ee802b0a32146c26a8615133a26b44b88243106526b63528699135a26c431c867f053217827bac39f070e3b3c1108dae9edb26040d188ec9ed7096413d427f84b209fa78fc085010226fe507814b111526d631c8662876f0edc1dc89b5073e27ec1c389be936b274c1c389b4941f008400c89d7824201ea4e1c6431e3d26960ef89669083270c2de88411431216e0d181d4908316f44d285bd11aa15ec7b58517141e18440e08841046e262415981db0e2e1b243df850b073e275c222844913d2061442d4f6b8b7a008400c851f0b36288403d807908a208dc4f48699131128760fe852f0ab5270e041802100323dac4e18619039a08bc1a78f6d1432262450e89e91ee7114403d4f6d847614644224f6b934a08ec41949c39ed63db446a8a19141e070430a8611108208dc4c482b3143a27a4228844b088a216c4e189d701f60e7c20081db08661c5c7b8c8110f2128763528699143a28841ae8f6f8c7219fa7b6c23b0a3621127b5c51f0476006401080788ddf1bbc06d4f6983320742377c7690cdb1f5c377427984b209e2334c66d0b9219a27b3c25b0c7e0b9279bc25b05bd2e4e301866a97230f040478f370ef12dc65b88b910d1a2e4a7b2cb430d262d4a7b1cdb503fa33d27b0c3530d0103960728f5f8102013404c4f5d88720eaa10bc081042e0f94027809a8f9b1f343b3c7f30ecd10d630984349e33014478c43ad86fe0eb27adc08100a20f8c04d4f59945227bc34c898c9eaf082404d41018206040425383db006902be04180ae9eab200c39146bb81161b4c35d876707193d4e15f83729ea311f47a7c6d51e9b1f5c3d14f4b86ee13841c6472b86ee1384021838c8d7b1af439547138f5e1c4a7a4c35b054d1c9640287249e8f0294795cf2b0e493d1623683de9e4f00ec793808a9e87009400e807888eb11d42ae4f4188623cfe2e287931e7b202c3f4476f90061dba79dc28d0e6a204439e4f398e463cde40186ce9e6b017c0524f3386be18e47904f318d9e1b6e40186da9e5f200c37b4f2d8df23cae40286dc9e531f443d786d69e4f06ac792c6d30e1f1fcc3874f23880210c2790c617093e1a0278fc35905cd0b8e1ac864305c53c761f980b09e370c640a94f1987c60e5a78bc6170b363c560e685129e2702440a94f1185560bac1b64f0f8996141a30fc60d0c3d) (q (ReplayFast.packedGroup 6 0x286613080f29427196c2ad47e98fd217124fdc133001e07b24fbc04d0286032407a49f3804a06d24f7c47b13d325c43c247cb8f9620143c246eb900a1baa4f2c6d50e12063a4f0c0df0ddb1fcc37649db817a04ca37bc6f713a7200c3b147958ff61e52170c25b05c1273e03180b3015d271e0318045137f02cc03c49bb8f1a1c2e3ad870a935b150429f85e08f1f0df402583968de71bcc3c749a980620f7a4d2c67b0955265631f82e093230e0c2f04753900a1d4a4c4c72310061d424c2c4b508f925f613780f292f33d543e447558fae1d5236cc75b0db11c263eb870892e320143cf496d9e9a11f24b3c08100c602cc056496386fa0f8c02884fb072d256e30d8617095d253e30d86170949252e1e283c31eb9250e13081b6927707f40464873920a02f443946fd8fae1bf2499c04b00f52436486808a9263109407749239e52023248dc6810f4924661e283cb1227097c12e8034921b3ca42ad47d18f5e1f442ad49098a1e0eb2413c03d104d241601c808891fb070478748f589820ffa476c039011e3ca42ac46818f5e1f422cdc3e3013912b602b8398895312b41e784a885bf185c1ac859a84f7185c34041af84b60c4413e827b05be014c0d780c900692386025839891bb18bc30786890b0a19ca46ac25901c60b0413e489184b62242465c1931e4d22f628881d08f031e041e048a18eca1e1244ec03d01160fe444ac6d90eb61e32448c35705bd222e44e889903be2282444c6dd0e6f20143e542698e6e09a2440c447095d0b5612982d4901f2044407487d88ce05940974879817a04ba43bc7b901151d96402876490e704bc417cf2f0d9d209e044838b0f731b643ad876c8f231194097474989260ff43d488030f051ce602f808d0e3b3cc4051471b824201da364c7fb0e711b0e40887488c4b183431246c181fe0402348c4e90bc110be07f840108650f6e30b84990d020a8421e417d83ea3a320bcc2510bd61834158871a80530d742d0402180520f6c355802102f225e4439417982f200a421780210d920f6c35588bd0d4e26240be89330d82248a0bec2e9121e23b4120882e804300a41ed86910d4e05e42178833058a008446a8a210c2e0d4c31c89950cfe0dcc4b182e906460c7c48688fc804300a41ed869102f210bc419802102fa26c4071889482fb1a4447086c3129e0ba41918908820318342f48f230c4626a43c84021858a185c08083530c7205f433f80210b76198a361c0851ece1a44162837306a60d3c4b6893112e10f6e0bc842f106600a446586c30e3a27dc34789e90f7210bc014883302f2232c361871d13ee1a3c4f482c50056006412c8605063e09ec1ed89ad03691ee6465893b0f72209c11f895b12ce23d23dcc2e90646243c47a471d858a0d4c1b982e906460c7c48c88f48d8700a421788cb057605e4419860d0d9225f431c86a913d221dc43e86230ffa1b0c38e81d510f224ec3dc88f5048220e243cc19f04b21814160827b1246068c43c487d8bc6179c43cc9e10ac6198a43bc083037a07040df89e5134a246a364c94b13090f6e0f88971128505e6014842f02f2220434e889082f300a4217890511ba0214040814f05d20c741908913121e05e2010c61707b60f4c2e485cd0d020084253442f90661b24217486786b22652430c1bf128d1b2604280810242052a134c25104d110be4198447089a00a4306886710f221f415d85e90c461fd43648791085e120c79189bf01fe2182217c833089a21e4223887d080200a42f488670576183443b86230fea1b243c8888b085e22444c889bb073e1a1c44488950c32164c1a986829387185c31c867c9263077c498488b88021834217839f111218644df886101fe3c8c241848d112a18e433e8f610b2621cc354888a937f021404181750206127c0b9889506a21a4c439442f810a020c219842f01fe120c0ba88609377224434f88728d8b1b1408b4909921e24224d8c259063e0afc302827c935b158c33449a990221fd24d2c59306ba08ba4a3c2bb0c1a251a4cec7e10e392656042825b0c860b9a4c8c8910d36222a4a1c94313ee1a3c4a589e9064626362b28668930b265435589f692a71d7c3fcc7fb0ff11ee617b890e8d8300a448281f1010a1a9c3558989117a1b04499890f05d20bc47b389528d830aec31c86170c1a0f6c1e982590c0a198c2a185631eda26042f386230fee1b043dc84e70992132c2f089850b2619fc33e835f086e129a4a1c94313ee1a1c4f949438d3a1a44516490d921e24ec353890d128525e60428081029d25d6300866692e31a9c3488a21047e2422362c6c50ffd0a0612c828092cf0bc4487494b8d221a4c4be4827810a096c413494783b6188c495c71d0fc21ff2493c259057e09f2491c31f065223b435588f49233243c49d490d8b2e077c48648dd91961a7446e491392761a744a5490f8576183412885eb03421c6e31182670e361fda482c90513e61a7c4be49058d3a1aac4c8417991ea1a74482417582ea0a840bc41018c2e0402480c18711b31b44469c8050e0923162ea866282fb0d7c0be48458c0a199a413c34d05bd05f60428083021605f23f3c7970f871f843e146f390161bca3dfc6c90fce17123aecf710de11cf638d86f28e6f1d7438dc80b0e6d166e32186808a171b2439e828c876f1fec38d402d90221efa010c02b0042) (ReplayFast.packedGroup 6 0x1dcc285811501b2036c131840f1cda13ec1cc48059a72407c71c805f01121b3c36d90251d6a11b40518155027603340178023003604f479a821b0ede0e8c1d2842d0a0620146308c6507de12bc1ac81d1206940fe2d185150b4d40f6091811b054d40ee16690398a5e07f481bc1ed1e72023281ac2a7024a01ea819c155014540c68128187205f1c24370502d8db640924ebc04713ad40ae024807a80df01bc153502982b2028a813c0bd01b540960b180a2a04710dc20650218482147a80fc05f02b24076051901b9e62022280cc0bb0281405e11080a6a02b14e47a2c0851e89404e1ab87b2a01340240444ffb9ff61b72808c7b91ead3fbe1bb8fee9fcf0f847f3500f811629a40d08a58a01b03b430580eea017022c804c7b90719401e36e8a2d0115401629e853b0bc1400e1d2821b0a061682800c1f51f1f14cc0c98f8e9fff1d0c3d54ffd86fa0f841ef4ffb8a661d0a7fcc6db121124c602a893081ef00bc0da40f181ee006c0784ff7832639b27fac46f0bc13fce1aa87b29fe314cc39f4fef882e209a7f6c16501453fae43e8e388ff71b5c36786bd0db61fea7f4c3e109fe1e3a7f3c4f30f1d3f9620b838a9fc71b747f0ca2d01193f7e35a8fd89fbb13cc3eb4fdb8c9215ba7ecc6cf011d3f5e02b84ff07353f561ac86430d091a4627886909fa70d7433f4fd187860f442b94fcf9e7207a27e6c229054d3f2e37e83c09f93135c2b94fc78a7216e42b94fc58a7a14ec7e1c41d084617827e0c46502653efe22f847a9f7b1db47ddc6d901113ee62df84f50ae53ede0258fb5884a0e527d9c6030ccd3ec61f085bf09e615ca7d3cfa710f13ebe0278209012d1f3602087cc820b0a9c082810900693eb637e86e101453eae0548f2b03d13ea62a4847e9f4f1bdc7ab4fa5832607a22edc6070856176c2804fa38a1e0ea27a2c3ef1e893e8620783949f3f01a401a4f9d88860eaa35fc52f03261afc3c04f9b8a5e1d0a7ccc3c301313e5e22f8f939f2607a27cac79d08f51f362ac87cd1ead3e4e39687809f23138473647c187c6014404c44ed833613b23d7c7af0f813e3e11081e89007117c4014f8d88be1e027c5c19900693e2623281309f0f10842f04f7f8072023a7b7c55b1ebb0efc23e4f57882e0e3a787cf2f08ca3c3c097481388be1d0a372c6e510253c8e22f873e9e23103c23d4f0f80221cfa03ac04900e9269616681ec932b032409d494b8a5e1cfa276c4ed0a1a1352484c221014923f61f6806b0161205e321835905c120460b2887d10170024051480987da01ac056480584423ae2401c3790e7d1fee052800b03d11fce03180788d7700f435d47f186ee3dfa3f7c3ef134910be309842e8fdb184447e47eb87d23d723f4c0811ead1f863088f0e8a13184428445078c22141a1c5c37707150e3e1bb838e87130ddc1c4438d86ee0e32218c613086119d63098f228c43183431046238c1a188a219c6130865183e30786748ce7183c33943a786f20e9a1d0c37907410e961bc83a484cf0944133426b84a209aa1d1c37907451eee19c8f108f67096c4ca477980d2252a3b0c3eb121103163b080c48e9f1d843a747338ec21cca390c7610e411d6e3fd87788dcb1fec37246cb8ff61b2a35fc75b0d7d1d663ad87588e5b1d6c39647158eb61c52380c75b0e011b8e3ad86e28e8720143a14015900a0052386c8050e191ade3d986b68f331ecc3cc47758f661dd23dac7e10f751ebe40587e88d8f202c36347a9901620223a5c80b0e95018640880608e5f204439744cf8f5e133a3bfc7af102d1d5e3d787568d731fcc35c47718fe61dc239fc8030e7d1ad640186b48efb200c3d445c58fe217123bdc7ef0b891de63f585c48e8b1fb42e244cf8f6a133a1e0c77d07811d0e3bd83c08e831dfc1e0473f8ef20f02146c74505191b9e3a1828c8dcb1d0414646cd8e7e0a32062c6e701891b1e37280c480c31b1c03046cb8d96018235bc6cd00c1005635b80148d7f1afc00a46b98d72005235ac6b5002923861be88e08b3702042cd48dd869223727b0c6171edd12b61be84ac9e3b185c7b0413d810a04f209cc085027104fe042813e828302140a043b186fe0ec21d4c37f075102ae04180aa9e33020c78e40b1810602c233ec6170cf90b9e12d82e685cb096c17246858c2e1a1233fc6170cfd04ee042813a881b0e04206409d8102027204bc081012d0e561be83948d07185c341427d84b209f278ac6191e29144e30c8512875f0dfc1d743ab86fe0eaa26ac38309a90e4e1be839287370df41cd439986fa0e621cbc37d072d067612e819c815b020c056409b8102026a04cc081013110f630d843c8faf0df478c47ad8fae1eb27c2c225054d1f663d787d89f0713ac27b85e091db14bc0fe88ec9f0319c42c74f7f807a080c27086ba9ef301947bc4f7d83fa022a7bdc5030a3d3de603382a68da31e1440286d112753dde294858e9eeb1f342ac4f6d876600f41fd807f8f0a28b4044407d80fa005c03f4f3d8cb611f2239c28d0b8a3cf439f440b881611ca7b1c167054d3d6600781329237246c2ae48d38d7a1bfa3a3c28d0ec21d1a37cc8050df11fe63fc861e8f3f234c3cf4f1f8a4a148c2688512837701240dd4a2d900a1b42514c6531d510b8e12d82e28f471e8c3eb876893a7190413d472393a61c8a512c063008e01d2510c4c308f9))) (q (q (ReplayFast.packedGroup 6 0x1d0c384887d02623efc0c3818b0182030c31a8415056a045c37885350f7d098e04a80911d6a119c1bb80db009a409400490410dfa41e41e0409182b20ddc62f8c6308ca4274755805f0122103c05182a90dba000c06186f90eca25c43a1838f026211ec23f8635099a130c2a485ed0f7e201a048c05f08ca05641bb80db012a013405182a90dba02ec4b88743024203cc8528263012203ba131c0950242149c2978eb704c63f1c2dc84f109ea15d47b586490c5611f4258845aa14b048403e507981b6420c7c8c52f1d6d3ae606d8095009a3ed204ac095138e036a4b3c96706b6273a6fac491085a0eaa04aceb91d4237d406d9079082e0f9475b8da506ee02e47c880951d6a3efc22f90a192961e7204ac0db01720f1c0228c6118ca01e403e8023024a3de40b7813b028202541aa834d04893e466fa804101b638e40a681591f2141e683c8eab00d2036c84fc045017201e283ccda51d723a846fa805f213e105c83c8eb91d4242846fa50a38a5e07a2850c46d01b601140208c6118ca02e484187e901363adc736807900fa07c42708023024a3d5c7bc852f03261dac0b786bd134a0502809c13f202604ea84fcda500be37d42698e38a13b01a43f5509b80d21d8284cc00f03d1425e20b8f630f463efa84ac6532127130c24050918db6423e1108f34a11b040c03b4f9188ca3e9c7d78f90a11701ac3f5c37f0fd5422605e9040a10f190c1ac867ea10b0d8c125507b86ae04fa7f2c2211e8e3e3a7d0c7651ec701047f24eb981b6014475c89bf80c626fa53dca7314ee0e7c53d4eb99d72036c1f180511ec60e543eb860700d236941be808118c231941f583ab075a102426889ad0bc21fac21f83df1d6a11c40b184b7029a05d45484eb99ec6369475c80db07c601440348fa106fa1fac75a907b1fce3ada841c0b92103084404d507b88be14a483a8fbf001a41da7b1cdf501b60f8c02883950fae181c6d28eab00be134c71c8fa106fa3184632841d1ec626b483d4f6381b60f8c0288da51d563ae406d80b90fd2026c7b18e6ca0ff058c25b9030a0fb11c423784ee89fb14fc7e144ef89de13f42f0507b9e8a41e683a8eb4a0ef3d341e050759f7e4094833c6e30f4d3d8e0f8822117233e3c7958f3489a702f4154419d8392134c0ce40db81b636945c883ed1ec5418603180b720c23e125c8cb911ec534e60aa89949723036c6d283f31d720fc475a8eab06f234e4833845f007607d42998b90a0c3047c5124f63a0ce064c69c90670076036c6d28063016e02bc0fa808f1e723d8a7e2c04b06fa0f843c7839509de3f148308fc2a0e7049408e82a6a0e328b44824f85815a3e14057506f858209f2836c387130541ae01780bb036e098406c5067a0ce39b2834c12100eb018c05b80749f0b0d6c7c2506781b63694832c04920c7018c05b80789f7f12dc7df506188e20f7a82fc0c9027d19161ef813f0c8a0b8282ec4b720b7117c2485059872a0e5c2758fc2a0af09840d64807900e197282ac111030d414e2d48522895b13ec25650518e9e1712820c15b08ce04ba7fbc363048d25f6091897c9ec7086c1168eb9100b14cc0f442638a663ae20e1c16b1ec5036e69c81c301b600e401e8df520763a8206dcd3901121b547a687090d9e1df436d8c5f18c6036c755837f1009036e69c81c301121b3c36d86d70d7a3184632805f203e028c8128e3902aa3ad423680db008e0484064826302823a8403d80251fee39b482084d720a2109c20f900520a63de416e85e1200213542868eb8a0a718ac2df8524a0a3011c09080f30b7e1494827c5ff0c563daa820cd3901121b4c3b3838f081e011c06480f304c2070c03d80251fee39b469c80890dae1c4c0fa90409fef13d410581b481b734e404486cf0db6017c8128eb5203e38e423680a302aa0de40e186d30dda054c6fa813b0036008c05d86b51fee3a8420b80db209b044403d4ff79fd23fda825c817028141260a09047902e12ba81dc05504c70f847da41c39a72070c755903b120a02246fa803b00d20484131503b83863aac1bf8c5f18c61b3c36a86db0efa1c247a6880580d21fac75a8163096e117c81284910926029c0c3818b08f6017402d8349056a10043a3879b08650aa623281591f5a04ba0e1ceb700be0de469c8c6118ca070c0028037007200f401d8df51d4239b40908fb7084a40ac1e3802301de03cc0a7826f1ef240ec0a0815502de028c75a852f10261b720e1ceb700be34e480f80891c721b3c36986db0ede1d9c79a80a3204a05540ae81611d6a11b40e18df501922654023812102820aa41f38ea1100a103c075838f09ae13847369045a056410e01281b6900b048402380c908da34e404486d70e26408c0798261100a39b410184e12083064c0d650358a161c5c0ed480598c231948158277004e088475c83b9935a3d12154c121008e318462f8c6318ca0e147db842507860e640798609100a10b41d183a7038a0ee427d87731ed60aa4285480588ae12bc16183591ef224ca0e1ceb71a72407c71c805f01121b3c36d90251d6a11b405181550da61d9c37680d102a604ec01180bb03863a8420b8f5701b613840888263a05639b20e1c0d102a6201469c80890d9e1b6c79a805f06f2407c71c90251d6a11b40518155027602ec35a81c3003605840ae86d30dda317c63183850772) (ReplayFast.packedGroup 6 0x9e23f9d1711daa16a483280b71cf61fcc77191691a9145c66da91831a9245ec3c28783145a1b6c044800122e145ee76a85a907fa45ec76a518580d201e28c1ced50b5202e4022807900d23b342de8ee11dc613141fe9091a1221e0a8c0c3ed1f090bf60bf82fca2ff27a423e5171920a3814051902502aa056476d8e47019211b4046917102753d2e7a583f68fe701143f9517d80b60574051517b898a3b8a8bcc5ff11a945de0448909800224228bac0591211439e11690e6a2e305148b851739a9245c60fc8ea493e7005c4f9516f8f621b8c051516d83ea40048b5cf391efd45a68b28a2d098a1e141fe516788ca05640985165807641c60fa808a877b41c436e43bb877600441de813305a2458e37f86bd03d904ce1688132a2c305640c587030db6029a8afc271036545162999144a2bb43cc482515b89660ff2857c3c7215d42f632d85291219183e7b188a121790d0e12983430e8d0d2e1a5860e8a13132c2845159864619a28abc5ad07f926a6042847105b626a2801c05f0db61dbc80180a48e8314bc0fd82d107821d0437e86bd0266003c8755155808a45228a9c4b708be3cf26fac45f0efa1b6c25b902502c601646fa50b3a1661f828a8c4f50ae1453e23e8fbb0f4d033e067840ca29b4434046514ba13a382a037c0ff0ce901b6036806ea2930f8c1ca514786be05028a2c6710b15450e4008622a283131425e8efaa27f01441cd513d805e0074079513b83aa44e64958622a26f0d444dd5135899611ca899c06b07da0eaa7d1c3eb1f4526ee1628372831b0ff44dd818c935326a409f5131808a0262897c2651471410e00b9042a25b014c079802f036d44ae00581a8967f07fc0474a61893e0d7c3414a5f94c20fd452f4b39954e2a941758aa8966f082c8654b33817a00e4892813296632cc459981f903e634ba599c1fb16632cc45a28b3705d62cfa598cb3116720bcc5994b3185de0be45984b1d81d22c72894c03d0115204679786db1021449e84d8eaca01300f48044107820e00d2892c6fd0daa023a2d3c3d9079e186430b85a6963b182c13f4b1580be02a2589cb1d162a0bcc5895123956a2acc2a78ab890ef00f443b838aa2430f641e7911f8c32185c2ce511d945a3dfa88dc05301d91aee1bb86ba9e5b3cb443e51199ef201ea88bc01b002e043a88ac5290e7d444e2a3873e84d70c1418182ab04d54446405812ea21f2414886cf4f08f5442e87883b31f433e843c2510988ca11f2883c05f074944160c387050e06440e51686db21da0222846c109211925b64b683c0a2033d342405083808a420a1d1c05f074543fe02587f2a1fb196c23f50fb88ca21e287cc7a308fd1d663ac87a6a1ef1c043d350f582ce4182879c89507f943c61d987d2a1df047c13680eca1db000405150eb8a5e07b2874c03d01113ea61bb803d082e022436786d30daa1cfc3b38f4d1f520e3a7ccc0451f32273a873c3f3015d420e1f29082a1cb01ec22483aa8e7b09ac39e8116a1c7146c0da45798bce187a2b8c571079215e2870c4991e393d26236813c838f00d448981c7054d18f62ec85cf039a3d2231dc63b0c7a0f7a86fc3490ce5437622f8740a1b70ecc1fc50d98bd6188a86bc63305a9435618e8372a1a701ac1f680aea1a301a41d5844700ed3d861ae85971ec1433e19588d4a19b0fec7c580a4a19714e42ba50c98c7209ea4c2c45f1309431e01d8203011543160008088a18712cc1fb47198e961c62860c03d217f01fc3e9468586be1a1285ec4bf0b5e0fda85dc0891e62423a85cc5270c9215d285bc7670f0e1f4a85ac7830fa51fa602787e8a16706540e281e88fdb1ebc3f650b1933a1cea83dd07b132942be1ec8572a15b086c79a49538c42254c1b64f8788523e1a855c46d2153050c4ca50a7912a1f4a84cc43b021d41e6232847aa0830f047a684789fd7185428e4fb583ea064c7ef4f9189e63f1a7c5c6e30f193d2e39f87828fa713041fc47158e2a1f4a47ac5a911e93ae636386cc919707d446541ab832606aa75bc7710f0d3ad644a808a9d5711943a14ea18f3610c2736c163014d38e602187231e95369636d84cc98cb008c03d4c6388da05ea4a1c4d71285318605c8fae98bf117409f48078a72168a06dc6e30f01025632485768123036c04880b300c60254026871a84c714bc3c087010e5a098a0b8cf8502e202b21abc02301e5098e84c812e818701341f18fb4818311ac1ef409181b602540268da504c61b7437c89710186024475a8fbf081e048407780bb01923faa048c0c304c61b743b280db01220f9475b83e31d420f1c1e28095018238e40648995027e0d5c0b4812101b601340408c6118ca03bc076840f0a9239b41378f791f160a9a2a4c04309c20e3a060c0c304c61b744b887650df202546d280c101b602441f18ea106ee0f9475b804d08ca04bc05d8003024203bc207847f071e15243a140c384c61b7404a80db0122050c0618e38899b017c0514263812a369406d826301723ad406d804d204a016438d426384c602546d280c10145098e0488da500be1de475540c388ca036c1f18ea106ee1d0c06d83e51f2103060ac80c11c7102466d280951d723a840488e3901b601340a180b90131030606d814302aa058c4ca846d1d6902461bb809501a2317c631815901223ad423384b704c61b7437086f912e2)) (q (ReplayFast.packedGroup 6 0x278601e825704a2241420b89e0927f014c8af4779807a404448247558ef21ba45e2825704a232c46298755183e00e448286d30dda037c207893f18e932c63bc86e903ea2f123aac7550dd22f143bc81f918da09c40dd84ff18eb07f467147798dd22f147f087850ef2338c6748c6f8b6212fc1fe47798dd22f1412982550ef2149c81b47798b7e1ba45e2875518de1b3c3bc8dac98df1ba463a8bc48ef31ba45e283c307c2324c01e8c6f19621de46fa8cda9b5b1b5c389857309ae35047dc8c529a830954128803b035931d67bf8c1f0dd22f14045803d2076324a4f0c9e10da526261bb88268dd31d543748001006e31d460f89890172025a63ac03f0082314c4b18c9298e70f8c3f446e98dd231c602c909e8dd31d5412b8255017201147ad809719260ddc35a86e918e2262460f4c7184ae094420b80de8b3701442cd498984ae050c1548c36876f1af41db475593121d54629498983e2094c12a8207041631b467190eb131231ca3aac755178a07c412982510076023c36b875718e2338c1078c6d060a195c6744c718d7a07c4129825521d51d560f8825304aa0944841820d19c631b487587290eaa31c2639c25304a231c632d830498df017c1bc825704aa3f7a4c0cfa10fa51ee645083f68a0b012403c4095812a3aea214c7b91efd025604a86cf0a0902562148dad012a260475483b31d664274760816321363b1c503c6db202d280e839807a8a0b2604754850521d235024c0c5051a8210a46d684c113023acc034909d1d82058c816845f220a460c0888ff320561b3c8b28e729303130402585051a8210a46d68c7518e2017c7f38ec51302460c8ab85a91d8e280c04686cf0db63cd40519025043605540ac8ec11c7e281c527c3c90a824162503c46d07de168c2d086770cf61444170907318ca0502501cfe71d8a141450349819fce3b1428286d11a811dc68c18fe10f0910a605b8063012a31d4638842100fa3aa41d98eb3024a04748c04421809601e204ac5051a8213043b88dfd0fa61e1451680951302023204ac5051a8231d46388a2d12e20234874808903e23aa401d83e11ce624fc27f840f08521084240900501291dc62828d41214e2412282cebb0a0a38fc4e38dad02b2011405c8a03149e4234282809f18de3acc02f80a30dbe1b6c84187710f063b141d283fb0a0616a42d68ec702ea05cc115867b0b3d31be84e8174940702e40488505008a280c75483b3230a3aca501c3e31f6e05343e04505938e36b404884c121063b142828eb3213a3b04816915721cd141628289c71b5a024426090831d8a011463a8c7100be0ecc754837d07c645243c78423083a103c26b90751d820ee476385ad22ae1e1450181f114e702e404d4505a062271c6d680910982420c76281431bfa011463a8c7118de31cc3e98a730f0a1e0c76089710eca1b6c3b78f6322fa3aa41be83e322921e3c2078607090211ec32c864d08c2427420e8eb30772441c1d18ec70a0a3d02816c163205940c6818809087d30fa41ef516f87661caa818d03121063b12873d09b1d8d40c626090310f0a455c76380b921361f0475990f11d5140c629787370eca318405c8e730f8207dc754837709c2152423a87429fe71b6c3be80a3014e1244249805900be10b42c28ff31d6540b622f87850f061b6c3be80a3014e12442498059001a017c21688131d66161c7f9c3ab07d63b1a539c4c10906131c05c8a729faf1c3c3934f6780b21faa21cc4391f453cde22f847c940f07f46a0499187022642501c9710e6e11ec1df855893ff16b41fd498183fa3b124afd02d0f050e4e2798392927f0f847eb492380960e5248fc4bb07f123e60b184b708be45ba467c13d028203240a9488580c602dc873486782c640c22d2c3171fe5167e2d283d10b3d20f606481388c4b10ec25345ed8bda1892406c48700dd03a630580e920dd1fe60e285830fc11d7e15d86208c4b155431882f50cb90db615d862485cb1fe4406402b804200ac47c808501020b94103814f11090cfe491855c85cb00ac47c8081067e0ba410c836d1302469449f904f14060b944af82ef140e15943af891f046620f2172c08505c91d7e01588f9119e0aec2a183dd0796021404189ff0ade3d9c312895f0ffa0b443ef8f371b1d0db6015836d11f10cfe01588f9067e26041b6c23d10790cfe1b68339067e219a1b6c02b11f202041b6893f110a0c9c6a08e730076064c8ca43b78dae022a1b6c2ab06da1d7c1db802b11f220f411988cf123e06fc0ed402b83e20f741e5802b0b7e15ca015c1f1010200ac00c91ad036a46aa8d6c1f503ee35a28d5c0811d3607f469951a585d646924a9c2b30bd61aa44a951a98bca1882505c1bf03a9219e4af88671415469e15f86051ed5469617c895f1ece281a8d1c6c305a9468601580190369467e6b481f71a65467631882d4a3370d7434151998bf223027b3c085062e3d9a7accf551e5e07ac0f383bf1eb1465e3d487f6a32b022c792cf2503592cde2dd8b36a327135c804519186a20dca8c7c2c304f93cde11085b285cb3cdc17282910b923daa8c6c7cb0ab5462e12085a2a31300340524839907620e401a471b808e1c6a8b7d16f09211ec637187b0a30f064c0f64f5f82863d7a8bdc04f22f5460e26083fca2f7084c04e517187da01ac40483ab02aa10b424851698582) (ReplayFast.packedGroup 6 0x10ec88b51cf9e4a0222889d11308f930fe0928c3ea39b0afc15351cb89ae1aea8e4c4bb11393e9e2328fa6a38f002c85151c59ec6139c3b151c3884e09dc07950f7a37e43dc87d51c19ec61e8c8dfc465237b105c23d455f8cb6157a1ffc4bf07fd446e31582a6a04705241389023005e446a3bdc77b23771e640374415882a10447a047af86a61a0a20fc41f0f5d1d663ac83069eeb16b429484e103ee3dd2859c6750fce42ca880cf63082e44043b451b9886e1782144c2d105111ebe0658468880b10143d751ad809e46b28dbc2cd060546d6294855aa0bf050c82f4e399c7245228d9c327036d46c62328f92819b033401a4621925618828d7c25904ba06da8d6c2132357052404b51a9935a168a8d3c2cd03dd46960a2813ea2bf1e6433a51498a5e07dc7d2513f88ca1d021c4c40f071138fe0248e3e87630fb41d851058a5e200a87ac4e1107d439e38a855ca1cb003c06f50d989ae3d5a86bd07722a543563ce9152a17b200c7cac45f096e105c7ca506188ca460c88a8782a047084c49f4ff1a3063c6678787829d8b14447b44e3f84de06ca665c6810ab91d2e2338fcb21111b363a586cc98ab03240a180ee985b03240a2911a982f105c7df449188be0f043d684b70921303e2368cca97b71e2c8c14bd7a2b6204c3c24b99898628961b4818a905f3bfc70d90891cb920160dd89b1049903de00d80f68fcb018c81147bd82a6332c0a74733807a44247a7808e8e6307d4624471f878e0f642ba43b18c32186c03583b08def3d8c37b90fa8d9707d462a442988523d8a08fceb507f5031e063811b021d046605b90d30452089440483ed06fe018c041804702322894489811f20c230fc30c83b08d6f064c40245c382aa12522e0c3c31d89139e22f8ff085ff16fc8a8428b88ca117c72b417187e2018c05b81708513119c0ad8130850f018c05b871a850712041c383f8849f096412d83328353097c12d813e82cf02b40b38f8480c301846078bed181e0184127820b17ae083c5ed81f10a860a2c141825705120a1c2e085c304a60954128803d06ee022c60b86d70d9e28b435e87570d6a1e140f38ec10352088c1c383f907f61ccc3f285b30d421ab417f43b787660fea0d4c03d01161b4c3b386d70e2621dc1c783b30d6e1c7c3de81db0352139a030c24f03e2303c145825705120a1c1298255007a0ddc04586d70d9e28b435e86b50f0a0184107820b173220bc71f81e7185a088c87886cb0e61018685e8c0f049e07c401e808b0dae0ddc12a82570d9e1ad402c8a2d0f0a1df43ab825304a2082c5cc8305219e01841db8cbd045a0fcc2dd85391e32168c22f84b702aa19bc24940618cae0182867c3f102da307e05680b1846602c2030c05901060a2c14182890b82094404380b7183e0f340308621219e054c06480471e8600d2867ca39209e2912030c7f521e201825ccc885173142f6107824e9a73051469c509f81920514029827101e93fd62388ff4a11b1ee41c54feb897643ca759d0f30111336e00f80330365332e064814098db18247b54c3f8c36042c1534335866204d419a4be78c323faa5e8c2bf23212e661298255007a31b461f853303ea3aca1dbc03d0122332c0fc83b71c7d299e1b8824c8e1f1c9c38781ac93c307e404a411982322892127c5bf13c2303c127908d17b5093e4f0824f183e0f442ba80b704a609442678249049a08a47d087b314cd278612785bf1732303c4f08cdb17a12e6605b825304aa2f9c12485750436149c5cc424f981e0f0c1278c1f17b616fc846c03d01121b5c3ab8c0f211a2f5c129825109ea15c432481f90609423601e80890dae1d5c129825103fe305c182903789ae30de3248570983f2784417825304aa307a127c5bf049d300e13881ba849f303c1e18c370ae2093c5f380b717da300c818c5af205b43a4792c89523052f9e1298251049a0c3c18f8a66849f2784417824f17da2ff484d90e917ce28b43c290f0986f135c60783c304a6095427a8779105e3c9460fc063016e02bc10d824f0a662e660f786bd0dae43a2127c0b700c602b4442824f1732307c87a8c369e4b0954128803d17ae07d479290e8a04702dc0575011840a42f239ec2af0e793ed601d8fb49f4f01047d3413388ca04ca802c69b23510eee00983ba9fe7179c3114fe1808e43ba7dcc2bf21a9133e1058fb886f70dec26740c584ae0312363c2570d8d3d5e0208f569f3302cc7cc4fdf856243627e0c34521ad11a623490229eeb3dd41c64fa1863e469a763c3e3227d2c761608b1c8a7f181486744ed8a7e13b25fec6e917f93b161e885749d83094c12a8ebb8a6607b271fc5331c7d3ace0458f3903d93aa6450838c9ce7147c29290e50a25305e01e81ff182e022a71fc25304aa07e40f64d41869e26ea671c6bd21d5305e36b87131a81161e1bb845f21d212dc0b186cf0db61df439f80a70b0e124a607ccdb181e427467186e913c2305c6d6c5331b5937f6367877d092536b622f83770f021b648744c938b0a124a3a4c45f096615fc2c38748981f324c4f08c0e99d30e1c7df4ce39926278466d909b181d32c6090902a905f43a4417825704a63f02649c37700be095c12a803d196100a6014859c8eab01240da46e999961ba45e287551926278460f8cdb807a0ddc12b825518a632c635a8c758d9e43a2629c05913ad)))) (q (q (q (ReplayFast.packedGroup 6 0x147c28191071c16426c8fb91dea0d33fbc0f885bf218243a480486cf0daa135c3b78f4d0ae2192428f8f370a063854883914a9c43427474443f9807a022c51687850b060fe448f84c51c42427470948058416201244ec877104e16fc7f78d7720d213040f8889ca0d335dc26090e920d240220e3c1c703960a9a402c5bf09ea201417f48f583f2024243bc8271fde09ac8608e16904f23d44138876a45717e43334877807a022c43b86d3081e1d9c1c684d7245616fc023812113ae1494011802501e6413c1058754a45721dc207803d01161b4c3b3838d09ae16fc1078571008e04844eb802301e60cac077475b8eb61f742d95229897e195c14152278cae26125f5cbe917d6178247ac827244e23d27bdc4d71ef5489e023826b007a022c43b86cf0da628b4207876f0ece1e141c684d70fa6275c85281210046009403480f301de3ba480f91071cb2140c0a2851f0a420904871904e8b0700f404586d30ece0e3451687850d9e1dbc36d8877023e160c1fc52258db61dbc2c151f78a6647da47ac82704d6371c01e808b0d9e1b4c516876f0ece1e141c688f509ae275c28f805900d2140c1d28dbea3ff426c6df51f184363e92859c6570901209e0fc88269e3b447c78e50a782b21e42413d0b3008e07c41bb90a70b7e47fc4139009081e135c2b8832b024247c407951ff808e0ddc413840f024247f607791f18046275a853c26b218207d48538e8ca3d3048461646bb83ea3a122c1c5830d7546ee27a91b593e632c28c9c1f51b2d44b627a8c02986f30dc14150b3812200f40448a2d0f0a35041fc50a7a326300a834c4d70daa28b42b88f4d0f0a19241414d41897e0252406c1f51ce11f9e0f0873e8f8b16fc7e8454f82c613322a2c2491a820932135c54520ca09ac2a7803d214e0244102808f0dae1b3c36986bd0db61dbc3b3838d071614bc3e2909b23fa42cc8f847c584d6429c2a78091040a14bc3e291f723bd1f1601e854f012208148ff8dc88d77441c1d184cd1e6a07143f087e7101909ae2a29069007a07f42a790a70122023c3698767071a136426f84d707161b3c3b786db0a8a1aec2bd91b504d6017c88383a3099a3cd481281c50fc246ec3e2426b881e00f404786d70eae03440cf8bf117da196c208826b242a0484130912ca36b00f40fe854f214e024404786d30ece0e2c1c684d909be1b5438486cf0db61b5c3ab86bb213615142bd80d1033e36ec64e8ca10cb610441358369098648548be873d031d1aee85381fd0a8a00f404586bb10ee1b5c36786bd0db61dbc91291b51b9214bc85951b583fa00f404586d70d02153c85380910a5246d48f45225a44a489c77552258a524894913c069196148968fb8dbaa3d347dc6e551d586a6168a8e5cf2b03d53c761538b1f0b46092c33d86791e3915162a781fd0a8a150c043821902a62aaa8d1c225045241ca2a2c2870a89402e10c8248969301a44eb4b419d1e02448da8e909677413c0794b1f844e472a532c25f23a9153e532906503fa00f42a7900a8fe316a4125454f89c207f4532854f050e10a46f5454f94ca02dc0fe803d0fe2022c35d91e9145a135c3c283ff163e081c601854f0b52047a58fc8851d3929962a282070092067c0fe82e9007a468c04586bb0da6135c37689f3036a06ec07b8c0303220984853922520562c7c5558111063a0cac18980d916822d2459d80bd056618c419c8a6503b9489601e808b0d9e1b6c36b86bd040e14bc85190eb23ee086c1668e190b7a426c1238e0b063a407c2668ddf02aa04e2853c1fd007a429c04551a3a34607f401e808b145a1e142148d7707fe35fa8d1d1a30a89488e0a28994a4270dbc7bc51e78c321854291454583fa00f43f8808b0d7621dc36b86cf0d7a1b6c3b785451b2e14bc85991f723cd15160fe803d011628b43c286cf0ede1b6c36b86bd10ee1aec3f883ff1b3e047c2a29213213642cc74451f7807a47da8f3d1e71d1d488612c825d0365487e1f8816d0159487649f80251961472e11582a6912b225487451a383fa472a2c1cf350b06441a859c05f220e0e8c847917d204a42ca532d1a30e2d153e26b8a63100a153c53251cd84b2473290dc19321d509d613a826d23520a9a8e5d1cb180546a633d841f2351486616890eb001e04b290bc353058e0dca90ac65506d20c1a909ce9d0b5a3a42908c45d0281483e3248330a36b19548da513b857644ea8ecd1d91efd30ee61c8c3b054d483632991b4a417081c12351ff8a5247fc6e552098ed219b407052078a021482486c26515491b26304906e8b6f01a41d7426b8a5e24342db87dd0d9209ac169875aa40b14a42d58556a407185c2cf5201805e007407a43ff8b620ffa8afd15f0f8947fe2d58655121947f62148d76a36b16ac8da4c03840e300a8fdc5290b5a156a8fcc5290b5a15628fbc2210ff71fec04551f589ae15728f9cff50281471e8e380a4a3e310a470551ef89f218140dd44d18a4a148c26885009eb30b447ac8fd8a3db048c213845a80d701ac1d54a218ca628828f5c363031d30b61388c2c86f7065c1bd51e98b5a047a8f3d09b1d013cde25b8f36a3cb0b447ac51e384c206ea87ec41708be43f28f0c34d061e1eca8efc4291c3147760aa80aaa3b718ac165497d80a625f28ecc6d30ece3d5a8ebc383033600d28eac25901e5474e4eb8e0aa3a3) (ReplayFast.packedGroup 6 0x22560249220900b2ecc5d881708c1f07cc69b4491976e41ca19ac6f90f56124a0b3c0b7066a07c42df824d0a8a420c098837700c622142488d0b1aba2eec5db81f30a6602441b8816702e2346c3a58d588923124484580b70a8a16fc3f28229044a420c0988885100a16fc84191e700fa41cc5cf8bc70c1e2f323b6c1f3174d124603180b70a8a02b40aa87e504520894841813106ee22143b683b100fa01ac839842d178e2efc29984908edb16fc2a287e5045208948418131016e1db4402c3b323ce01f45d890728edb16fc2a287e5045208948418131016e479c03e9073173e425c5df4545850e1512398c3bf092515161f6833503e204c405b85bf0abe092411285450b7e420c8f3807d20e62edc1d98bb08a8b0cd40f880b70b7e0924112855f026207c42df85c1210619248f3807d20e62e7c5db84c122010cd614385450fca08a4112821b20ca420c0988063016e22142df91e700fa01e483980370bba2e8c5cf8bc7066a1adc20b84d70e471c9c388c767071d15162a29065210604c41bb80b7110a0fb41f886f70e3216fc8f3807d0abe14cc388821b044a1adc83986bd21ba2efa388c0b700c601f42df818d831a02aa336c66d0e211c666ae83b31aa91bde69583b31a511b2e68583b31a11151605b88050262420c03180b70a8a341469586cb09820fc48e080ad02da34522a2d0830262018c05b88850e461f94056821b02aa1c640b686f70a8a344237bc3770a8a340c0c98533236115167b186f70ed61af42a2471986ee1c6439847238262420c1f8882f110a1cc41bb876d04361c6638c8722905f342c84b8d588edb018c05b80ab02aa2214098908307e21cc41f683770eda342468681930a66200c25b845f10261e0c7c987ab1926430a3b6c8850262420c1f887310eda183c6b2476d86ee4712398cd11212e358a391cd0d032614cc7cb47198a663e943918f628d97341484b8d2c8d77113403e4685824a01f231ec0b700f9173e8b4807c8abf018c05b822901560d4412545458d6e3482214c1f5189d0eb644a90f084f307d4745417d8b524212098c0b700fa0a1c832813104d600f41c2888502fa089411482790b7e479c83982590bba0cd426b838d0eda1b64482900f18110cd6292851f089244cc78a427980fa0c5c83982590b9a1774627850114ea29640d28a6882fb02dc03e8063015605f42df818d8492092c107913682fb02dc8699065031a07c40be830b049216a47b6418d826209ac05b8063015e0fc4143818d1c2e472470e418d826210a20bbc08f1e721ada098c279016e01f41439065070a0ddc0318885024a047409883b107da2024869806b075a1fac7c2815506b610b422484470c7a05dc0c6820f0b7e149426b83350a8a1b2c0fa8533092231322a2ca5f14c50cd6398922c831b173412c84d1046a08e43318334826302dc03e811d024a09e41439065110a063410785bf23ce0924112822920e604c439883b303ea31120c6c0b700fa0474092827920ca0e14442818d044a08a42e7831720e6096412d85cd0bba3c54280851f046a08e43318330862f185430c85c70ba2481a0c6c0b700fa047413c806300f2006c088828720ca221405780ab079e0fc40aa831706de05dc263818d06420c9409a82490a8a05f41d9830b83fa1aea0c6c36f0d060d8c09f830b061e09242d4855f098206322afc55f02fb07f40be455f807a023c55d8ab115721b543458f4d0abd0c5e05b827900c602bc1f883cf015601f408e807900360a1c0438885048a092c0f885a9098e0c5c19683150296151601e808f0daa3d3438485a902aa0ba4093816b0d063c942af84c3022206241b585450d3e1a345c6851b089e2e041c38b788a8b2cb45af8b8f16ca06fc7e0871903b50c5e0f88317181605dc1af803d0d0a192404785450dae1b3c3408f2f143a4504417431783e205ac09f8683062e302c342c03d011e1b547a6855f09862b7457a868d15ed157e77f8c171c35151601e808f0dae1b3c87986811e5e287472c8e1721123bea13cc0b700c601f41439065010e0e1444285450abe0ec41f6880921a601ac1d6880d044a040c1ad82190fd604942248447166241cc13c863d0b9a1a1426882390cca290a2e7c5cf11612cc612d82e10b9e41ca552d0f30115157e2a280b700fa0a1c832803d00c6221455280af01560fc459885a9226e09140f8808f0dae1b543408f4d1816157c70b8c171df5157e04885a9168213842af4c0b807a2d3e792808e9663021c8054aa5850e021c0a99065016e01f409282790a8a08a410c8b3104722a94406c1fd10192a963348aa515522ae417c809501220ecc3298eae966326ec1264a43966202540488d411eca2d3a2a2c0b700c601f414390650b7e479c2a283ed1012434c035835b044a1fac224844720e6149426b808702a6302c3988a3f07ea290a605c03d011e1b547a691d9181630649138c228a8b16fc05b807d245e07c42a2522f850e16fc05b806300fa2214092811d026202ac89b824a8263479c1128229054e177478a851f09ae04c41d9922da3b2304a098d1d9182104b60968131001e477e1df81eca2970da4181506998c604fa44ec32701e520360fc880c8d931b240d9480b82b2202c3c84877841e054a413c30d02810fe643b8827113a3fbc01e906901161b4c3b3838d09ae1b3c3b785bf07f2)) (q (ReplayFast.packedGroup 6 0xdca0bbc1771a4d2e3638181869703032416d91a496f318242f04b65896e3bfa5afc1f70ab10e2626b838896970ecc1354b4189f62cfe02a842507312cc6029820704e203d4017893e965b13ec6014a69809a01d238ac7150359299e1068f5a94bf135c3eb4a439362091a388c7110da528763298a1c939f1e248c1496789824572458c5ad110b07f43b848798e9635a2417c3b31fdd202605e8fb4866b056c8448467066920163408bda8fcb080c2d687708fab0b340a0439387c20e4a3a5c4c50b5e0ff2394c3e521011c6618c85708dcb48247b146b785a2390a1f8c0c923490d9e2328a2084c719548a542298ca64812112cfcb21f505de1008d3482330aec0ea40b78cb61202056c4e70f3a3cda055c3670dc9018e83280ab00c6221403587191931018e05b8063084202ac03580ad138e2eba056c0ab00d6310c01d80ad19120fc43f2821b02ed02b6055806b1906310c01d82630c2a1864829915a815701ac0318885010602ac05686f7192902b603180b7084202ac056811900d602dc4428ecf1a960fb4869804512ce089411441198d6e02b405581190e33012c831411980d6018c05b88851cfa3b3c40490d30232055410d8e07120a07d436b86cf0d7a3cbc3be8fa5077e21e4724921f1dba12ec8b846b7815601ac05b888521fe3b5a143c1430f8102b605b8063084202ac0358885015a0a1c703455f88be14bc86b42638f0a28b483840ad910a01ac0558e7d0abe352c442806b0326420c77081f706f2018c05b86b71dba0fc490f87e5015a392410d815508ca098a35bc52f06f21d2c724845f10063e4c3ce821b22a63e640a38ea68abf221403580ab1cfa3b5c0358063016e221448286d70d9e1b5451686bd1e5e1c243c2855f1dba0fc490f87e5015a392410d815510f207d41df8fa48abf018c05b84bb22b616a42af807d022241cc0c3822523b902ae0358063016e020c05586f718821adc63c837f21a6244c10d8037008a05dc5d546b780d6020c03186f7188202dc1bc86b7008e244c48c83cd0fca086c29981930e322eac04c809b028607c48d88c288e33086c620803b02ef07d40bb46f786fa012c48946b784b201ac03180b7010631046068c7f0d6e2eac8418045191a244c48c85ad079a026c4e7820d046a316413289448d6f01ac37b8c8507e21adc3f246f786f2241427386ce8d6f086c0fa916b0d6d0eee23283bb0e811b2e01d8b3e81570a1c05545c39e1e1e720e8cfeb1209070e0fb81fd1a4d063647481a511f502ae4e380aa82e306945a540ab831a02dc031842100d61b2c69381f7031a02dc031842100d61b2c6a285ad1a4e341c2948f4300fa049408e81711f0a351c1f684bb1a860de43a58d171a9a19c40e187290d7a1c943d6878b0faa430c7bb858b04360e7c2e180aa838701ac05b8063084205c46a386f70156070c0e88503228a204c3ea46f784361ada365c0b700c610840c6852900d60e843658e770406023c36b86cf0d7a1bdc1f683f11d92200c76946f7a3e21f92365c18d00d602dc0318421074216b403e812502e21b2c6f38e0304063ad48ad46cb80c602dc03e812502e206342d6806b08422414516878507fa456c2628ede8d0b08141018e688c7b07e40fa8e68831b02dc031842100d606347028ed51a921fcc2af89050daa1c2403e8111024a41cc0b882251db6092c25d91ea892309940d6418d8b7e157c05b806300fa41cc112818c8917083c53343a182d6341c01f8d2682d700ec01c8de682cf09948ca41318f9647e203ac20d235501ae1439065110a01ac0b380750262271c6984167938e41940988ba3174a02dc37b90d3234601f203ac9c700e902be0fd921880eb01ac098807520ca34aa03ac07520c601ac09880b7003a01245d28ba31a0a02bc10d81671a5a1a140b841678b5a14a4861878b0fb23e0469940af82622e8c5d285ad0a520ddc03180b7015e434c05583f11a5234b43a590c31a2a1e2c3c1816b0fb21dbc03e907303a2140c2c583a10916445203ac16700d604c46978bc11a1e2f0c03a91a302ce04c403180b7015e0fc484b8d6087ef307460d82a687630834124422980c6020c1bf83b10c7a244c839406b938e04c444283f7178e02dc6ae84910e320fb440490d300d601f41128229187d1246442813107ee059c6b3872b0ece1e1c442813102ce359c5e38bcb016e01f409281711ac6430c2d88d6a87ef067c0b38131070a02dc1fb807d024a1b2c1f8909d100a1f941d9822504520c5c24846cb816e01f4092811d00c6059c09886cb17762edc6ac8d0b1ab63e1429483ed217a353a365c3f7076602dc03e8125023a067c0b38385062e20bc27086cb043607dc8a4897923f11b2e05b83f700fa047409283b3070a067c0b38317105e14a427085ad0262434c36581f70f9920be0b3813100c602dc5e091811aa50fde0b38131016e0fdc1f887e504360894114819f070a0c5c03e90731c722f021fbc131105e067c0b38385016e0c5c03e8f43023a04940b3813100c602dc4588bc11f0a0fb41fb8d0e9163010c7ba43f78262059c1bb8bc11ac2354c25d85330e96347c1fb82251f990fde0b3813106ee018c05b80ab03860744281854507ee1e143c587830e861f643b7858b09160e822a2c5af0b5a35a20b3c2870a8a1f941148225210604c405b816720ca2e945d1907300f9) (ReplayFast.packedGroup 6 0x6603a8019185202143dd8c0d12ce16b484d8c948033097412c8877113213844898019010a06dc61249138f76340c0248c091f52427422f8c4c91330a6414e825b04be00ac3dd8899213a05ec0a0845d129522663bc8c0690ef17742e6829b05320a3c14e8501112a012484d81f11a0602148fb8c3a89ff00046558089145a1e148c185b1196d01d62ee85cd00ea13fc040889901720114681824f10ee016402f86f7122632ac622850121ea31e243bc081008a340c36d825b04be028c812815510ee228e6158c4f194921de36d80a302aa40941278045098202e41bc88a3186a21dc3c289710e6e1d94612916f18520f8c29787e9013630940f8820d184e196c05b855d081e135c2708ec71851228e12d825f02821174236873f0a5e335a44dcc35230616c461e48998f0613fc04080750bb2173405c80451a0621dc0d48143028e19ac44c88a3113632ac8788c8c914730448788c0c913713043ce870304b2226c6428c59030e196c05b80d714dd226e260910b082e02dc62e489981724554207807d0222113422788988923064c01f849091331e743c1870304b609642609183030e120452d818f14da29c453f816105de254a43bc081008a340c05c8c2b21e230a41f18f5b0f823edc431c20d029913fe03a8ba110c602145e084ff0db61e0c794918289ff2f042ee85cd0532177c14e84cd01462ec402c87bb1a061bdc5cf8049175610ac5d1850109c2105c84e817b163101d603a8bc108ca13fc3ce8a21179901d614c829d024e05cc03a481f808a340a03ac0750102056412e825f01720114410881f006a0164051876d8dba1b6c3c18971098211948c187430a8e11f203ac1590eda306c05c804d0bb2173412d8259149a292c03a8c690cd60bcc52a476d810202f4154805f008a340c655424f8412013c910414b8f06455a09bc06305320a748418137024e05cc1278b9b0ba62e8c0ac812704ba096c12f84c108ca21dc3b688a305a22e9c107889911362a2c0a58b0d008e1eec01a8bb100e20ecc53284251755228e5858a8f041e053a3b6c46502b2096c3b68a3122ce228c37e86e1078207840534a3183e211940ac825b04b2078c0ef8f0f22c21e741b1920f08f921de12d881f103a2934518814b029e1eec1078bb1149213340f180da849f093c43b89198002000c154487781121c7e36784ff8db63cbc405424f898211941278bd309fe103c61f44ff9f0a4532127c12701a202f4482814b0d9e1b547978f4d026644245ee8649041e093a09bd08300c613fc09b88630e3e2f540b18c331fce30a41d6909d18551c7e48286d51e9a0554068825b04be06a40a08153041e117426089670e3e11f2431c15504b6097c5cd8ba102c605042368bbe826f13fc068813717362e840d48153041e218c43b84cd213a2ec243bc6db0f061f4c84e8bb107663f9c5d5486397360a6414e825b04be05ec5df814110c61b7436d89710f063cdc8c1871f8c9216a438f4863814e13341108bb121362f1a09bc4ff05320a7412d8259120a1b3c36a86db0e1204dc0d4817317aa218c5468a8f0982029c26680a303be07940c58c2b00b22a2c39f82eb0fd6083c22f8c6683530a6414e825b04be04e463181a8826f241451687850daa3d34068829b0532096c12f814b02a604dc0a083c708ba21dc117891917d316a48c14919841e1c7c192824690ef083c2dd90cb0c92130423e4137810a241451687850d9e1b6c14c829d02f604dc43b853907de3ff414c829d02f62414516878512322f84878909d17d1246648286cf0db6133405180590ec2241451687850daa3d343848c79196e13043bc828312ce1a8c0c548779232029c2668877044232ca48ccbff0e96301243bcf6701451c760fc91f68ba7082c44a44ff85320a7412d825f09fe3dd438e8b9f180e174c606837d07c23fa4604803b01121b5c35e9001184214e47a2817b1f6221dc09c45d38bba177c2e983b321d2304436b8c0b21361af4604900118411c7638e891920762eaa48cd03b1852321404287bb123231e4620cda50d9d2466046808903e200ec44a903b18811c7612d825f0766011c7cb83cb078e246402c87bb176230ac0a090e902aa1c727cbc3b304b2097c09080ed1f2e2d246154f97987e103c1d98085028a1eec62e8bb103f213048fb914d13ae32cc22f80270a723d146524f7597a640ec7ba8be089ff3e5c27f8b9b0fa61e14516808d1f0b07c40fa889517b113fe7c287d30f0a1e0c51686db011202340008037007607c481280a302aa321427f8f99181113fe12e825909fe06e27ccc25b184a303c6264f8584b62e845cf8bab010a1f4c37b878300b21b6c7c24f9784b63dd41fc8ba1173e02143e987bb0f062ec436d805f1f0b40940518bbf1eef05546074f758bba17642e685df17a62f545cd8047010a0eb46818bea990b096c12f815502b2058c6148c4f19093d9605186db21693d8e36b86bd20013ce620783929e5316c45e64f258cb62a0278ccf1921e10eee0fd83ba9d6b08b41f985390b76168271cc4c708a935061d990969a07097412f837f1f3d1eee1bf825d04be011c7cf426985560bac13487ba99130554627c46d028130fe023812114c9308e10784f505fe0cac0dd4c0b8b7e082c27a82ff037614948f782590c56178432f827c97b7080c8638b8f9e5247e2149c293053e))) (q (q (ReplayFast.packedGroup 6 0x6c83540b38166024238dc8d921d10fb602584fb073206ec0748932816702cc38d8ea500d242741fd89bf1a7a0fb41d5842d17262c2e6fa88f90d9e43121f6c3c307da248c6d48a7b881e29524dfc0b3213a0fec22f871b1d4a012c8aa840f1f7e1e7436d89bf07d60fb47618da902c62b1c3a4c749014d26fe4df8df51b5102ce5c9871b1d4a3abc5858d3d07c63edc8aa840f098202cc3eb84eb083a108c028837d18d631a402f907507f60ee405c807d00f20536226844300ce144c53d40b39c7a053423287c108f602cc3ce8da90db62462585ceaf010e2e046fc8153120a1b3c36d8b971c7a018c6d4805f01460294812815504360fec236813b004600bc585871b1d4a012c6358c6907de01ec45e8a030fde19ec4404b978072407c5c9c0631b512e0638d8ea50096021c21281211702053c8fe4b818e363a942128121009603240798b811ce2413c01d8457011210b44eb86cf145a01643b78785074e460c281905297031c6c5a08ea49617423c761471b96161c6c4c08df88e37018c6d48b931d5e017c38d83fb161643043e98d3d0f0a1e0c37c86db10162e025cac03d203d2e4e38d909d07f52e0671e80a30192050c2368b4f82aa04ea38dcb4f0f061b6c3c287651616018c6d483f91a7a02e4812805900020e2c20b871b1bf12d3e48f8b0b80c636a41d98eaf2136427476183fb02c62c2c36e901696170ecc7578b491bf242741fd8971182d2b1e36d873f001a409253ec37922290a3e0ac8f0f0d9e0a3a50ec5b11439160e0318d8087f7160c6fb8091098229f469d83fb1d463f9c75e8b3f09ae13ec7378203158e244a2c1c09114fa34ec1fd8ea31fce3af444d896687f729f469d83fb1d7e024484d83ad1d590fee04883fb0b5e02521fdca7d1a76160c585858314fa34ec1fd8ea31fd207f475e43fb87f6024453e8d3b07662e0475643fb81220fec53e8d3b0f0a28b43c186db00c645dc6d3458381222d3c2c18ead14fa34ec5c0cb4912ce37da5a7c09114fa34ec0318da70b5a3af47f391f71d45160e0488a7d1a76018c6d38b4f0b5a3af47f38ea30766160a5a7c09114fa34ec5a7809114fa34ec08f8ea3007600e47378b411bed047e01e83b3023d2dd603484fb12662ce63c788e107863e7253eca7d00c6369a53ecb3903e229f40488209042239bc75e8f8f1eaa1f248fc84d709c21f5c7514b399672420c75e4b71822240aa59cc09114fa16b48c187850f061be436d880b1c7602e404880451eb6025c75181431bee442c8c28eac963301a428249fb8f0a27ec3c14a7d94fa3afc02280910172018c8418c610fd231cc6d38ebd07863a8c29784c1163237dc0a18e3b02ea05645298f1921a23ab258cc0912216449a53ece6f1d7e2c6475183e3008a0e548418ebd012202e42de807d0982113444d8a7c963302448418ebd21363ab48b787670f0e226c1db4a9182b22a42586d0b70e552c2e0fa8e6e958f194c04a4ac59ea23dfa547d1b303692a362cb8fd2918b1804462850094ff006c011807894e329c45b88a7114fd29d65468b7114e229d2546c68f0d2e1a245ba4a7f8d462e5a538c6a90d2629c253ac68f0d0e2dca538c69f172929966a1805f19e91c4601e8711011d296e01e8fbd071d29567df90750f4e00047dd4a4d88e22e02480c9011209226626b8ec68a7b14f41e880691246226420483aa94971ef47a443e988da02141bf83e894633cac0f749fb8df21b6c4054953810a3f1248cc1590999244e04686d70daa1a047a688ab9eba1572451c0f90686450a3f6c26721620762265c61109961fb229dcb390a762b141768ac68a770bdc1788aca89ab14ec26a489b8b62025244cc4ef0f1d222e0fe91f6893b01248224497893a125c1ef472d8e021cb44fd4877803231fa40fc353069a191a097c6f9025d04ce05e81930d721bec099406b80d60fe212ec20b04b9207628785228f771b3c838471f817a04ca38ac3e11f2113fe78b852287ef0f84279856e87bb085412ec4f5037506a60a381a883a33cac8a4413785e643aa03ac7150ab900660318137003201d45cd824f17b202e42ee85df0b9a17640e88beb17f201f412e8be10a020ecc2708a7484bb02e45fc85d91eb64554106844d17262f742608f2480eb00645fc825d0f0a01d48c1425d80322fe451690c704ba2f620e8cbf907a62e6c034909b17fe16b43f589d717ea07445e943d38102207a03ac5b11809006603a83dd00310a3e48c808881431e1488187828033006403a871f011900661fb801900be01d404686cf0db6028c03a801907ee017c1bc815502c602841e9828f145a1e1444d442987660fe21e9c25b04be023436786d5145a1b6c7a68785014605541e943f780ea0f760f881fd112a10a21e9c14108ba13048899182803301d400c86cf051e0214044808d006e00ec0f88d03112a3112147cc35218e309412ec89503e2023200cc6db04b6097c00c80a3204a05544518155014201d412e909d18650976034815504b6097c04281410dee1eec22e846d190a3ea460c40a184b6097c61a8c4f19ad006603a829b05320a3c14e8059000213fc00c8c35010a022437b87bb0daa32341fb8f4d182e427466b4019801a01640058f5500ea0a6414e825b00321bdc1e9808507ba0eac0b981fd214608842608df50436028461c88ab1866222c40e84992315) (ReplayFast.packedGroup 6 0x4660738447033e073403885ed08a6186c1b78237063a473412181bd03a62bcc5718a9d02322af20e9c31b063a0c241f8831d063e0c6c184848d091218bc0e98581152d18be3538a768bdb111c03981b1039a01c412c85ed069e114c30d8bbe8bdb039c223819f039a01c418e831f0bd9122618e831f15862a6432e84888b03077c56c8581153511de23b8ab08bdb28dc5198a47147a291451f8581837e122634e81d2888f01cc160812111710fc64958ab6868b11b41f842e58b7e14020e6c581039a039c18e8071046e29120e6c07101ce0c742c082390c5e1134184831f05d212340e68aa115362a7c34d82e50c610736073831f063a01c4226848d0582160411c862f0612073456c8b01088e2a0c584875f068a1fd2223c4470ce621042418488839b0aec073831f063a01c4226848d05820d3c11c81cd06360c2417482590bda185c31084470ce6210458f81bd090619fc31687a90d362b9c57686c115251ea615d82e90ebe1ff43fb899d0f5230940ea45ed85761234541875f0bda1ff43fb899d0f5218c457d81c1184e07522c0c0e7063a160454c80e7063a01c4560831f158617944a3865d863a06f40e08abf0c320dbc8e645818c5e113403880e706360c74184831f0b01123624685e515d516062c081df14751606174836f0486160432e81df15b1197632e81df15ad197632e81df1535197632e8b808b032bfc5808a9f0b021c1c32ec5e50ffa1fdc3ef87a903be2b5434d85530bda19742d9862d0af619fa317c07101ce0c6c18e8309063e2adc55c8aa7152e183415d8a35046e2a8c1218ab50c5e1fd4407825311ba0d040df8abb0a16111c3398aaf01fe2a2a383c2bb0c4519ce24f8a568c67127c26345818bd217945be43458c660d1440781df0ce62b0c2c081cd15f918c631885530cba12342f28ae88c5f2adc5c08ab88bdb2a9c56a8ad915b62b3c56b85530c5e1234172865c80e30484038447795a2077c55e40e99d1e07d46ae407180e6039c16088b9089e114423b807101d106260208f57082e4822074c61506de08dc8e685171ed101ce039844f00e62c74073831b06de05ac07491cc82d701241cc4073824201cc073831d063628d403980e7063a05ac18f8a470aaa29020b5c07302d62a54073831b063a0c2418f8363022209844708ae1156635246878a510082105c57280e10bda1bb425887070f42062460b91bf02aa35847a48d1e9567011404b4a519a92343c20b8aac93cb2204243416b82d601ce03982430a4905ae073831b156612c41b1811111c20484342816b13ca02222f6caeb159e2ba452885ed232e15e2039c5ff0c2a039c18d82c106de47340398acc95c317fc073831b159b0b04090868504fd2ace0738477863a0c7c23b492b92562b5a52bc063175501ce0398399024209fa242c6150c3612146708a571489220644084c6952b039c18f831b14f316fc2b84a57947e1a74523439b87c20e6a015c887005600d251eca3d0bd22912528cae30d3a2ba2246c5e90bde2c12244cb05152a2a845778c2915d5121e1e183c709551216246848714ae12145284487890e122453c4aab83f23d620e5c34f0396473213bc1a304ed2a0e61a869b0d0e2c0a53bc69d1601294e34d8ae09257077c5604399833206d2073c92b14a608fc11c80e711aa090c51a8a3b03be28da13bc1bf227504660df8119057617a489c41778c2a03a630c852081cf294c302860914ee039c11f824301c6025c074839904ee24ac2df817694ef08fc12191690d0b27cc282417794ee28d40bb8ba315660e1c54141778fe61a140bb4a83955a2b3c17a8aea94ef2b345d18aaa94a730f430485ff0a4912365418a77091a294a44dc0b31136024261ec2c1024209f261dc4f50a49187e54b8aa3156e06fc30f4c398cae28a40594c3596022c143478b0895c32c143538af4959b2b8456682f515552be61a88af88c43185c1a991cc83a70aec31081d2839b0d3c30c81cd23992be609c817295a707ec69a4139a0d204e2559caf915a60bd4559492b869a26ea30fc1190bca24ac30f4c33840a196c4894c2b869a0b8223bca47147e11dc51e4c2981fe0aec0804c278f5217943188c2583ee1972610c15910222e32072c3e301c9306e0b1845f09821b743c287ab014e324c8c14c198a8e3cda608c6531309302e7989024981300f48039024980f00a4864476d82b20aa405180110ed930161bb84e697ff105c8874b8f971e02325fcc3250cd1234e16882890326234c8754bf59cbe058c6c540e581ca45525f5ce6905a238aa455c9710e6e22aa4bcc52f032615744bc81ec97bb17242ea85008e5b1cb43d34bc793f61f4a4c4c98920123db45168bc717b92f862668f8b21b52f763c290da961710b4585414ba22a052a5edc81118e929f622f8a7d21a92f66132809497ab44143ce40c180a2293c1f183ef018104c6098915697a713845ed4bc7a44a1b3a5e0c62b22312efe03e807900ce41ca060c37d018241625d8c47108de3e0a099c03f0265216e0df885a97570d440bd4ba7879e0f443234ba3816620340fb8d2492bf01a4210491f92be247a5d0d0251f16456a5cfc04b173701a403d4a758cde29d2314c62923d92e5e02991c29727032483d416b807a05aa1bdc53506f5031e03280c685ff082c17f4b81857640124dfc01919891916042864491b3)) (q (ReplayFast.packedGroup 6 0xc409d83150281237625f90b291ab03cc339904e8f03302c48246f386ee1e02362c639064a3eca2f4c1fd1c2d106e497869f12590336042806501990af615e86c50bd2188a14ec401053a1bcc20d48b98be2068413390b1141522760df850a91330c7449348959ffe124a448c613051a1e6421a486990d221bc0d288868fdb17d40d287ec81cf06fc073486381f20d0a420c3e1072915fe22f84c11836204c2bf857d0f63029c3d8849286770cec0df82b320691fde29c85b90b391f2622d84550c4e46e23d4c0631b8632ec65b83cd004e007c01983d713ae01ec7098111024a04744808b1f02c6168c45e8ef30cf6280a3afc4c3216506ae02181aa8ebb0af44514743807607d45524727970a2e1c34f8b6a8c371af490d43a98c3618641d446f78b62392a35fc5bb21950a5614a829102f515862b0856707bd1aee53a8a71168d19ce44e80ee8cd705248bd46658c5e15d2330c52f16bd197617c89448c630f5c1e285bf0ae918be32f8661132118861df85568c3f181413e45ed828e08342cd4589838a16243f045b781c645a22c8c6711f0216441df8503091e10b42db45df882e0ddc23d879d0f421cfc3b385271f923d5a0a6c9710e8642e423e40778172024403b83c707c639a403180451b2205341d991851cd5053602289810fa62f1c6f287850f0638a409087650db63154854840f02aa43b41c540778122420c89880b30a5e01dc1fd909d1cd60de40a68e690766177c39f84651c52050c4c08de48bbf42d40484077a10602cc29780631b22011404884b308be177c735806900ee058c0888ac71719177e84180b30a5e02441ce814d100639a43c190f08bbb11b409d414d9fba05340484073807e01ca0a6c0b307c6455405c8fb708a6103c3eb85dd07f613042ef842109d6053403e45df88da108c20e807506fa0ee41f786bb129d1776259845f17aa11ea2e9c22103ee2e422e6c6851e8601f40d9860911a9160629481fd04421fec00280011e8e428a254c1f123ed05f610d817c89430c841b9412f825e1b72246c8110f39122682b80f288a702e4229448584c2062223bc52f03f6284a229cf5b10c61f02221c251067a3cec221430f869a0c3c1b9444786a6274a082c35b0209110e2f882f904cd0f4e18e8bd0879717fc8c7433f826a2242086c5ff058609fa083c10d020d0b96071831d0bfe41ba14ec0fb022d0a6e07d840101ae10cc3ae811684bf290c17f424f881e226211ac5330f0106c629487808253006411a85d3137e06c4172812900c62fbc4458bb6846b06c4094806305ca00645f78bb7189207a60fa91f6836304a42bd80750bba173414d824f21060f4c280851303a6147a0d4c019176d04e601d81f50ff504a617281b100c6096c12f8129003226fc6668bef2106174c5db8c49007a07d484e8c9f046a11b40a0808b02aa3102094c54306ee06c403180750bba173414c829d039a00645f7833f176e093c2808c4909c207dc09c8173185e04a40ac8091041a2c4209cc0190a8617642e682990bbe0a7412d825f035204e433580910286196c609842b03d10cfe00c806317de096c12f803d1efa1b3c36d823508da05040aa84cd213a327a11ac06300322fbc01e8c2f203e08d20d8c1b10032333411ad09b193d06c600c8cbf053a018c14c817b003201d42ee85d90b9a096c12c81b1046a058c1728bb7049e420c2808c49137e13840fb8b11041a02443358b1285cb01d443b423580c62fba0d8c06300322fbc02f90250dba28b40d88a7b187d06c603a90e9120a303203ac01900ea08d462485d3112a06c44df81f1040e135c048852f0cb60cfa11ac07504f6018c01d823505ca30ba11acbef0096096c0428d03193e022436786db046a13347bb8cbe85cb09ec02582e51a060f2c7db42e580ea00ec0318bef203e327a143c40f11c109ee03a806304b6097c00c8bef182600e404486cf0db608d465f909d193e407c2668c89185d08d636d8811204a30bc02c80850ded08be22f84b3229d01d600c8bb707a6327c1bc824f0172420c6248f5b137e064c0f8820d0a5e0244094828718261f5c32d803f04ca135c03a4129a27e30ba039c0bd03ee064c35f80730d721b7439380a3025243aa0e9c5bf03a507a620b8b7a83a726fc0f481d3003207dc62441e983a616fc12789bf003207f45db41d380c600640e985d90b9a096c12c8bef03d22edc84189bf045e08d411f820d0122088466886650caa09ea117c01903d22edc84189bf049e312405c8bef03a616f42ee85cd05360a647ad82e518fe13841178221165d07a600c8bef03a616a411081e91892400435e86d70b7e431c4df41e98a66174c44a89bf0362081c26b80910ab21f247aa81e9000a404213dcb5916aa0bac5ab41d38b7a073600c8ccc836301248d7412b909604663498846821712841af810b04f6175c21e40178ec2005c7d183c90a820e541cb84091f05039e1a380f90a1501ce39281931f36005409590ea80e3039c22380730362073418e8309063e096408c844300e2018c03c8a7f15f2019c31084a906de12145df407181ce111c0e6807103a50fc61c0837d0855074e11b819f063a0c7c12181d307e22bcc5298af087e318bc58286a115fd074e18d831d06120c7c22983f108ee074c56185e50911074e1f881d308ed114e30f8ab883a716040ef85e515b1) (ReplayFast.packedGroup 6 0x7fc01d80870b7e133c30e904f0bf2264431f8639011e1b5c36a87570efe1c2452182eb0d660cfc2b4886902aa062a40fc3d707aa0b1c40f83728c6318c450f8a1b0d3e262a431c0b110c6295a538c4c313e9294652889f113ea1a6c4f64a57810e054c32b889294a7224c446869b111d29465288a1f0d4e289a528c6a10d3a286a4b7c99f135e1a844d342eb81620bac47589650d2e1aa44b7919912d1290e32480b111d20c1c4a28a418d2e1aa44a89199129128f648588ff0d1e240a493c9270d2e1aa45154a37946e1a5c3518a2e946f288c3468a1e93c33ccc3de486987aa0df401881410f7a21c44348bea924f265c347898e8c6318c44c9869b131d18c635486a3144d0fd6423869b10910cfe05883d5121621ac477868f0f7a464416389028633017c134c1632039047e305842a81630dfc19f811f1aae0df476880b100661ea40908e1304d23a243aa84d70ef109a61bf811f067e355c031837d1da209a41fc8ef71dda02c410184e1171e3be42de83f511fd09a61bf833f023e355c1be8ed1007a09a40448a2d0f0a1b547a686491dda1304141877910c6384a134c0b10c61047e031811f06fa0cfc18c8d4d076609a41ea83cd0062340402f891f1aca43c45e38f650f06348c0aa876f02820e8c2169046914b0b44096431984d20cfc1ea837d00620c640318db900be218c7048039203e4074725815502a604ea431c1210f5119ce51681f9011909a608f833f00320df43398d4d179e22948788d130f0a1e0c13486f90db6348c40580631a0119ce08f83ad0ce6047c00c837d004e326c1348e4b08ca218c01d8cb11cfd218e26080b107ae0f141be83750112453c3678a2d0c921cfc3c291830b52151c2ba8ee28ce7047c1be83191c122414516878517d2047c1be83191c12241436a87090d9e1b6c26080b106fa018c6dc87a900be0294088821b1fee063a18cc3ad023f0cfc6af837d1db200f401380631b96407c72e811f22521b3c36986db0ece218c2668f3522fa47dc10e8f0513ae0cfc70d815300620f540aa814119a60df476c80b1078a0c641868313120e1afc47788e9082e3c0c15585490885047e19f8d5f06fa3b6401e80631b96407c72e805f19a233541ea83c50062047c1348e1b120a407436781550db6050409d831903fa07d48478f031d222cdc7824269803e00c40908145149a40344c8411f867e27846af40b184d20cfc1bf8d570162047c00f8031124e22943398d12924f103c0588269067e0dfc6ab8bcf179a047c6af88a50982344c87884270f0a26444b88a4d20f2348a452d10b1abd19ce0908672913f46fc813818121f509a603182688f53007c013807a84d30dfc3d48dc31dda07c405891290daa1c243678f2f0db6047c00f80270982202c72a826902aa41340c347a98162047c1078429040e07c489486d30ece1b5c38986cf007a0dd40138f031d22372c0c984e10a92275c02f86b5035a035470d426987aa249a058c11f06fa0cfc6a6837f1da202c40aa80631b72133436e820f040e28b477190c71cfd02c608f837d004e0f34058832d064e0c8418a8269183e36e2134c37d00620f540a08e4b067e35341bf8ed103e2056448c889f114e229445a86dd0be2447413440b186fa0f5401383cd0062206c09d88651c9605640588db88953017c604411f867e0df41bf8a3700c6047c6ab8ed11b8628f42548ef921820fd62d4837f067e355c1fa87a8947b07c419f806306fe047c6e1837d1da2355c89486cf0db645f465a8cb9003e009c03c823d048208cc4c588d7067624a208fc063067e28dc0f883d5079a00c451e8a410766047c1db8d010f06017c48f86db0ede359448c84cd0746348c0aa842d2091290651e8a3700c60cfc0f8837d003e009c6a68db9011a1b3c51686db0f0a13341fe8079030608f4120898a947b28dc031833f03e20f541be8027006228f46a68db9011a1b3c36d8919099a392c0aa813b13ae054a51ec5a9067e0f5c1e683b30852340451e8d690b5a35ac80190b4947b0ecc19f81f107ae0f341058d3321e21e143c1872520063e3c6b54a37946e007c01389d71e2601e251bc1f1067e357c1be8ed9007a023c36786db10c6018c6e5486386fa3b6419f8d5f007a0dfc77683d50062407c2668b4f1cb91ca600f8728905741b44bb433fa1060f1419f87b381721fa219fc0b9067d16de2db82ed05de241a2dbc8ef05ea264a17dc3d311d60bec4b543d385e20bcc483433f878a007c04d8099041a02542db833f147a20b441883d3105516de1e2801f0136083404a8a411052026441087b3105a290c418823f1086208c0df85b7105720ac1798a368b6f413c2db8fa1108e2064424860d05762e044318800948705fc1758a508f670f1400f809b041a025452088170f66290c4184a51903216dc41547b3878a007c04d820d102e212c414809507ae0f3411f834d1086168c3d985851092196c7864a4390420f54019801f004e0f34018818302fe20e4440881894830f1400f809b041a02641188831147a20840bf88190b6e20ac17582f9105a16944244a3d878a007c04c833f105a0bbc51bc669109128d61e2801f01360c8404c4a3393f6460a4c4c3b3131243a2509c8d508b519961eb83c5041e1992503c0470172050c04b49d3897626fe8ab8a070f05253e2888a029257086c0e880a4924f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19a42fc842b0cc626d443d89a90c7e225c06b832f0d2e38146ed81f108ca11f43d2852f0fa1207e015887501ea02c41be865d8d4622342cac6530fe515ce1fa8451111d0fd6015887501ea02c415b869f0d561a4c4498883112e26d4799860310ca21ec263848309321b0443f43219436288c3438a1e85db17f41f840998d42220a015c65d01ea00ac04c857311fe0df41768cdb05f602e451a42ed863a223204cc02b0cba03d404c88ff05da24a446b8321057e0dcc1a681df12c90c8647f837d19b625140d08e7b03f639a2176c65d005608dc4214099805619742b9402b85da197407a80b107ae0df41e6887714ae447c53b832100560b1c2fc837313220c8c192863919b602642d188c5046e1652015c2ed0cba02c407a837d14ae29dc1908033003e009c01883f505d20c8c1928cdb118a21bc435888f005619560d3817887eb03d433482ec86430c7c7a942ed85da0afc32e80b101ea0df452b8a7706e60c7440d865d14ee007c1e683d7223e09640198027046e22f450142fb838624b2176c81f142a1974058837d05da16c417d832113e207dc66d8e7685f702c417685b1103e024432a894d144e1a3c51783f5047a205c17d42ed8162207c176865d016203d440f89f114a6261253bc3d7079a29d61a791d494a70df4019801f06e206cc05981f31cf5261607a837d0162295c32e881f13e20f341eb8a15130a0cfc2d181df06a60dcc18689690d3625aa4c2c23707e916564c28594903f2854163861501ea02c41eb83d506fa21dc2618a53098e189c4c8881f061a191c33b8a5794ae16c42d58ed694af3b542d78ee094a702c4019801f004e00c44fa868913f20d4c1b984a1061a23dc4ae81df123a08dc41c4a41834e39ea51ec143028a0dcc8c8834d0f79285651e80b1142a224c3508451110528f607a80b106fa007c01880ed142a224c437884d0d42220c225887b01ae194c7024a158cba294c0584099878a007c04c823d013927c648389e192061a6c47f465d8cba090c4f048b991ee233448e893d117227d232ec0f506fa1fcc11f82430472209441486b70386336c184865c93c30f1400f823f013526160e18824925f127c16f492d9a9207d473d46b7a2e607f4569459599b60df46a48e7b031a07d445b428587060dfc2ca8f1483bb1adc04841d783ba0a140eb418d831a06840d18940924f07044a34911932602c4318898b0a2e1a844c3897f073e11144bd48db934e146c07e48c1898627b435189f490d321a4517869913e921a6352868d13f1218e35286ab144d16962d28a270d5627d2422ca2b0d1a289a416c0b11326263c343869d132e29844bf46b3923a077c4ae465d83be20b22d2c69f0d4a27c22cec6170c722642267c0d71bcd106e20d891085d70bac46f433f925224b434d892e85db08f41fa4297852e285a175c8bf0d3e236a14bca150d3e261a07ec97313561a7c4d740f581620f5c1e2837d099e16fc07a80fd10ee199207ec3d7078a083c2ba837d0c2a185c6218a3d01fa08464938a2314361a4c4c540fd841e0f141be801f064a02740fa8bae81eb16fc05883d706fa0f3407a82970546185430b8c83223e32642d78a2314361a4c1b9898a81eb0df407e80f52106351207ac0fd0b7e0f5c1e284cf01620df417682111a6a03d42b782eb067e15ce11e8842867f287c318898b209e1972175c37d07ae007c01383cd0b5e352c17586310a2e1684119807885d70df42d78d4b07ae0f34118823d0b42145c1fa40f586fa03f405882ed042234d41eb83c5099e349c43b85bf079a15a425f833f0b5e352c07a8231100e23042fc852481eb0df469a8d2703e20f5c1e6859d0ae6099468380f50b46169417588bf034a260a07ac3d5003e00c431c88171f660bac07a89e112fd16760588845209e18e449345738162290449a433f83e202c4500833f131615cc50d8693144618e440b884505d625122b9d04f0bf225144c8863f05d50cfe7d082f191ae06944a242ed86fa21dc2df83d7078a133c1c085730aea1a4431f833f0b3a23fc4b282ed05e2262c7d089448b3b0f5c1e285bf0aea0e042b986910c72133c1be801f079a16bc2ce85a30fee145c4348927046e026c0f98d268b3b0df41bad0831a950cfe1be90831a6903f61be88770b7e0f5c1e284cf01620e041e6833f012203f42b985750d221acc31c88ff10d216bc28b859d1d4d03f6048837d06fe3a7c1eb83c5099e39a401d83d5004e00c40f8819301fa192404784bf0dae1b5435e8f4d130a11f488483fb077e38d40f690cf059a36840a0805f02aa407207ec37d03e20f5c1e284cf1cd216fc2b784d7032600ec1be837f1d3e316c62b837500c6368402f808b1e4e1b5c36787130db61ad40d68f35099a03f4156821d043e40d219fc37d0b7e0f5c1e284cf01620cfc73b88630aea295c424823d06d2264a52bc6570161218e1eb83c5099e0df432486b310c6290e0318d9290c712fc1eb83c5099e0df41bf8e750b7e0f541e68031011a1b3c36a8a2d0db63d343c28f35099a44243a5821b02aa38ac73e904b0b451ace1be863c867f0df405883c510ee0f5c43184c303fe00ec2df84cf067e21a41b486b290d30f5c1e283810ae628f431c86908d67022c36a87090dae1d5c32480870ad20c1c181818b04c20b340aa8868867f0df405883c510ee0f5c43184c30c92) (ReplayFast.packedGroup 6 0x6e2085c0b107060dfc35282ab0216110c441886911823c5c546851b13ce172432189e312ba233417782b30382267c26787ed127a06e616180eb04fa06e413f444382160aac015844b0996152c1428509088a0d742cb8a8d14c21a0c3168643090611442a88443067a17ac46389c110aa26dc2db89588bd70e1c46889fd10b227544b085b78566070407d839f04a622422a8c8c313322684429899b12ae268c15981c10bde03ec309840104a60ce489a454b899602c4351802b0652269a265c0b10d460d8c1c183810bf6145c228851b146e271446b885d1422111446482b30c2207044ec8965080203ec1298339051a1e64219839f11b5042e15580b100561544085844b099628dc28d8508899702c4351802b07ae0f34222892f14c2152c31684510996145c28d85a0899715ec2db89a7118626644d0899b12ae164c2f7840104a6132c4d145b78652164c2f58387124223444fe885913aa16dc4b045eb922e231c4e08855136e25642dbc61101f616da284c9b3141a0e1c4e6410b81621a941bf8869123a042c4e880b11182233415981bf0a32146c4f389e3133e0e7c28487c70e42076a2a8c2ab01621a942a8891d115a233405888c110d20e0c1c0851913ce267c30884cf089e17f442b88c901f225742dbc253067516563cb899d03b51546155850b803e009c7b94443915e0e1c45442ab81621a7c1b1888f0c6216940ab8551116616542db89690c860b7c1ac8a8d093219fc20d89dd0b2603fc14b81c50556142c48142ab86c6055c34f881706262524155844303420baa2dbc0b10d3e02c42db80b106c618c411d88468b6f0d8c318841b108e09040ef89028b2b02c4318838306fe1844309829713ba164c2898499053e1a0a2a8c0b102ae18cc2d2454b86be3c82267c02b016223044dc851b07eb0e1c4f1432994020e1c4e2432790d2265c4c9868b12fd0bc605a89970d2a262a133c3d5006204fc497813a82af211434f8693145d03d630b863903a6264205ac0b50d5a1a5c4fc40b594461a644f6402b865200ac07a8033003e02d40ab89930cd20cac19681b30056055c4c980f50cd20cb447783c506fa007c1fa415786fa02c407a81570a9630e401584cf065e260c45f81a5034623bc193893482af02c407a837d0c9200ac13380b101ea0df40ab8c39037300cc00f851b151d055e058802b004e262c350815712fd02d619480f501620df405a8c3903720c9c2a8820705e115460dc80b10d3e192401586310a17090442342f186fa02c407a854b0d460cbc28582f11401152e3298e7a837302c435181b9099e03d4197837d0a16235c47f8a010aaa068c73d450b81ea02c41be8594899f02c4324802b01ea0df413341b986fa02c407a86a50d46192401581b904cf165431841b98066007c01390e313da055e228902a816b055c19480f50cd20cb4019832b05d202d4058837d003e06cc46281b905f60f1400f8a728373240c47488b7056e1a4c35485eb031a242c47f82671ec21cec473899d1415055e05a802b016218c40dc810d120e067c0588a270d2628bc30b82b70c1a00ac31881d310c627d41c18033003e0e0446f81b5036618244c888c90a2a18b44b5829704a60ce42db81c103aa1c5c361850b05aa077c20d81570b2e298445a41b981ea0df41e2801f0372241c1faca7305f506e6058802b0c6204361208848816b0ca40dc80b5021a0fd4193904e87eb04344a680f5065e28242fa88df034a0fd4058845114e10fd61be838110be0fd422085fd0856277c06880fb0e790fd642f837d003e00c44e588d5099d0cbe1c1837d065d0436058801f004e043428d8a1f0d5a3dcc4fa410d8066007c50481b7064e0f2c8bc88df01a203ac42f82b3139617cc086818513e9043642f8445053a277a05ac1b90066007c05a81b5033e02c41c183810a2e17ec28d88df142e28dc50f82b30382184446486ad03aa25ac4fa871704a60ce422884450a16217c07d89de816b06e4483832901ea0e0c1be810d016a0cbe2fd8500821b0df4827810d02920bea05ac1b91412241c19480f501620df44a682f7034e39ec05a8e6883730ca407a80b106fa00cc00f83810cd217e4331863f06560cb4197857303720fd42a5894113c623ec22882fb11a221640a481a10856379c06b89bc8a971a5c195832d0066007c2fc857303720df42a8893d128a23a422887f305f6152c42788bb028e06347158e7702fe3fc22a8c69706560cb4019801f0bf215cc0dc82e9055617d42a880b511d622dc0c682670a5e1cd42ad86c30f9e3f047a69108816b0f141be801f06fe0bec0d38147013639d4715846514421e7405a86db1232364a2a8c37d0fe639ec0d388fe87eb0ca407a866906560cb4019801f0bf215cc0dc86630c720df4485895107ea28342a88a408ae70e0c1be8cdb0a010fd62fc80f50cc618e4194866906562544196890b00661874058837d003e1abc51188150fe625c487188e3038606840a391091c550cbe26180b0865300ac07a80b110ea0fd444783290d4a1a6444988970bf226d2194c02b10ea03d4058837d065219744494329865e21bc1fa888f11061144018801f089603bc1e585ff021a00ac43a80f5016200cc4da8329112e1a5c871888c865f220c1fa888f005621d407a80b107ae0f141be801f07020f3401882610ae62134076881f1126)) (q (ReplayFast.packedGroup 6 0x3ccc423882108a205fc40c42ab816208d441888430d2e212a14dc63924550a5e35680b0850b1aac05841c1838202c213bc38306fa158c28041c1846a070441882771075070607185f9050a20ea05ac1c1016a25fa146c23510610a1611a883101c61ab434c884301eb03d442542778d56211a13ac0ed085508d611a881a84cf17e42ce423581c6007c018832501622fe411a872904a23ee44dd837301e60b1c362884b108e1a3c2df884284a30c941ea834d06a21ef211cc6030b3908d6071832517f21ca40a941d98056146c07e41d587060e0412c8b78805b00b404c899281df02640778a2e821b00fc08641c189620bc20dec5fb0ae506e61bc8234834f0cb44c640998c9202620c6c25904e9061615191a882cf16b48304157879214f208fc0410dc904360ff816681f7479c78f40e39092026607180b1013203ec52882430066007c0138031108e1a7441c40fb813203ec08f8a1b016203bc08680e307ae0f140ab833f030a08f44f085750aa6063415983530c860b9c1868266831b205c05982f512d1061604c884682af0e0c1bf84fe823f02c4077809901f604342f2869b07060dfc46b8947037e070419f8f1714210436515869b144503ee04c80e3021a03ec28a82ab0bca21842f28239124e2492086c0e3013208e411f8243108e208c41f88251052179413b40ff831a234445d81a7116d0266285809881fb20fc41a8387106d026604c82ed016203f407180ef03aa0b1c1a983730c2a04a43328099089e17f408680ff07060ba400f803106fe03b425085730a3e130c78b8857055e22e2086c381070617f4464837f06360fc415b8271065e147c78b84c30d65026605880fd12de038c16380ef03aa18541a9837302521994019810d065e081c49f8cdb0bf6226404c888c821b00ac05883290d4204061fa89b881ff24f4350894481fb038c0588033003e009c0188243098620e207dc2431045038e077802d005602c41c18381132e038c49a80fb01fa25fc350898b0a3614641618983130e214415780ff070e25dc2fe88c912aa22fc17981c10fd903fe016897281fb03ec01680e3126a25cc01680fd088a25ec225897700560e1c4c18911117e1144156829b10a103f6225897702ae00aa07dc0b1005a263c34e897f098e00b4058898f0d3a25fc07189350be203bc4cb84830932127c4bd88a701f6214407e802d131e0944158810112aa03fc3cc87ff1fbd03fe016898f01fe1834058863101de265c21a839f130e228c2c981bc820303fc016898f0c1a02c431880ef132e0e0c1c086431192421c546857b0b26106c14b8347038a1b9c14687c30f321f8433a89830c0e25da07dc02d01de265c058898f0d3a25fc24c897b093e229c07f848301c624d4158844d020225da071c02d01f6263c2f28875016203f4016810d01c625da086c37d070203ac08f40e3805a263c058825901de265c30b802b07060e041c389830c12264446482eb12aa0a1438387fd133a043442880e3058209fc0cf913a821b02c431882eb050a00b44c782bb0c1a0df445181d9114e067c41685b917b903ee016802b01620614086898b0d4225fc225844508a225dc4bd885112e60e1c20080fb1306145c48888bf130e10cc15c81c10b290436015851b037204344c142c38a36260c015844f021b04344bb42b791ee1a8447f41d594461a844fc4185805a21d2077c02d016219bc077818506420754343898f01621a1c15542b383be25a2155c243108d076e15f834d06120dca0eac0ef005a264c058866f030a0c841218848830b1a3c3448a2681df19bc058818503aa076c22582ab01de0adc4a6802b088a11444ef89af10be0e1c1578a090a2e0acc50b40ef8896096407742b781621a240ea81db08960aac0158945088a11444ec89a710ba0ca4157851714220ace1cf829a8557272c34489c483b7076c344868b13d9076e50f869513e9075628d81d5141200ac00f8027135e0e1c0ed89ca83ab146c058868b03aa142c4f141d581621a2c00f802703aa142c4dc81db889e01ea0eac0b10d16074c0c2866f0056103c1c3899f0a32268c46180ef126e069415681c100560e1c0ed872103a903be30a83d707aa007c01884510bfe2644323834d06123ee407783ca83b71f1c2c4823912290616337802d005602c44c983270d12112c4c5897702af146c4c1810d870e25ca016c02b01620d8c016866f0d1a0c9c0ab8a370896146c4d7810b93960e1c504402d821628bc05881850b4a0d8c51382b7021a282407e8a27005602c41c389cb1fe61fd4400802d1ee2076c53088b5210e25ac155843f13bd0aae30680ff068606f6058838306fe06f42898297038a0e7c20d84350906466a0edc6310af6165c2c9841b052e07143f0410d821a02c41b18185021628bc3188515052e169451382b705d60a1407e835d0b2e2a343418a610c86120c24c88b512d6277c19e8253073e03fc448410d81620d8c0c2810b145e18c451382eb050a106c0ed810d120d076e15b81db056e1c84400862307060e042f181df119225aa142c631038206fc14b8285083506160858a2f01620e0c1c081850bf6145c28d88df1192285c46082b3038225ac308844508a2094c19c89df10be03ec81a418582162824015818513ea26bc1c3844b139506160858a09005626bc1c389cb089e061442f41b98bfa) (ReplayFast.packedGroup 6 0x8c0c9819c858714e41f7841f100e168433b850d0d2217843138524858326c4115920a857b0b6c5d342bb8a4a09f627d88e10bfa2cfc315844f205612744f9820704f90ade11788030a8e456a066c5b1019906760258b3f084a048426b8488803f012c52785bd0f1e238428f85250786108c20e85110a1a067431585e1003e0a9c58f86790b45033625f8eb2803f007c06642b3803e1582082c01f0209041e00f81068563007c80a42af803e125a155c01f0c750a5e00f8644852b007c1dc4293803e3d12146c01f07bd00d600f8034850b48343e5874a84ef012428290a500fa009436489f284eb091c1158a0284d711b441385dc84cf11b469c4259842a454212bc5bb041e01f42458249023a2c7a12ac0251c7d09460f98f8e8477135c0e340e581ca01f20e3c52f03e6071a11ccf2d1fd908d61328f5b03e20f8c3c7807d22aa135c088840f092219b406e421187c63edc22941df98060e2459841d98b5a423c444847683ab0ecc0ea852f03f6017c1bc83b7219a1e143c1821d0e6e3e6c3b785590ab6441c1d184d909be1f84327840483ab423c7c589fe83a70ecc8e041cf8e96195c25f917e83933eb47c441c7a1ce12420e0c7a10dda03720decc070fed06be30c9202834f07cc7f2417b83e612420bcc9ad086e129209bc55d026e06b20abc7850e6e11da095c25504ae1ad208ccd931cea423c73e410b8dda4392084c46510e5040e14390948203194c2d89155081e20142ad83bf07fa27a423c40ff803e0324026905f02762e4c0bd82950206042480681af01d903862f48d0a81bb038400180dc81fb017c1548003203d03d60ab83e880ff01fc3a540ef870e09aa071c01f0392073c01a40b5803e0d740e340b19fc62462015c2050119007e00f802a8133058c2bf4033a1b63adc1d2403180be23e2016c0d70579009e30b867f048e0b2c58f401f8f5202c400f80f501fa0b242278031004e114401685690aca00cc080882b0d5a0ca2016c0e3047a00b2013c027006203d4164801f07ae0f140958033864a0dcc8418250804f03d422780b1005a17e422881290b3a009c28d80b4806303d400f803301de026407f8030813303d422780990c2a03f41c1838102520b942f081bd0bf2042a07fc0f5023200b2077c61501c60e0c1c0823d025200b42fc85e0806703d42278099003e03f407185d90b9200c42ce802d02160b9411e81bc806303d4228844f0162007c07180ef0a7e009c28d81bd047a02d2013c0b101fa038c28481010d2a1a640e98328803f007c07a8179004e00cc018832f040e06f2018c0f50bf203f40188234806705e4334801f81ea05e42fc80270c2a03f41c18033003e0e041bf81290bc218bc0d381c10c7e158c2b281b70a7603fc04883b31cd5070605880f502f217e42ce81a7111a21d434b8896834f18542fc83830702178431f80e3046e08f4435886d03be21c20bcc0f50c2a038c0bc80ef005a0d4c1638129048619941b9403186fa007c1c08031089e09d20bcc02701ea03f4071838307020264077802d06a60b1c1b9823d037a0ccc08585fd1191009e07a861504b20e0c1c085ff0bc203f401381790c720c7c05887a908a2113c05a851b046905e604c8892804f009c07a412b8aee146c2ba4027804e275c1e540f5825605e409480f50162038c10880ef07ae0f341bf91e7034e08dc81f829301f5069e300838306fa00cc00f8323063e18bc37a417981ea04ac07786010162158c13b866902f207040d3832b19b5070644b888f0d2621d20bcc66922b20c7c66d40f581ea05e4301837d0702009c4eb842a82f304ac07740f581fa05e4095850901ea038c0e081d3848620aa0e0c693016105e607a80fd025614240ec8328825704ac0bc8524825704ac0e981d5005a038c04c8a27056208e44b5823d120e0f4c0e0423981320e0c1c0864311920b7c49790e10c0e120c45a89df0d82272a0eac17914a202c20e9c099129a00b415f83530c2e0754321896b02f20e0c1bf80b10a463c5c19f83730636077c4f8417981c6090c0bc41c1921e237a0bcc1d301fa00b42ce82390382181407a882b047605e449c89bd10f6069c32a88f282f303f411d8605070e0aac0bc8235034e03fa11dc60504ce0e1c49c82f7047623ca133c2ab05ee23ec11dc1a7046b21ec1c38886838318042ce40fd846a074c0e080fd04760a14133802c850b03f40e08973133e0a144d5423b92e6267c4d98699016108d60e0897301fa267c14b89a6838307040718237047a245447891e103be255a0ecc68f016103f607e81c1813226ba07ec1c1135603f44d380e3016204644d9869712e60b1c11b830f122a255c0ef823d11e104662fc8118838303f430e852501fa269c05880990d1e26bc4d9812b8c020466094859c81fb230c28589ab057602644d780fd1342179c31187fd133a038c11d8241122a216c47840fd81c6074c30080b10b3a26cc349824312e503d607e89c881c708d40e0811901ea20dc11a81d301c6180c2ce828d025602c208cc44b03b103f64d58387140903d6207802b0382046422880f501f904660e082af088a046407a840f051a00ac058883f0a120e1c34989aa82330704071838106fe18e41ed40f5851a02c408c823501c6180407a42af881e08d40ec8456855718043028940846b02c40e0823501c620c442182ab0d52))) (q (q (ReplayFast.packedGroup 6 0x540378d2f017e352406082b283c73f0c1c688e0818334bc02f81e31a3e03046b08309861200c2060cbc30032007c5d8804b149e16f4149839107020e341158227018241cc0118f7908d218ac7c1845708b60b6c24d8140871b0fbc2d0903f0a22145c33d907308ae126422d438b824203240a28930870313dc69780b3043207cc1c08d0f02a60a06140890c87032f0c0258a4f05260e4427b81210192107c0798f83209e3dac15f86771ad219a435d41e38326017c1bc891902b2134c15486dd0392343c05d80030e1a3aac0f1819c8567359c14bd08f0db61e0c43c4101802a01bc080829700c60acc678801907022e74678801f09ae14bc0fb838b0d021e2c1be918287170df42ac438199fe07dc1428d00856733bc1bc846505650df62d88d00856714bc1e08f4d1442340214bc101002a01bc0318cf1034e33d2080c01500de03960318cfc8183006450140518a5e07ec028406f80de030407284c1042207dc297810100a217b404a40e58982084405c85ed1eb601dc0f8852f00a101be06080e500de02fc14b82eb070208041c485b105660df476f431f863e0f1c7af437d8172196c236831f0cb60df470443898cb613048c1878512e21cdc7b74381913614bc0fb91830f0a1cdc514855a852f039402f876d052e38d437b8156852f02e402f876d041a174c0fb8e490b7a1bdc531406f80de017c3b68e2b05d601dc0ab85b11cfd055e0ab918280df017c3b684c10766442c8788be1123e1e143c189710ede0e8c14b80b905d601dc05b806f0f2e26740eb8a58852f0ce46ec40e581ca069c14b838100c60bac6d091531e9a1e248c183838b6236e21c0c0e5052e069c0318db3017211b41758da10cb60c7c6b9837d84ca01f48b4866914dd0c862de852508a21fba18fc1430192404c52342eb81720e0a14bc063034e0de46c180b908ca059c6db85bd032607dc29787411f26368410d83b0834f138419040e59486018c88583391add030618f829701ca017c8aa840f20ea0844060805f034d030610882eb07c6020400c80c10186388a175c0b90bda0baa060cfb71c3a3074060435d8b4e2ec2072c297063e017c2608081003231448aa840f0172108407287c100fa019c2298def028e044483a80771d260be48c185a90182113c07d42f98f0a1e344b886eb0e16120406e82f9031d02fe1be80be852f0c7c14b805f06ba0df405c837f09a6391c1c08383841a051c559438181a202cc132807d22d23b8c334865714dd0dfe05c90a51c090df602f84c107660c8402190f117c200cc48f87850f0605743b286db0ede0e2c79a83a322be1fe21aec4c123061e0c3c686db0e163cd48be80bf0fe6322c64780b914ba0cec0c78343822201f205fd1830f061b6c8be8f350ede017c5d084c106f20ecc1908043006642341d184dd025618440e28675082a1e5c23187c3017e3d2a19fc05f09823b841d9910b17c2247c5e38e2302aa3c1c8558e64852f017c2608e7b0766442c5f0891f178e055414b431f867e0cb44e380b901ca1f046bd831f08a50cfe199806322160cf66bd833981724292199c0631b690cbe0318dd2865b018c6cd432b910212aa18fc14705d708d405940518cb601441f19155072e103c26b891b016d0ace2a7906722a5036e1bc845f01b6153a0d3c5ed034e02ca14bcdef1c6642ac74940d3828603245c98296817f14c4283401580c6420c7f382eb14ca0c7c7f3806321060bac67a84c1003200548c180bf1a8e117c0b1854f00621b74370842d12e21eb424980d3081e38e4088907e81a7117c23c86891a9902fe7f38063210633d469385bf06521c0c3ce82b30742341c2698d17056202fc107856b0ada34d40a9852504ca35348278657159102fe2368fe721060acc683806319ea2ebc2df837905961b7436f8725017e086c115822720e6064c6a683230d72034c0aa813b0282054c78d82cd05b615c40f78691077e3c4423440d38316061c35180d3090102fe1f785390b7e420c40385a1048e19ec288836320e6062c1918155017d0b2e1f785390b7e420c2668f3502aa086c40385a1048e19ec28880bf20e60c8a159c3ef1fce420c5d785bf024242944eb8a0f083e0194161823704662c7c3158d4d0a4a0b2c348826d08d634d415981f30cae0da45a2432987de14e47f38063210633d45d785bf0db63cbc40584cd1e6a345c0aa821b08da201c2d0867b0a2241cc1618323064f17740a080bf02a60c9618a82468647006c63240bf8bba09ac0a940158a723f9c031908319ea2ebc69385bf06f21e143c1878d13f61b6c3b7870b1a2e40942668f3522fa351c0aa816104360fbc40385a10a060e9c16183a11a0e00541078153102e3d2200ac21b00c633d45d48bad048e0d8c0c781150326087400a8747017e3a8218fd0831fce352c18f874b1a990c7e7f380632106424467a42eb8b7e018c84183b3221643c43c183230a720c7c1754323a1e2442c1d987830db616fc031908306460c7e021831f00b2017c4eb8cec8647018c8418d31211e33c2190c3b321e2010c754431f8f0a1e0c3b2876f071a3dec1d2431b8d223f6a187c50d09a90c3647c8309a0fe41d4216840f05ef044471c42f5a05e2e62178c7591e6d0bb632b830685d733c402f891f20060fbc69642e7884a048489e40cb808e048406588d485cb27cc1f642c993ae) (ReplayFast.packedGroup 6 0xefc29a85370a0645348a783a70bde100c3bd40c58076022c36786db099a055402f83790982407c2a7917d0076022c367812b0dae1af43898fe503263ed464b8e491dba02ec2368141059a07b41df85350a6e45348a785ef080617143df80c50f6e03541ac42b783a2017c01d829706f20f9c04484c1203e407475986d71c8e05540b186bd1db611b47718a570526149c0c98fb50176050417d89a483a3017c01d83790406431c36b86cf145a1af436d8785099a055480f8c6f032614bc8758fb50e7e0b3405d845d065103e603180f91fce00ec0448a2d0f0a0e040c981f50076130475985a901121b5c35e87130d9e03e403a837923ce0adc1cf81d117ee2fec6ea81e30436089c11580d720e635ec191819c83c70fbc0258a4f03c5074603a91e70076033429791490e7e086c23281d11b1d0e7e01d8dd3019a375a15bc03b056e37340668dd0856f13047598089145a1e1436a8f4d0e121b3c3be82b705ee37521c0c7e50e96375207cc063073e0e042a1812900762f945f18bdf1b6e02242608eb30dae1b3c36a86bd0eae1dfc3be87091e9a07d46dc82f71b6603e410d822704563e9406b9073077e35cc191914f229a011c32b840f2232368413680f281f30fbc29c84c117ca16fc09488070b4219bc33d851120e60c8c0168da1041e091c1b1837103163de41538155213100b626088dd0cae0da45cc86b1031e0c1c07c802c85ef120c7df8f3708be103c34486a3091e063c21682f6873f00ec031807f1b710e0619990c7145a1e141be437f9db631bc76f437d98de018c6dc40d7832600ec04486d51e9a1c2436b86bd0e26079c7d28635077e14d48a7847b0d461944209818f0e8a035c3da835989ca06b219fc0bb1f690ca60a08e4a83c7168c2d086770a1a078a160c52f032640e47da873f05770b3405d9210856745746f742a59f861f2214bc08700670e74019423988be12cc8bf915a8267017c099403f807e08e2146c063210635ea11cc0bd03260b4435c86fb13b5059e02f823882af0564452405787de015a072c5ad0b62375a019c01500660394098c4fb0b7a0aea072c0150066059c00c80e521e2460c0ab84f5026235220abc5a9175e012428f85250a22353431585b11a92082c17f825d13e632c450182c10c3d039607284ed00321e143c189fb0e6e1b6c2a78f35099a086c0aa85bd02ae0ecc8f38d171a8e0ca46a48d4d0a5e16c4329838d0aae07c435b84d7037603dc123827303b647ca0abc5bd01ca1e0c36d84cd02aa3cd48be854f0ede27ec26080190746441c30985030436167c30b84ed0092147c29184f90c56055c7b4807b1406114433d8353164e2d9c5de833a82af185c0118f790cf60d648f98d1c81cb0394878806319e903961bc80190f0a03942a183e700c62e7467a852f22163aac4098ced19de33ec0ab84f9049f107c14a415780c6300c679837d02ad039607284f500c60dfa0e5c4fb0575059e05c87e907920f0c104804f0b7a059c126911f0a0a009403281cb0365077e7bc8a0282cf08242de80b90491015e2358541051900ce00a801900c60a5c019816703be1304159801500ae13ec1278d3f040e1d541cc819b0a2609f4290424f89f6055c2d482ba83bf00640b3805719fe13048ab84fb0f0a25c437588e1081e02dc6798b2d040e33b44f981bb00f6098408880dc82cf059c0ef84c10565077e02f876d09822f145e58bc91a9634841d9910b21e22f8448f8d110f0a1e0c0aa815d1ac6014c06489710ede303c23683a3244610b469f80b71e7a103c231840d082a04844be84c9172e446416e85e082cf0de467f8cf5098216b40b391570766442c677878519da1d940ab8cf3028a077a0d3c1a7049e02da019c963054a130415982a500be1db45fe80331c92075610480b9067d00ce02f876d09820ecc88590f100661e0c30886db1e6a086c1c08de1041202e417582491bf616a40ea4381809e082405c8c61235a1732152c379054a16b40b3820901720e041cf833f1b050e7e05c820922160cfc6b643818172082450391ad02ae160a170cb93054d0a962608db7221643c46be878512e202e463091ad054a36ac2328f3c852f018c00a82e107023fa46b3829719f90e0600a806305c20e7c6b38cfd070235221cfc015067b13d410585bf06790e0684890f086ff33d48858ced041646d219ec75502d6066c289851e85c3258c10b82e1067a36d402f820901720dfc2698e47067f0bac13b433da21643c43c186db211e0cf2170c33f1ba5085e05c8216854b35f40a18d8c8297117c0a542a38a663aaa0d3c65b0c423cf20b9c2a5054605cc4ad41318b623532080c1f70261036e10088d2817f131425d8f0a80df131425d8e96802b040400a806f017e0e04170839f034e00641d281f70a5e036c1c68d64874b16f4060821b23ce07460e8801e834f069c0e1852f071a35321cfc05f0eda07dc297838d1a450b8600c805f0eda34545d2852f01b616f469682e1003e074410d8f350db61e0c8c185b11a650b8623684c100be0f9c69382930766442c5f080330a8234140aa8503181e488c40b82e10456167a1c8c2010cb622aa1c0c01500de040405f83810ba607dc2978d6b071b16c4329918d23050a1e26b82868703040405f84c1002a01bc69882b3a122455a0e8c04b149e0a4c1c8838c8183074479a40bf8202)) (q (ReplayFast.packedGroup 6 0x76623685dd03b2050212fc3f71ffa192422e8f3908fd07660a983150e31075e7df8dc483970fbc2dc83c7090e1fbc25386250cee10dc348851f0a4a144488d41c9802a03f4717419f9a16134c68d417780be005481289191cad03360ac81c880673e1c1cd402b810a032401a4015802a00ac5a0819f005604a401980cd1696018c00a8121214a32c41918b97039607640eb817713e61274120823304de16041608f791dca3b7c0c2c3ef0309075e01980cd1696067c26b81fd0982075c48941d98da231ba0e5cda1040a0e0c1c4419f8056005408cc207243900ae00a80cd0066097c015811903e20234516878518de04640f884fb04fa149404a85a9071100ae00a8033019a2d2c12f802b0396017c3c08039203a2414516878518de0a5c0a98155203e04a42a18049033e135c0bb80951c960dfc4b381d908da17742d48ee500460c8c28f8321129d067e00a8033019a2d2c12f802b0396017c3c08039203a241436786db1e6a28b43c28c6f052e054c0cf81f10dae1a04297855d03af196c514419f83fa067c54b81d70e2e1c84407880104e6135c2bc81bb07962ada139ca9704362e3c1a58abb11da16a41b68247242e2ada015c25f006603345a58df1005628b43c28c6f1c11072e12f81cb00c6033401982730a86259c07c889a84e703e46b8425f802a09cc10384fb13e624cc08881bb04c201240da8191234203dc8eb88e10c16103c0bb825f0252033401981fd2072023405882cd0d9e1b4c51686db0dda1e1426680dd18de05548f98de284e7097c00a8033019a2d2c2a1858103fa023405886cf0daa28b436d87090f0a3cd4266854f18de086c0aa8e4b1dca0dfc2de84c104e5097e00a820700c6033401981cb09f623844f981bb081e24cc130811103fa02343698a2d0dda1e1406e8c6f1afd072e01980cd1696018c6b98905145a1e1401980cd16960df207cc02b0daa3d3410284c101f1038e0718512819b033412f8b410029046627d82e4819b072c01980630852046406687f31922097c00a857b00320e740908cb101fa0bb403380651c8e3b6c07d8c2d08da18ac0598ee30cd20a9c32b83690b5e2e4c51e8b7284bf00cc08c81cb002a097c27d827504fa14942d49091230509d60318d7b007201fc6ea425f8066072c0318274849f00e485d41cb823215ec1ce833d0029046600a801904be093c019811903962d0471141cb849e00cc00c825f023200544b385a903950afe900893e849f093c0988014849f0afc00c825f0066018c2148333052e0f9c648801501fa391c064812105da2e5c1278eda857f00cc031801904be09d621483331c0a241436786db1e6a086c36a87090dae1d5c02f8039203a05543f98015052e03f426087811c8e3b6c77182730166054c35b8c3906d246dc7a44273a4160d8c135818f02220c8a12fc0151fd2005410591bb04e600541058063006609d44c48e07120a1b3c36d8f35043616fc12f825c84eb00cc6db882f1af909ce00a820b237600542dd820b009213d412e82ff17ce05ac4f989b104e9085640b88ce80f716e461d84ed09ea05dc024821507ba09644f980f7215e09cc32f807b0bc21124227840c83c70f843c7419d80c633fa097c0631b3904661d68ee0819b10a4199401f825e133200ac39d002a0eb400f8119019a0c2414b8fe7009603f41768e33033a078c0e88b3f084a04841c580c901e602cc63682bf1d3619a432b8369101a08645a241e39fce314400c8039120a259c36785a90db63cd410d8e9b03c601fc74c4309803e046406680631fce366a066c0cd061224ec26080190d9e28b436d87851e6a31bc8c19157043616a48f381e31d390c263688c6f00c6367a066c30905da130407e8e31019a37b459f838b09ae30cc1fd40cd8072033474b430983860b0629781fd10061b3c04641c380c6366208ccc430032290c07e8e2b05da39e423681c31cf60b046f389d70192046436e8a2d011a18f40a28b931fc23de208cc5bf013e310c1ce8f3504360b0c08c42c18b7e017c04f8c4300320a5c1ce80d10072241480e86cf02aa1b6c79a821b0582083c16581188583054c7a48119102e0fbc40341c3852e0b040e1808c85db017c2418308858328b43c28c6f1cfd07467f38dee833b3f9c74940f98cb602dc062c2871225007e0fa80c501f23f9c00f412b859a313a00fc7710b52130401d808b0d9e1b6c2a7901f099a055479a821b00be0de4095876f0dae1af403a809f23ce06740f181d117ea336400f41d18ee216a48f384c102aa00ec0458a2d0f0a0de4367812b0ede1b5c35e807518de398c66f801f83263ed400f835d017603540a0419d8ee216a401d808b0d9e1b6c2a7901f099a055479a821b145a1e1436b86bd0e26017c14b8379058240040e88e6508da064c7da80bb033a0c9a0e8cc6f1cce064c7da846d03a240e2160c6db099a055402f837920023c1c1608e60856f09941b482ec83a30b3480c40c581f2074415b81f501890c6e2369222818b00ec04586cf0db63cd410d80c5203e153c8be8771098214e42bd84cd068e1b54384805f06f204ac3b786d70d7a16fc09491e7043a3ed418d83ef0b42140c1d38613080e10c43cb87930f361f7c36387470b6604541b5818e863702ec0c9853902aa00ec7228c8701aa05041e3845d08e211bc18d914e81ab0b3416f81ed0b3e) (ReplayFast.packedGroup 6 0x195c1b4814d0786032c0b881a50ae214943158627053607444038047024208ac88c41a58b72479c278856703a22d1411b82c282e3355c1b48657098e35445908b5105e2159c0b840cb8786006c69b8d5706d2195c26085b923ce006429c8233047a15b42b585a10b4606945b78adf0a4a143433b81530c4e112c06585e0829b006c6ab80210b72085435f814d1f8e354402b8974842b006c69b8d5706d214e4119823d034a0fbc15885a3029e0abc56e41a59aae0da432b84c71aa22dbc59182f10ad206945b441d793ae016418641d19a6e054c1408d08829b117c7f38d4306ee05342ef86dd1a12314c81241c99a6e42940a985cf225e3422086cd431d963b4401d810c837f13040ac90f6835b011c0908323033d06ae26b8c3682a3105c0a88778833f00ec38881ad081e28620bbc491237a1374271922908c611843ad416d82da34a40fc8e6a82db07d430741679eae1e8c8de412d88be2ffa086c657045d042e5ec8e12819b12cc22f89ef22b501ee025841d1081015613286cb021a042c369401d8c12149200dd08300360074094807a803b006c10585bb09ea454412e89f323de40ac4eb906e8037005400e80cd025a007400a82ed1ab216ec00d820f0e2a35145dd812900aa02ec36e8d5f1a1625c43b284c3082e3d5c0a8d037090104b600e801505da356402f801b177604a40cf80bb8b76095c4eb812100ca0b0c58f8237006709b48ed401d803a006c00a8033025a083c38a80bb0daa3d3438486d70d7a04a40318db11b2e372c0fa8193098604cc10d81e71f4a0b341df834508f6105c6bb41338b7614e41f7911f041e168440382470a2219ec1b1837120e6062c153911902aa4742096c015041e1c5405d86d51e9a1b5c3898063232604b2019c0150036083c38a801d01761b3c36d812900aa00ca05dd16521d239da02ac5bb0a720fbc88f846d041e133469c82ca8067017c1078715002a015401e803304d23a2a02ac01505da3b4a019c0330dba28b48b2403380be14e42dd820f002a133479a81550436091c13e836f244601543bc84d70f8a15c48648806803b006c1078715002a00740318db11b0e365c6e5803d07f243a423284c303ea064c36b914d0e26103c20b83871aee06b44eb8121008e09841ab401d8a7216ec00d820f0252017c0e4803b01121b3c36d876f099a3cd410d817702aa06bc1f785a1100e140c288867b074e10b4839824706e2446488b82a6803704a400a8033003a34ac05d85bb003502ee00a80bb019b018c67c40bb802a02446a282ed1ab216ec6af81f30cae0da405d86dd0dc225c43a987090ebe0c0c5cc8417059a05546078d0a8177133479a815501a9007601981290b7602ec00dc53907ee13cc1f08fb70726054c1cb801b003a404c187847122423f0a05dc015012202ec0198133019a365c0ff86cb0dae1b5435e87091e9a0542066c5bb045a05b406641518b7602440318d971b96130c32b8b9908fa05541df91f1019904ce00a809103f2005405d8033052e1b5c36a87131e9a04b60318d971b6237140eb803b182e0fe420783871aee064c0d680c90242011c50c40bb806600542dd8539017623d41fb84f307c202142a18fb703a2054c1cb86d500363d3480983cf04bd035610d80cc8177005404880330b7623d414b86cf0db6133479a8155043602ec066c3ef08da085440340bb802a0a5c36786db1e6a086c26683470ede1b5c35e871300be049c09485bb06f209bc01e8061019a3a2c66081931f6a08748be80bb09ae04340d581ad0e220ab42088eb8817702ec00a8cc1035e0554292851f1dfe189c28684c301aa47ca066c03d0631020e25e8a2480ab409470a4033802a02440198d1b1c5e07fc8b286d70d9e1b543ab877f0e123d3402a80631b0d015636d8015186216ec0bb84cd1e6a0fbc10d821d100e19bc72e84c306d2195c3af86b1031e0c0c18385f70eb900ce00a80910b76053c04183ef006634ac16881f3007e33e411688071abe0b8c1b48a3b154e08f4565403f80be0332019c5bb0a72020c1f7911f002a02440a7803f0252150c2bd88f502a204b41168eb5100e143433b82e3026613cc02a8032825b23d404885bb0a8615ec6cb808d00762aac36b86cf04361af40964151802a23d40584083829e00fc00a80910b7614e40418d2b1ab2064c23382d103e612dc144815b0dfe1bf437c86bd0dc21eac0f384cd0926086c67c866f07e6168a041c015012216ec29c85430af623d407e8273010608b41f9880705c604cc1f084f307ee01547fe839b0556102a099c015037e0a5a01fc015012200fc0318132807f00fc1f78151002a02442dd85430af623d40e886d70d9e1af436d8f2f1232059c116812d900e0b8c09641678e3e35da01fc1510b7600542bd803f02ce08b41f988070cde0b8c1118d591a1612dc19a4223802a02442a188f503a206fe36b86cf0d7a04b679782d123ca04b456a83470b6a1f6c54d872f037e088a14bd129011e00ec73b413386f234ac685813319f10746894808f074200ec01c81d084e7365c6e2803b224a0a220b3c015012209cc01fc01501220de402f803f00be00541bc88f502ce3a2c4048e1482cf059c40880031fb109ce67c88f519f237146bb846704e500fe6958d591a16119c01f427d879e111c2d142758986192c23e427385a22cca137d0251da5)))) (q (q (q (ReplayFast.packedGroup 6 0x18b45c3810d16360bbc0ad817f05aa0054544874d0892113c3ca8b7f085e2dda099d08309720ff43c186db0f0a25c44f58cff02662f5c0b180a7041e07845a6412d806e006c031812c8267489c69f412d8b5e0dd42d784b90266420c67f812d1a7d04ce00a820f210633fc6aa8b491a22305c0de879d078637d2041c71b010500de25c801b098e00dc33885af171207243418fd50f5e19f44e1919b05420a7c19b835f16c6175c2ea8b8716ba2c6c12982ef026623f421e851306d6057c0ad8b7f1706467430981c50d9904ce25c85af0ce22e241af8b1b0c82185c043801905fe04cc8188134826717542e48291027a47cc3de80c9041e09fc099403780c612e400d8037039600f475941cb9b6e456c0b180a0806f12e400d8037039636dc753812d81061e7c9134037803600dc01e820f07f20ecc0e88dc104d2314c09641d180d2275c096d0e90d9e1b5436d8709025a058c053818b04363fda096c12d1af900de6db8015041e3b3c0e88001006e41fc0888b9a83a308bc03586490b81072e25c90e90d9e1b543be87091e9a0bda0e4cb890f5e2daa0dec45f0bbd06b622f816681af035c3538695160d06ae2318274831b0f6413e417187de06320a6c041113d035602485cc804f07dc4bc401b803605340b8802709ea082c4f9816b0b722f9c02487c501aa280a0d2c5cb0baa199a0bbc2df06aa167a0b8c019193d055e33d8360820f041c21e414d829a10e42dc83eb0a72143c0de414d85fe009a095c4c3025504d60b1815b1b0504ce32f82d9066104ae2608b64821f00f48a7410d8e4e04345c586a916dd043635186a10d362db2085cb51166a0bcc59e40f186be0d6c2d140d795e61a3c57b40d58b7608ac4038353048d032e32b8b9906d205543ea83028107058c041406d8ec201b4315881c804f018c84d802681771c1438186f90db64442035c0891bea1b3a013c01b004e3a04841801b1b763f9c76480431a9e07d40358ee701161b547a680cb1dda130c7f3801b1d92328c64f85b90176083c0a88e0a8197006c6a7806b1dce3f9c764808b0daa3d3438486cf1e5e1b5c3ab86bd0122055c726846d1dda130c32b83690ebe2e640c78303060e103c20b815502220b341308e0b0f7a03c2035cfe700363b2404586d51e9a302402c8c1723a5009e841802680c30cec79340278036009c6ca801b1a523f9c73a803d188e00642dc8061041e3a2426090e91d661b3c36a877d0e123d340a882f71bd202ec74140619a523f9c73a803d0b7205b473591290dae1b3c36a8a2d0d7a1b6c7978f4d0f0a055c71680611bd2275c02c901d204a02940aa80d51d0501867f38e751d1248a43bc40278036009c67b81f51fce36bc8948a2d0f0a1b547a686d70e26064c2dc8061041e13040a881ab035a35d2030ccf703ea3f9c6d79129145a1e1436a8f4d0e121b5c3ab8da300c236f46e184c506d2062c0aa865724521ccc18191d91b0a0b346078d7480c333dc6d18fe71b5e01ac0fa91290daa3d343678f2f0dae1c4c0c982891b0a01840238121019233a40cf406199ee07d47f38daf22521b547a68c171ae900b60b18900804f00b4013820f0b72006c03080190b72479c05d803b011228b43c286d50e121b3c79786db041e3f9c260880b230604cc10d822b044e029c052907302aa002c19181f50076022436a8f4d0dae1af42a180cb02a2377409581e6819731ec63b8ed101ae37fa030c03b098e07d42608eb301121b3c79786db1fce2ac4405806113ae051402c82691c9d018636a8f4d0e121b3c3be806102a2384c17b8e0c80c31b547a687090d9e1df476582f71da1009e7f3801b1a86064c021801b0b7213047f38d43041e479c00c825700c2032c1f780bb1a1204340858133043608ac1138237014e0294839815502b201641918d19056211b42ee81d90396050427884e906260b6c2f08469086e112c257810f004d032e7f38d431aa2032c0eb8d088197117c0b184c106ee305c086879d0fce029a030c01b0b7213047f38d43041e479c00c80610176342420b810d021604cc10d80cb014e056468c410b8e0a1c244b887650f12042a065c019043608ac11380a720e6055419180ca821b1b7436d89710eca1e0c085c1ab1ead032e236814103b20b3426b872303cd01862608377098e3544558816308be2c3c0ba8135028a2cf46848c170f3a1b6c39f81e5014d00b6065801b02da00ec0458a2d0f0a1b547a687090d9e3cbc36d86d70efe1d5c38985b923ce006426087711016042c030802d043608ac1198227046e029c052907300b2275c0a98aa902fe2a12016c3ef0b72479c00c85390b42168c288867b102e41cc191802d1c6e11b409f82c302a500b629c83ef0b72168c33784c123ce150c00c8fe70af600b47688cb5197205dc1618e1280c300ec04586d50e1213043b8810b217e1b3c36d917d145a1e147a686d30ece1df47f384c702e204340d2838f081e0184558814f02a6032402381211676116a030c10d00c21304119823d029a2ca45ad8b6906d232e419d41a5870e48a452a8ef2829b135c2b4814c82e3025417b83fa829b130401d808b0da61d9c08691d9071e103c0a6804702420c8c509414d82a6384c32b8af48217429403e81530b9e044451f8a39031e114408586a9214a054c52240cb803605b42dc91e7003234dc26081c91aae) (ReplayFast.packedGroup 6 0xff43c289710e6e0a9c6df81a71b450a9e26083fd0f061b6c05c9175084104e6097813883330dc49094139802a04e40cc8dbf110a33da0ccc4c107fa1e0c36d81991212473a0ccc4fb0f1e0f1c1e184ad09820ff43c186db0f161f6400a8d530a52088480b858d0b1e0554281866f033212ba09cc4c107fa1e143928015050a33dc09c8d28850b0c2c3b84139844209cc8a48d52825f427409782850272018c7f380691ba63c1c52a840f12460f0c58583aa82733f9c03489d716ea0a1409782a716ea0a14097806302710a9e26091cf00760aca142c2ff025e0a147f38d66850b427417f84c1025e3f9c03180691ac233f415081630e064154499415f800a3f3a09cc5af055609cc74d412f80c642741428b75054e01a4499811105ee135c2608bfd03fa02343b889130dae1b3c36a85470d7a1b6c3848187031e04e40b1815f180204bc465833b229104e65fe8dcf19ba3a548be88cb067604e2142cb7511620a1217fc0b912bd0a9e260806912be02e44998d63033a04440b181870e0a1c0c3848971054e273a142c0630b5a460c3c287250e6e150c034895f017224cc14282f709ae08a48cf42f780d22ce2142c95f01720a146808f8f1a6506662208520824716c463787850e6e198208dc5bd07de0834335893f0292408c1e383c903322cc4091903d0236113458f80d70fdd0bc625d84c51ba10bbe011805920661772176cce30ed5024e0498ab885cb30147ca40ff8cb60a0c4894097809a02040a18f5f012e0f1c07f42e38c32171c2e886150a02147216fc0371ba100a6297802885b347046c542cb843614cc0fa81931f9e44a2163c0371ad50b162df80371a010b0e0b189d285832e840008aa4857f07dc0fd8076856300546d7426f945a1e1413742af8b62355a156c0151aa50aae6e985af1ba908e62a28d66805311940fd802880bb08e402e42a18db60a82153cc1904fd0a860b1874904fd0a7e294822103ee064c7c9800d1f550a6e8ad87830db608848c484e682130564084428f8a660a3a003c0070132456a14bc7cb0aad08e632985b1047109f6259905a80db31bc6ab402984fa3cf200bc3eb075216f42878017005201b2148cdc1003636fa069c46d01a505de21c8176851719c473f428983ee3f92140c3c720bd09fe22f8ac682ef0fac1d485bd0a1e0fac3b0806d004608ac0bb80290b3e0f648a3427d85a21cb213cc5b11da109d61c68ed084e700ec7b1907084df31bc768426d88be252a12fc27102920afa0c0c0bd008211940b38f571f4e0604377425d8cb60966270854904b21dac1df8cca84b343e42a4425788da292a129c94b0d9e3df202ac03900a908f6232910d21d108de00a8eca83cb12e40f2422d85ba30aa113c0151a51088e00a8ecc842b0ecc3dc916e83cb04b41fe41e1a13607120ecc669149a198a0ebc015213a355a0e8c0151aa9073e00a8d5683931b8c58a40ab885a3e8a02ec4b708be454c02e879d0a522b1a02ec16308be454c3ce87a70db61df4563870b204a45f405384930a5a062c02e90df069202aa099c4bb0ee23acc11c854d026500b608884bb0059071600a8cf68347426c6db410788b6041c22c41a182ea2922083c409020d05fe00a8d4282a3426c6b5413d802a3bda099c00717ad043e70880c91ca503c602f878081af168407888e480f701ec27781e2806f420c263812b006e035c0878ed31ab200f487486d70daa1d5c3848f4d02660fec32b875f229e105c22e8e15019207e40654133841e04d40998e14826b43a47a781508267083c0a2912d04f22ac2087c0d7098e04ac01b801b021e16bc09983fb15e2054c2d78af106d22dac3a581cf0f0a11744b88a3d11ba0b1c162840f08b504ce00d80370256131c06b810f0b5e04cc09a8af10b5e083c5a681451a1a308c5958d2d03461d2c4508f56826b00dc09584c701ae006c08785af206204ce6a389671c060514578410f9dba358c01e83ad01123bc436a8f4d02660fec46e8417021d04ce10781511c3e05148968ab103ea3a5206bc4c7025600dc00d813507f6053c1b48af115ba1ebc06b8af7058e0dcc1a78abd0b0a04cc77e4135803600dc263812b041e04d47698efd1ab20ddc145803d027a1ebc0d0817f15ee07245a941a1841e2d34578831d16c22cac61181a11d1504f600d8efd041e071409e81d10d46453a0e8c20f15ba2d0c0e4cc2304f107160bf8b6b0d1a453a0bfc6890afa25b209ac1330b5e04d48188d1d1466018c67d41358b5e391451980631b6504ce76e8d631cc20eb42328bff1de2043e5a48e1e815b10b428183ae806f420c0998037026a024408783770cae02b2087c4bd0036357422f8657021d04d626384bd006e006c1078135027a19c476b817f210635720bfc671097a2bc40bf845f17b62ffc72d81451c3104f60e48b8906c6466c1234135a10604cc01b801b026a04f403184bd06ee14cc0e28cf908be058c44a41c586ee00f40e285871b2e30143dd41cb8dba28b487441c584b2192405641bd82c6088480d80a6827b006c09a84bd1aba117c09e817f80c6372209ec1631bfa43a209ac4bd0ce21a246ae845f021d04ce01b801b08be3b5c33884bd00c636c40b182210f6104b63c587830fb21df42c8410d9e7e10ca01bc0370036131c0968063097204cc3388b8903921a0c7ea87af0cfa270c19b835f16c6)) (q (ReplayFast.packedGroup 6 0x35d427081ac820b02e453482eb0976018c1d9810522de085410e87630b623cbc8448d7e820b018c4c08d6e80ef01b4080805d00e602e4022918500c602841bb8077020a368c05a90a51ae904161bb916f04da1d8a03bc55f00ed028605c8045230a018c00382b080e7018c05c8045230a001c6d981c31b7a45bc1d987670f0e0ffc6e8405d820202e402e80a109761414039807c814301b4080805d017201148c2801503aa393c3b680590a09017603681010172011402e84bb00fa01e4039c11100b2219a02ec0a100ba0ddc05c8045230a04a400a8ef11d06329c2de90a5177e01e453f8e0d04560164125807306a20d340c681411c9d028605c80450b5a02845d0805900f1028605c8045230a0054741807900b20a2202ec063017201148c280070142058c00a8e7518ee31ec0fb805d1d3e083417581a0814302e40229185014104060828063024a0404091812d02cd052e0cc824c825b12ec1bb814a82470b0c09185b102a2048c2d881ce8247058c25d8ba122b601643c6902b0e164152080c125020a018c0918cf102ce138425d8100824704140b6812d09c205cc84d81231ad505ce082816d025a138400a81231aad05b6161812482cf07840ce40ad8b1602b424a412d844e426c698412580da04140318cfb002a3544034909b1ac616b44eb8d0d044213048c184170f0a1e0c4b8876502da12042aa8f56823b0ff4110812c820b01b40038d47000e12ec0318cf500c2058c84d89bf1a9503e6109825e816b080420b825c8143001c11b4081817201c6630820901a901b6031812900da020402280b901421fa410483c3078e01f42828277023a0494011802500ce0bac0d9817300e2091408280b513c90286050806d017201140948063000e461403e90a5022201e418b8a7f177e016426080f909c22c341d9817d04f2087c6ba8d8508ca059a10fc0590eda087a13cc4e105d611b40b78df302823d5c166876b057e186a10fc059017204a471b820d033224ac122417d89c2018c32d82010722096436e87050f0a105c6ba9183014a05f40c740f98172018c07c841713020ecc6ca876d1c5a0bac236816f00ee050417c835505ba30ac3f883fc843b1cac3b3878700c60ffc6c74181882e060207cc0151bd1028603680b900c6001c0508209163209dc17580f91b72360c6d7836708ca0de485040f9800e03e400a827881f3001c51980151c81028603680b9008a04a40318007230a005473a8c7d1b5e2efc03c8a7f00b21db472082eb08da05bc07c814104020d541a687f1071101b60948063000e0f9c00a821d043e427467b8bb30982028413f8d0913ae107c090802300b22e5c3b68d19185a0a5469b81d10cb601b429485ad22ae0e1c14b427fa13a005420b827f0f0a25c484a8d5680db42742608015016e3d343c4806c8143005484e8bb300c633dc09489810fa62f1c68487851a32107c09080c90e6e30b45cb8d37052a196c0e880a123f5087e10e801500c6427467b8d2909c2087c69b827f0f0a1e0c4fd87650db634647ab8d0913ae0514177427fa13a0054036421fa13a005410082af0711087684e806083cf01645b8417fa13a07420b6c6db1eaa471a07cc007002a3a7a030c17f000f001c00d806300c203e400a91fe81f303e40b6417ba13a3a4a0b6c007026205b40308007003600546568ca9098215ec1c28e850076022485f8eb30dae1b3c36a86bd0db63cbc3848f4d22fa202c728817b05d20c2c0c983b507161dcc3bb87751c1e1b0c3f185b30356087c0c7818b022a05843a382d5043a079a10fc1ab0d460d9423e82d523bd05ee003801b02da00540308e850076022436b87570e26130475990bf0af602cc0ff8385076a1dd43f182c90b660adc70740f9a136001a030c0072136018c030816d002a07f43b885b11b8501860308131000d0186003909b02da005403082e9000e006c1c2830b09821dc404685b10dae1b3c51686bd0db63cbc3c2880b0fa60ed43b986c31d1239540c99149071640e410f8e1305aa467431b8ac480c3001c84d8007026205b400a80070036018444d80f902d9018600d82848017029c0c5800b00c105b6003909b000e006c0b68139055a001c84d800702da04e409880151a5201d4003801702da04e400a852f03ee05ea133ca33002a34620b6c007026201d4003801b02da02e47ad80c322aa1f5c2298423083a069e02585bd084201f427591e700ce019409290730bc2293c58f8f1d0cf20b741259159174d05b6003801b02da426c156416d80ea001c00b801502da14bc0bdc38d1aad04ce0998cf6827b04f4128400780c6001a09ecfd702f504e605c8a66826704cc69b40079fce001a099c2511a5104be03d89530cbe0af2050c01503f6160469b4007800e130409780151b823bd40508d5501723d6c10680511d61028600a84c1025e0284778813314aa103c25688e11d0e135c10190c712261b3c2a3827e814304bc00a80f91d6202842d88ef88143005426083fd146645740508e5304ce3842003c12f0272005400381a70b5a04f2003c015054e3bbc6df8d5305421b3c3c1800701110a9e2d682a7002a36f40998cf6854f13048ab8783002a0a842c08d50827b02e47ad820d016631cc74280c3046a383a09cc1390b5a16bc097813c82bf02340af87fa827304bc09c81a781723d6c10684c1002a) (ReplayFast.packedGroup 6 0x224117816300d609a436786d50c920f0c1e8805b0db61c242b780a70316135c19d88ca80bb002c841802d003216a400d8007058e002c841802d003605fa016c05d04e600b41bb8061003216bc04c8e9680c30174139806080e710ec0b480c680c300642d780151c4100b6016805d8016420c00c85af00ba0ddc03080991ac901860059083003216bc0eb405d8016420c00c85af000e3532016c0190b5e09cc0038e7e80330064816802d0016420c00d800703a242742df82c6805b00b4139800b2106001c02e909d0b7e00dc26083fd0f060a846b2405d8032002c8418015013e099c8c185bf0f0a1e2c3c187250eca1f6436d82a11aa211b409985330442405c2c681550a06488c28f90d91a1100b600c902d0016420c113909d053634b200cc00b2106005400d80070032352c7678e7d213a3b7425d8742803300b41398015000e39d4034909d1cf212ec0b1915b05160062016c00b2106001c6a684c500c201a484e8d4702c619c43a580198f161e0c3ec877d0e6202b2005c02d00c6002c03b8429003236fc84d832f2062375200cc00b0106006484d909d1692388c70e822100ba389200cc083005a018c03b8429007a021c039800b0032001c6578e0f024232c41918059172e0f9c134901d1dde056420f8e51052a3bd48188ef6810701dc0398083012a426c84e80e4812b01dc4828a2d0f0a1b547a68709005a018c214803d00e6002c2608779239e135c1418ef70cae1a8c059818f040e04444f9902a810712ec0b1878103ce240203bc073005a018c005807719fa02e46308209163236fc26083b3214a09dc146814705b101de039800b002a01dc05080b9214a2c647074077801601cc00a802d082e06fc03b80b918c2020458c81471ca101ce03980630016020c04a80bf169235ea05fc0830016426c5a48e2304e637ba04ac073120a1b547a68083213a00b484d8c1701c9020e041802d00c6005401e800b1b7e025470789d700b209a480e8eef02aa056418d8e50812b00b40318015001636fc4828a2d0f0a1b547a687090dae1af46568ca91d0a020c174803d09821de45ff81bf239e0a0c27184dd077e118423185c51dee1d3c351818b02c20c2c16a9186810700b40318015001643a45168785010636fc84e909b1b9a0aac8ad4083805a002c05980bf0106426c5a48e2320623892041c02d213a426c87486cf0db645f436a87090dae1c4c01e800b019a07fc13280e50976020c0b1878119ca339c04a40e5805a002c78390311e110336016800b02f6020c74d4095814e02540c540bf805a002c05990e90daa1c2436786db0dae1d5c00a8e8503fe02fc707812113ae0c8c02c8c0920523bbc728846d01963bda05fc00b005a02cc8748a2d0f0a1b547a680150ef248a477b4095867644aa039c02d00c6002c04a80cd19fa01cc02280b905d613046c581d3017d033604a800b002a033407f8045017229a407240ff8142033600a8095005a002c066804501720bac0df91851ca1033600582ad213a358425d800b00d21d846b3909d1ac208e408e8d68812b02540058015019a011405c90a501cb461470740cd812a028600582ad1692343a04ac00b016600b40318095065a33f402280b901420ecc05fd1851b7d0286132802d082e0d0c08f4095805a105c068800b016613040df8077008a02e42e79185002a002c742807d04ca29b42268a6a80ef00b41bb800b00320ab468f909d02ee35846b38099019901ce67e8d7b00df02e4534405d8b5e0792016c007001600b46a48333002a3b34034909d1db612ec0b1805d1cf640ac5a481111202381202ec00b000e0054766806f00ba3b8a037c00700160054766909d1db612ec003800b005a1d0c6a4405d800e426c52b402d8016001c02280b9230a088a005c05d005a00f4031800b00de426c84e80e505e23aca037c03d1efa1b5c3408015143a370a036d0311b8500b6005805d00ee018c84e80071b662d246b984bb00723acc2d681a28017002c0398069196201cc84d800b00d20174016902b022200f484e888b1efa28b43c28c6f00da058c25d89011c4d01b64458f0a805b002c039805d213616040348007213a2d2476e902b005a381a005c07300ba027c036909b00de2f4c10190c709c22ff436786d5145a1b6c384878522fa31bc84e80bf1e1633ac0b1800b181101be039805d00da426c84e81fd225228b43c28c6f1d3a01bc8ab406d80e6017400380a1012a426c03690c7145a1e1463780ff22ae3b9207fc00709763b7a036c015000e39e403684bb0b5a0b02050d09d00e5025602e8087000e0bea039c0730252017403b803d03fa03fc2de91e70a5e1fec10d8095241606641b7902b1d8a41ca04ad129145a1e1463786d51e9a028404a40ff802a44a4516878518de222c77c40a1898203fa03bc05d002a001c29781fd04e901ce02e8015061601cc8948a2d0f0a31bc74491290da61d9c2a484e10dae1a0436c852f08ea1bca039c05d002a001c73a826f218d01b60038e75213639f202ec101008a01b403180b9230a0174039820900ee028404082eb14d205d4263807d1e861a1408281110366135c2428d74820b12ec1d98d411ada056c58b407780c602e40229185000e36cc6de83b3098207546c491c1214a35e2039c05d00da018c08080b9008a461403980a1097601dc53481051b2a))) (q (q (ReplayFast.packedGroup 6 0x265405282cd102e086c2cf84c7020e145c0da849d03e20984075830508aa196c21681e10062079204ec27d2039025e2078a5a8053006c014403f86f20aaa014c0d70042020c04b8029013a059c06981dd007e10e40df40d380de008204ec0c707de070c0a190ab08da05a482f809d0122034c100865b0792068c33484c306d22b7c55c8af5047e08c449785a2813b03240a18877031e0272014c0d70042020c04b8877031e070c08d80290986068a04bc0210386027c05c8a69012e0abc04840d78036035a0d7c12100a6275c12a91188297048402391190c5618a4268413b85a2009a06bc14b027502762de804d041a43bc04e8b1f01ad04ee09d8129035e10e41bb824501ca017c15641af804203242de841f00fe0f9c0238121003b0a542138627003a03ca0abc3771f1904ee00d814b027505260488149098e2a420a5c339004104ee0e8845f048a0ddc055cf9b0117058c36e87ab099a417405580e48043006c0104079816a02fa00fc0bd02b2007a010d09b004206fc03c819d010600e402f89050f02407c80e86cf035a04ec0b340798386063c43b80b9008a16f4125807902960202010c0212136055c080805f007a021c13c84a901160a1c80e818d0d9e04ee0aa86db215a04ea0abc0212136021c1f3803d02ae079420b805f0b7a0a6c52a8779203a078426b81550526147c2cc813a82af241436a8f4d02ae105c84a80cc82af241436786db099a055479a821b00be1e0436a8f4d010e089409d82a7082e425209dc12907de11b4011815304ae04ec40b832b0645008e23685bd035e09ac011802f064622f483982d706de055a112c417039f42540e7418189c206020e0c46502b20892010c02104ee0a0c0e981e7082e099c05c8045025216f403e8bbf022208ac124820d0122075c13281c10ebd0a0e05c8045049704a42de807900fa0b8c5df822b049609241a9819922b244dc048865b05060fbc53a83d906550a0e263812b150109de122817d014213847ab87691e9a105c067d09504290086094909b004202e43d9820907860f2406741799eae1da47a684170302425408f40cf8b7a141413b911f02950086122817d07ce14bc15981d10a5e105c03f804902520ddc2de84ed042a194c2618021212a410414180570f42117410e87671eae135c29281790c4e112c22280cf0bc10ace85e80e482f30fbc2de851f0a4a1444315862703be08ac33d81790b450ac60bf8091016a0262157c3bb02cd035e1e480d681eb0f8407a42ad843a0aae297827e8163059c05881be854f047c06681a3172a0852150c4cd0239036e136816d0132024406d812c8297081c0a5409382aa0564911821c8053024432d802903f6059c23680d30286032418f90130125034e1f780d2850f040480f815a84d704ec0a0826b064902de6198287016d09f60ac827c8537079480f8132853309cc0f342978e3a0242148c155051b0b3412b428b8f460e3a144c14701210a161758090850705642e1907884ff3aac36e902881af06bc06b40cf88de033a0b8c1af02e108d605c8234829b105c0a6418585320612053c5330442064c51880a684fb058c09140e189ae04f2003c00701c109e600385e883bb001c0ee40e9800e03a213ac00711e909be0038cc684db001c7804267800e3322048c0070121097e0038bb484bb001c6ae424d800e2ee2122c0071ab508e60038cc0846f001c65e422f800e3282113c00717e1088e0038cc2843f001c64e421d800e346a10ac0071abd084e0038cce83ff001c5f941e7800e3a320f2c0071dd107860038efa83af001c78141d3800e385a0e8c0071ab1073e0038efe838b001c64041c3800e3b520dfc0071d9106b60038ed28347001c76c41a1800e36c20cec0071c01063e0038c82831b001c70a417f800e38620bec0071a1505ee0038e1a82ef001c60a4173800e3b5a0b6c0071df905ae0038f0482cf001c721415b800e377a0a8c0071b0d04ce0038e58825b001c72d4125800e38ba091c0071cad047e0038e5c823b001c726410f800e3baa082c0071dcd04060038e0a81ff001c74040e5800e353a066c0071dd9031e0038e76817f001c74540b3800e3a42056c0071bd502860038d2a8133001c7474095800e312a041c0071a8901fe0038bba80ef001c6bb406d800e3722035c0071b2d01860038bee80bb001c5f64019800e33e200ac0071b8d002e6e5800780c6017400a80190016006c2a180071b6e00f41d6808905221b5484e8f4d1b9e305c5a48d7c802b018c00a805d1b5a018200ac0190016001c2df82df213a01740308015003201b2030c05d0032002c0038db90b5e01fc4b38771007635cc0fc8d93225a368202ec00b21060174031909d00c10176031805c80c3002c00c8007058901760e280198032002c10584f50b7e1f143aa819b001613d44f9816b0092006c739402d89ae478a00cc02d003216a4005801b0a86001c02e806100d600dc2d987dd0f2a3c2c87486cf0db645f43be801502c6295413e8411086501ae02e806121d21b3c79786db10161b5438486d70eae00b400c85a9002a002c00d909d1d0e394c2368ef900d6384408789d705de051475881ff019501ae8748a2d0f0a1b547a684c1002a002c00d81350ef2083c9148eb080c30174260800b003600b437480190b5200540038c971d9e39f484e803b1dba) (ReplayFast.packedGroup 6 0x1b540b687570e1211b4065816a800300040188273018e43a46d686cf017e1b6c84e908f01fd00c601880012076160414c40318002005c13980ac800300c400b8069213a2d24815818d022206f4000907e806300c414780170202047409082210a6630b413a815e8063005c0188581211e074c36e8fe9145a43a40ce403182420a3c1108533211e057c36e81f103f228b404890e904e230b449f82e702cd00b611081c9037100a604b80f28047105c7ab894301b9005e0018023002e05cc48286d51e9a105c3bc84d702d61d7c2619095012212041368649041e29e2011c02d052e00b40f48031005a241436786db0052083c1108e6d014a016400487eb004602fa018c02d005245b4018820f120a1b3c36d8221211e029407f8009004500c614b802d802e088412781bf213a06b41de8e6c8053005c016888b0051005e00b8fe90066017c018801700962104207916d01fe427452a80be806700c401c80891ff21b3a018c0170006073410981e31fd2012c03d84d701322104207810914aa0154096816d012203d44a9907d05b604bc08784a306f2017c19f8140802f005c014c9050d9e1b6c001826d044239b479a802903c1005e2c08003021204b400189050d9e00e400b816d04d2117c006894a802f000c48286d51e9a1b3c36d86d70d7a00e484e810f06f2017c266815503fa005c04c84ad081e42540b5402d8b02070a012cc1102d5007600e8172804743a436986ed0072105c3bc802d01bd005e0c9894b0d6a0aec8754007804a0242001c023002e001c00d8003026603f4014d09d03c9000e003801700464274014811d019a119426186531442453c3ce80031e5e429a014c017004624ec07e801d0dae1b543408f4d023e194c5109095077e103c47084d70aba080c09881248047001c0118091002e021c00d909d00520794102808d0dae1b543ab8709019a098c1488b988053007402580070046024400b80870036009413782230cd2075c1b48657004200a40aa815d01a21094064812104ae03cc166826103b60c045928a870ea20ae436d81171e6a039c3784025810e081432d808d0e721b5c36a81550eae3d3412b82cd0606060c05b4023802e001c00e801b213a0e2c01281d300460792012c01d071642740128101120a07f436a8f4d019a130c32980c52129009600e838b0036009413c817b011a130c32986d512263d3426b8102804b0074011c07500be00e4482901d0d9e055436d8f350436008a00bc025002e084400e4017804a007403a8031002e0392018c05f06f2006c1568244804b006c00e80070096427401280d1084a0324090838b018623840798091048a093412f80e504c2182432d805f042a07641b4802102aa05840ae8c0f059a076c1808a87164a1d4415c86db022e029444e86f0804b007403a8007004a0f8c09c8963006202440bb82350129009600d8245000e007403a807f00620854329909d01ca0094014403180960214149839500ae13f2014c153012219a4010836902aa2b7c12b85dd069a26ec191402587924274072807f0036091400e807507de04c42de80a10182086c01185a30b4205bc33b849f0a22143483982a4800f00a400d81e1004a00740038031024603f45a481048063109447084d7071602440958c328053001c01280290062006c09980fd00660792018c01d02c603441c284b714aa00cc02986cf0e061e74044818703163cdc00082b50cb200c2029c6db10220a82014c01d000e00941c5809113ae016481286730db9001e84d8025000e063448286cf0db6041479a821b00be45f436a8f4d0ede1b5c00d81e1003a00a420781ce80530de434080390036078411b8239009623841ca84d707860f2447681fd04a614bc2d4846108c615742d086590a060e9c1bd8f40800f006c019800703a603c40f24007800e00a2019c01d00962954207839507862c2c7d1402994aa12dc22f8163020208bc10f8039120a1e0420c8413229e1b3c006805b0c9a1df4791905d0a560432003c163010e006c02f87390f02001a012c01d004a030c01281d10052087406884b708be058c00e8385102202ec610808b0f3a062c37c90791e6e0ad43c885ef001200c614e88f88053006c122801d071602448a989710115009684d8025003a4554211841d0fae0f8c025801b04f6114c05c81a701350096072837903a2117c00d80ab0489008617a84cc803b426c2de801b006200a4010801d0386031c0df8203218e017c05886d70d9e1b5406487570db61c2481284cd035a055423692230346032c048401d805200840438031004a107c094804702420c8c171803307ce014c00e814e80a74034076904f09a100ce4eb806505c604840cc805300662c7a029c9d700ca019c17181210646011c0b880f3084e06145e084d0804b00a401e80310252021c0108047024220cc4eb82e3004a01640298091013a43a436786db014a086c0958669098e052c083904f101a0864085822d048d014e02c81210646011c094819903960294051821b02aa09f4123814501da0c4441e4031806204a401091e7083e0fbc2768121214a0c8c5cb85e1135a19dc2d1822b046606ba018c029004200c40e181ad037e058c0fe87388063479c08c8091007a13b40298129024232c44198323004a01645cb809d1fea43a480e86d70d9e05543ab86db23e6)) (q (ReplayFast.packedGroup 6 0x135c270812504121a12008c37706f242740df400f8012120c00283390006056c00780128013001419c801102b6063413e80032106114c0e9819d0a52055c3718701214e002411080a88023001413e8339000608842998453002243ec37e86e1015200340e0401182460b940b3400586720bac04880050006420c05c8011031a074c22f816314fa040414f8b190159004684182eb01220014001801103c20b940e1896303ce03843eb401181720ce41758091000a00740388003002e0044063845f02c60a7a00ec00312c61f5c02884d7096e04f405f4017835a01e40c64011816a02fc22f83770a520042007c017001a003c00bc4650a5209fc0d880090e02429a009c0230319004683b90fc801f00441544005800a000e001800f003e09b2007c003002e04b4000825d05d614bc001800f02da117c0489153158e1e72007c0030042026400b812d00020974011801d002605fc0fb800f028e17b40b98417041a2ab2010c0210006005c096800104ba3ebc0a380808043000c00080b904b9005e001800104ba005c010821704d900860018021000600940b68023213a043c02f803e804b000c00b800104ba00941f2826d091a3efc207915301f20242012c003002e00043d9825c802f000c0128017003a05b4093800104ba027c0ba84b70292000c17480da804b000c00fc0012106097200bc00302fe007c0b68165002e05cc87b84b502d5005e001800104ba005c001802182fe02f400f816d10fa3cbc3ce8024803f000c0bf8465213a007c087401d800e0084061801c8043000c04c8023000e14bc015812d004201bc048402b8046000c04c81f70326010c270800708da004c82f89f7059a098438790ea8027008c001809903ee064c2368007081e004c212905f02e60b3417685488027103c0118003013207dc2978543000e05fc00781470bda05cc12c84e10f9a19242d4820d0bb6448a007c00302fe026404882b10cb6071c52f801c800b001c11080050dba31c405240058442008c29480070e4a00148a4846d009a42ac82f80c9028605bc12d82cd03de07ac0c881fb0056024487791e9012a3de2002c0070046088439291490a5211b400280ad009e003c0f881fb0122051c00984d7036a03dc0c891a7027d004e39b822902f5003e01180050e6e48340bd4005800e008c39b82210e4a452401686eb0a5200c4048865b08ee07ec2ae85ab214607ac76084d7000a003c0098191032a065c16982cf1f361184059804104c200ca020c0df01b2105c20c8113022a07142394033809e06da018c2eb000d00b629487d709ae00b42ae865b0bda0242016c1f103f60a242cd4023804642740f2802d006204ca016c003005a09b2018c023213a0794001826d000e423c36e8725006207540f3403184a20a12011d083000d00860c981f305a2458c8b340078042000484e80e500be001c041800304ba3f9c1228221014a1b744b880ce8043000400380830096103c001825d1082091447084d700421b7439b82290429001e00386dd0041001e00080310142001c0208417000609744b887370dd61be43b2814d071e087426b8085213a008c088902b13e6082c0f88245241a0852011c049082e01041c784d701ba2364011826103363d0c0dd80e3204100c60008007082e010401086dd0eca0e3c26b8549048a25c4392800304ba3e3c00081f10b7e15c432490930429008600080310002000c847825c800f00040be800304ba015400380330042087448c80308067000401982452076020c001825d0dba0ddc000802105460872010c00108da427c1a2809301420b340534007800205f410a84c30122195c01086dd12e21c9423e8465043a032404280010122015c01982450006001c12e402180020854048865702fa130c02c87510f3a11f4232821d0192000410a865706d2015484e8121008e0394079826106020b346078155004101667aa8f2f012200040be805700660914001805904b9015602b8001042a00cc122800304ba103c02a80910ebe1e943ce86bd0db63cbc02cc80b043a02140648007800e000c84e80470b7e147c2b881a501c50156000800304ba427407280590002015202cc07f035211b406481451fc22e4c7bc89d680af000410a803109ae000401982452076020c20f807f000606a41ce84f50d2202840218057010a0324526809100b2103c2748121008e03cc071904f0b7e148a02cc28b0ebd015e000800304ba015610e802d88ca05640164033800200cc84e80e501061094001825d095a174c05040338066000484e80e5008e119410e807308ba000c12e852900fe06a44eb806700a6024432d805502de303c110908f03f60b348e540558122275c03390a5008e150c03f81a903be18ac07d82430482085433481af06d202841008b4480a703240a290ef05c100ce0008377000609740d886e3213a423c0724031a13a039200bcfdd04d9001e000820b04a20282000c017000600040bf8b49002e000c000817f021e00c40b9903b04da03f40fe8739025a058c1c5800702d900c60018001021e017c00b817f0242011c043809f007a00c404c80e90326407c6049129025a05b436b86cf0daa032423687130db63d34266815507f2067c911838701221d7c0b54031807a000c000810f00be005c0bf8121203e04b40648c2d012243a413481f90dae) (ReplayFast.packedGroup 5 0x318001000a00547f38001000600640d083f9000a00542df800700d600241c3800b001a01dc0078091041e130c09a400f8d961b547a6875e801b000400280150b7e002426b800b006e000c00c81a107f214943158387000e01ac01e801b00da07fc03080470242275c88c806700ca41c4261823d03ea064c36b81510d7a11b40b78ebb00a60a32004c001000600640d08005002a16fc003806b003601b40ff8061001201dc023812113ae2d24191806701f600a4827820f03320b2c12340098002000c00c81a123b20004003806b000607d400c40078002001400a820b0092006c2df84f51fa21d544f98399033639ca002c00d0002001436b8003011a0062002c001000a01ac3ab800d0012135c00389f32086081c1308091242a002a003c001002600140358007001a002426b8003003201dc7bf86d51e9a1b4c37680390d7a14bc007802f032207b41668011204e03740a882610376081c04882f308fe054c62f40138002003400484d70006006420780ef11c20682008c001000a2dc4035400f800200140358007001a002426b8003003201dc7bf86d30dda1b3c79780390eae1af40248755036e081c1308091001e00d40428151017a0b4405782fd01b1003e00080030032001c03b800d1efe1b4c376800909ae00e4002806b0092413446c400d8002000c0fe801880130004340852f0011001e0008681000a01ac2978003003207f400380911806135c004c55d0ca6002a003c0010d02000c00c800500d607f43ab852f0cb6157426b800b242a09848218cb0800b001c35e8004800f000400180190dae431a002c0010e261a04001801900120684270803b0406001c00280908013000400180190076080c04786d70daa1a047a680070122196c005875f1442103c1df91f511c1001e00082e900060064101803b011e1b547a686d70d7a1a04113805d0a5e064c85190eb0682002c3298367144206ac84a855d05aa11842f984db20a100162978193026d000e000800300d6420c00a8005012202e400380770012000432d813b004e054416682811ebd002600084d709c21f5c0d040078002000c0359083002a001404880010cb602d40d0823b0fad0016000800300d6420c00a80b914d204e41758077034206040a84003800202e40228c7318c208240d086851e8601f406a84d7036604445348261031201da000c001000a001c0e8845f000600247fd8001000a001c0e88163202e000a004c001000a0ddc041837901ca003400381d120fe04445cf4005800a0ce40078009000602e422980230a5200440e0816702f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30836 : (runProg 6 (evenMask 217) (s30836,get4 s30836 0) p30836).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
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
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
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
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6687 := (m.poolC false [46, 63] [58] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h14 h16 h21 h24 h38 h39 h46 h52 h68 h80 h85 h88 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u84 := (R u116 (R u88 (R u68 Z1034 68) 88) 116)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u68 Z1864 68) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s30836 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3864,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1113,Z4680,Z1113,Z1113⟩,⟨(R u57 Z2067 57),Z6163,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2977 121),(R Z7249 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4162 u14 14),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1358,(R Z4887 u8 8),Z1358,Z1358⟩,⟨(R u46 (R (R Z2355 u14 14) u38 38) 46),(R Z6539 u104 104),(R u46 (R (R Z2355 u14 14) u38 38) 46),(R u46 (R (R Z2355 u14 14) u38 38) 46)⟩,⟨(R Z3260 u128 128),(R Z7531 u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u91 Z541 91),Z4358,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1523 u14 14),(R Z5188 u14 14),(R Z1523 u14 14),(R Z1523 u14 14)⟩,⟨Z2592,(R Z6900 u128 128),Z2592,Z2592⟩,⟨Z3449,(R Z7815 u104 104),Z3449,Z3449⟩⟩,⟨⟨(R u16 Z784 16),Z4530,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5842,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2811,Z7057,Z2811,Z2811⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3984 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 Z1164 21),Z4718,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2152,Z6226,Z2152,Z2152⟩,⟨(R Z3074 u52 52),(R Z7286 u128 128),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z317,Z4206,Z317,Z317⟩,⟨(R u91 Z1388 91),(R (R Z5086 u14 14) u84 84),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2427,(R Z6571 u104 104),Z2427,Z2427⟩,⟨Z3278,(R Z7689 u104 104),Z3278,Z3278⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z4400,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨Z1540,(R Z5320 u84 84),Z1540,Z1540⟩,⟨(R u116 (R (R Z2697 u84 84) u100 100) 116),Z6930,(R u116 (R (R Z2697 u84 84) u100 100) 116),(R u116 (R (R Z2697 u84 84) u100 100) 116)⟩,Z3515⟩,⟨⟨Z894,(R Z4568 u100 100),Z894,Z894⟩,⟨(R Z1786 u39 39),Z6038,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2855,Z7118,Z2855,Z2855⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4034 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1243 88),(R (R Z4762 u8 8) u14 14),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u108 Z2252 108),Z6362,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z3143 121),Z7353,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z4274 u84 84) u100 100),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1423 91),(R Z5112 u14 14),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u46 (R u16 Z2450 16) 46),(R Z6611 u104 104),(R u46 (R u16 Z2450 16) 46),(R u46 (R u16 Z2450 16) 46)⟩,⟨Z3331,(R Z7726 u128 128),Z3331,Z3331⟩⟩,⟨⟨Z670,Z4448,Z670,Z670⟩,⟨(R u27 Z1564 27),(R Z5454 u100 100),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u101 Z2740 101),(R Z6991 u128 128),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3575⟩,⟨⟨(R u27 Z945 27),Z4604,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),Z6090,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,⟨(R u57 Z2918 57),Z7143,(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3786⟩⟩,⟨⟨⟨(R Z113 u4 4),(R Z4122 u14 14),(R Z113 u4 4),(R Z113 u4 4)⟩,⟨Z1307,(R Z4806 u8 8),Z1307,Z1307⟩,⟨(R u46 (R u37 Z2281 37) 46),(R Z6502 u104 104),(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨Z3202,Z7390,Z3202,Z3202⟩⟩,⟨⟨(R Z485 u14 14),(R Z4310 u84 84),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R Z1495 u85 85),(R (R Z5155 u14 14) u100 100),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2560,(R Z6688 u128 128),Z2560,Z2560⟩,⟨Z3386,Z7766,Z3386,Z3386⟩⟩,⟨⟨(R u16 Z732 16),Z4492,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1603,Z5634,Z1603,Z1603⟩,⟨Z2784,Z7028,Z2784,Z2784⟩,Z3620⟩,⟨⟨(R u21 Z1046 21),Z4650,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u101 Z1937 101),Z6130,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2945 121),Z7186,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3874,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1133 88),Z4688,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u121 Z2093 121),Z6178,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2981 121),(R Z7256 u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R Z4170 u14 14),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38)⟩,⟨(R u27 Z1368 27),Z5038,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2392,Z6552,Z2392,Z2392⟩,⟨Z3266,(R Z7538 u128 128),Z3266,Z3266⟩⟩,⟨⟨(R u91 Z555 91),Z4366,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1527,(R Z5192 u14 14),Z1527,Z1527⟩,⟨(R Z2618 u52 52),Z6908,(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3472,(R Z7847 u128 128),Z3472,Z3472⟩⟩,⟨⟨(R u16 (R Z800 u14 14) 16),Z4538,(R u16 (R Z800 u14 14) 16),(R u16 (R Z800 u14 14) 16)⟩,⟨(R Z1733 u38 38),Z5849,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2824,Z7063,Z2824,Z2824⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3996 u8 8),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1182 88),Z4726,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2163,Z6254,Z2163,Z2163⟩,⟨(R u108 Z3094 108),Z7309,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z4220,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z1394,(R Z5091 u14 14),Z1394,Z1394⟩,⟨Z2431,Z6589,Z2431,Z2431⟩,⟨Z3282,(R Z7696 u128 128),Z3282,Z3282⟩⟩,⟨⟨Z634,Z4408,Z634,Z634⟩,⟨Z1544,(R Z5397 u84 84),Z1544,Z1544⟩,⟨(R u37 Z2703 37),Z6950,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3522⟩,⟨⟨Z904,(R Z4578 u100 100),Z904,Z904⟩,⟨(R Z1812 u100 100),Z6061,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2859,Z7125,Z2859,Z2859⟩,Z3750⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4044 u8 8),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u88 (R Z1250 u84 84) 88),(R Z4769 u8 8),(R u88 (R Z1250 u84 84) 88),(R u88 (R Z1250 u84 84) 88)⟩,⟨(R u108 Z2259 108),(R Z6370 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3158,Z7360,Z3158,Z3158⟩⟩,⟨⟨(R u65 Z437 65),(R Z4282 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1430 91),(R Z5125 u14 14),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2488,(R Z6620 u104 104),Z2488,Z2488⟩,⟨Z3341,(R Z7733 u104 104),Z3341,Z3341⟩⟩,⟨⟨Z714,Z4460,Z714,Z714⟩,⟨(R u27 Z1571 27),(R Z5471 u100 100),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2758,Z6998,Z2758,Z2758⟩,Z3589⟩,⟨⟨(R u91 Z977 91),Z4612,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1892 101),Z6095,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2931 121),(R Z7150 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3810⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4128 u14 14) u84 84),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1330,(R (R Z4828 u8 8) u100 100),Z1330,Z1330⟩,⟨(R u101 Z2313 101),Z6522,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R (R Z3208 u110 110) u128 128),Z7512,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨Z501,Z4320,Z501,Z501⟩,⟨Z1500,(R Z5162 u14 14),Z1500,Z1500⟩,⟨(R u116 Z2568 116),(R Z6709 u128 128),(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3412,(R Z7773 u104 104),Z3412,Z3412⟩⟩,⟨⟨Z763,Z4504,Z763,Z763⟩,⟨(R u16 Z1622 16),Z5732,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2797,(R Z7035 u128 128),Z2797,Z2797⟩,Z3637⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z4658,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1995 101),Z6134,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2949 57),Z7206,(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3881,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u88 Z1137 88),Z4696,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u46 Z2122 46),Z6198,(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7263,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z287,(R Z4182 u14 14),Z287,Z287⟩,⟨(R u91 Z1379 91),(R Z5066 u14 14),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2404 u39 39),Z6560,(R Z2404 u39 39),(R Z2404 u39 39)⟩,⟨Z3270,(R (R Z7545 u104 104) u128 128),Z3270,Z3270⟩⟩,⟨⟨Z565,Z4380,Z565,Z565⟩,⟨Z1531,Z5216,Z1531,Z1531⟩,⟨(R u116 Z2627 116),Z6915,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3493⟩,⟨⟨Z830,Z4546,Z830,Z830⟩,⟨Z1755,Z5869,Z1755,Z1755⟩,⟨(R Z2831 u39 39),Z7084,(R Z2831 u39 39),(R Z2831 u39 39)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4008 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1229 88),(R (R Z4751 u8 8) u14 14),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R Z2193 u44 44),(R Z6263 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z3112 57),Z7315,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z352,Z4242,Z352,Z352⟩,⟨(R u27 Z1398 27),(R Z5095 u14 14),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2435,Z6593,Z2435,Z2435⟩,⟨Z3287,Z7703,Z3287,Z3287⟩⟩,⟨⟨(R (R Z642 u5 5) u14 14),Z4418,(R (R Z642 u5 5) u14 14),(R (R Z642 u5 5) u14 14)⟩,⟨Z1548,Z5431,Z1548,Z1548⟩,⟨(R u37 Z2714 37),Z6957,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3539⟩,⟨⟨Z929,(R Z4586 u100 100),Z929,Z929⟩,⟨Z1817,Z6066,Z1817,Z1817⟩,⟨Z2873,(R Z7129 u104 104),Z2873,Z2873⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4080,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4776 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2268 108),Z6392,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u46 Z3170 46),Z7367,(R u46 Z3170 46),(R u46 Z3170 46)⟩⟩,⟨⟨Z459,(R Z4292 u84 84),Z459,Z459⟩,⟨(R u21 Z1455 21),(R Z5131 u14 14),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u121 Z2516 121),(R (R Z6626 u104 104) u128 128),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3373,(R Z7740 u128 128),Z3373,Z3373⟩⟩,⟨⟨(R Z722 u110 110),Z4468,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u91 Z1585 91),Z5492,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2766,Z7004,Z2766,Z2766⟩,Z3598⟩,⟨⟨(R Z985 u84 84),Z4624,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u101 Z1896 101),Z6101,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2936 121),(R Z7166 u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3816⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4144 u14 14),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1350,(R Z4842 u8 8),Z1350,Z1350⟩,⟨(R u101 Z2322 101),(R Z6530 u128 128),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3219,Z7519,Z3219,Z3219⟩⟩,⟨⟨Z508,(R Z4332 u100 100),Z508,Z508⟩,⟨Z1505,(R Z5174 u14 14),Z1505,Z1505⟩,⟨(R u116 Z2578 116),Z6887,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3432,Z7789,Z3432,Z3432⟩⟩,⟨⟨Z768,(R Z4514 u100 100),Z768,Z768⟩,⟨(R u88 Z1643 88),Z5747,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2801,Z7042,Z2801,Z2801⟩,Z3645⟩,⟨⟨Z1095,Z4664,Z1095,Z1095⟩,⟨(R u101 Z1999 101),(R Z6139 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2953 57),Z7238,(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3976 u8 8),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1146 u85 85),Z4710,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u46 Z2136 46),Z6214,(R u46 Z2136 46),(R u46 Z2136 46)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7270 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z295,Z4194,Z295,Z295⟩,⟨(R u91 Z1383 91),(R (R Z5074 u14 14) u84 84),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2414,Z6564,Z2414,Z2414⟩,⟨Z3274,Z7564,Z3274,Z3274⟩⟩,⟨⟨(R u68 Z593 68),Z4390,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1536,Z5279,Z1536,Z1536⟩,⟨(R u116 Z2678 116),Z6923,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3509⟩,⟨⟨(R u65 Z859 65),(R Z4556 u100 100),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1762 u100 100),Z5946,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2845,Z7090,Z2845,Z2845⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4022 u8 8),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1236 88),(R (R Z4755 u8 8) u14 14),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u108 Z2201 108),Z6286,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z3132 121),(R Z7345 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u88 (R u68 Z391 68) 88),(R Z4258 u84 84),(R u88 (R u68 Z391 68) 88),(R u88 (R u68 Z391 68) 88)⟩,⟨(R u27 Z1402 27),(R Z5100 u14 14),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2443,(R Z6599 u128 128),Z2443,Z2443⟩,⟨Z3321,(R Z7710 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z665,Z4436,Z665,Z665⟩,⟨(R u27 Z1554 27),Z5443,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u101 Z2729 101),(R Z6984 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3566⟩,⟨⟨Z934,Z4596,Z934,Z934⟩,⟨(R (R (R Z1844 u4 4) u44 44) u52 52),(R Z6071 u104 104),(R (R (R Z1844 u4 4) u44 44) u52 52),(R (R (R Z1844 u4 4) u44 44) u52 52)⟩,⟨(R u116 Z2886 116),(R Z7136 u128 128),(R u116 Z2886 116),(R u116 Z2886 116)⟩,Z3776⟩⟩,⟨⟨⟨Z88,Z4100,Z88,Z88⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z4789 u8 8) u84 84) u100 100),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 (R Z2274 u100 100) 108),Z6494,(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨(R u46 Z3175 46),(R Z7374 u104 104),(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨(R Z480 u14 14),(R Z4302 u84 84),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1477,(R Z5136 u14 14),Z1477,Z1477⟩,⟨Z2547,Z6679,Z2547,Z2547⟩,⟨Z3380,(R (R Z7747 u104 104) u128 128),Z3380,Z3380⟩⟩,⟨⟨(R u16 Z726 16),Z4480,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u91 Z1592 91),Z5540,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2776 u38 38),(R Z7011 u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3604⟩,⟨⟨(R (R Z1013 u4 4) u52 52),Z4636,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R u101 Z1901 101),Z6114,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2941 121),Z7174,(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z3824⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u84 84) u100 100),(R Z4154 u14 14),(R (R (R u68 Z190 68) u84 84) u100 100),(R (R (R u68 Z190 68) u84 84) u100 100)⟩,⟨Z1354,(R Z4882 u8 8),Z1354,Z1354⟩,⟨(R u46 (R Z2350 u38 38) 46),Z6534,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨Z3252,Z7526,Z3252,Z3252⟩⟩,⟨⟨(R u27 Z518 27),Z4346,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1513,(R Z5181 u14 14),Z1513,Z1513⟩,⟨(R u116 Z2582 116),(R Z6893 u104 104),(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3443,(R Z7796 u128 128),Z3443,Z3443⟩⟩,⟨⟨(R Z774 u80 80),Z4522,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5801,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2805,Z7048,Z2805,Z2805⟩,Z3661⟩,⟨⟨(R u21 Z1103 21),Z4672,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R (R (R Z2033 u8 8) u38 38) u39 39),Z6158,(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z2033 u8 8) u38 38) u39 39)⟩,⟨(R u121 Z2973 121),Z7245,(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1114,Z4682,Z1114,Z1114⟩,⟨(R u57 Z2074 57),(R Z6165 u128 128),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2978 121),Z7252,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4164 u14 14),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1362 27),(R Z4888 u8 8),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2382,(R Z6540 u104 104),Z2382,Z2382⟩,⟨(R Z3262 u128 128),Z7534,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u91 Z544 91),Z4360,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1524 u14 14),(R Z5189 u14 14),(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨Z2594,Z6901,Z2594,Z2594⟩,⟨Z3469,(R (R Z7816 u104 104) u128 128),Z3469,Z3469⟩⟩,⟨⟨(R u16 Z787 16),Z4532,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5843,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2813,Z7058,Z2813,Z2813⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3988 u8 8) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1173 u24 24),Z4720,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u108 Z2157 108),(R Z6230 u128 128),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7290,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z4207,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R u91 Z1389 91),(R Z5088 u14 14),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2428,(R Z6572 u104 104),Z2428,Z2428⟩,⟨Z3279,Z7692,Z3279,Z3279⟩⟩,⟨⟨(R u108 Z607 108),Z4402,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1541,(R Z5366 u84 84),Z1541,Z1541⟩,⟨(R u116 (R (R Z2698 u84 84) u100 100) 116),(R Z6931 u128 128),(R u116 (R (R Z2698 u84 84) u100 100) 116),(R u116 (R (R Z2698 u84 84) u100 100) 116)⟩,Z3517⟩,⟨⟨Z896,(R Z4572 u100 100),Z896,Z896⟩,⟨(R Z1787 u39 39),Z6046,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2856,Z7119,Z2856,Z2856⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4036 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1247 88),(R (R Z4764 u8 8) u14 14),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨(R u108 Z2253 108),Z6364,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z3144 121),(R Z7354 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4276 u84 84) u100 100),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1424 91),(R Z5113 u14 14),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u46 (R u16 Z2451 16) 46),(R Z6617 u104 104),(R u46 (R u16 Z2451 16) 46),(R u46 (R u16 Z2451 16) 46)⟩,⟨Z3335,Z7730,Z3335,Z3335⟩⟩,⟨⟨Z702,Z4454,Z702,Z702⟩,⟨(R u27 Z1565 27),Z5457,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2753,Z6992,Z2753,Z2753⟩,Z3577⟩,⟨⟨(R u27 Z947 27),Z4606,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u101 Z1889 101),Z6092,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u57 Z2927 57),(R Z7144 u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4123 u14 14),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1321,(R Z4809 u8 8),Z1321,Z1321⟩,⟨(R u46 (R u37 Z2284 37) 46),(R Z6503 u104 104),(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨(R (R Z3205 u110 110) u128 128),(R Z7391 u128 128),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨Z497,(R Z4312 u84 84),Z497,Z497⟩,⟨Z1496,(R Z5158 u14 14),Z1496,Z1496⟩,⟨Z2561,Z6701,Z2561,Z2561⟩,⟨Z3390,(R Z7767 u128 128),Z3390,Z3390⟩⟩,⟨⟨(R u16 Z733 16),Z4498,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1606,Z5689,Z1606,Z1606⟩,⟨Z2790,Z7029,Z2790,Z2790⟩,Z3632⟩,⟨⟨(R u21 Z1051 21),Z4652,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 Z1938 101),Z6131,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2946,(R Z7187 u128 128),Z2946,Z2946⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3875,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u88 Z1134 88),Z4690,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u121 Z2096 121),Z6190,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2982 121),(R Z7257 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z4174 u14 14),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1369 27),(R Z5058 u14 14),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2394,Z6557,Z2394,Z2394⟩,⟨Z3267,(R Z7541 u104 104),Z3267,Z3267⟩⟩,⟨⟨(R u91 Z557 91),Z4368,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1528,Z5210,Z1528,Z1528⟩,⟨(R Z2619 u52 52),(R Z6909 u104 104),(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3475,(R Z7848 u128 128),Z3475,Z3475⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),Z4540,(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨(R Z1734 u38 38),Z5850,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2827 u39 39),Z7065,(R Z2827 u39 39),(R Z2827 u39 39)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4000 u8 8),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1183 88),Z4728,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R Z2168 u110 110),Z6258,(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7310,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z347,Z4226,Z347,Z347⟩,⟨(R u27 Z1395 27),(R (R Z5092 u14 14) u100 100),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2432,Z6590,Z2432,Z2432⟩,⟨Z3283,(R Z7697 u104 104),Z3283,Z3283⟩⟩,⟨⟨Z637,Z4410,Z637,Z637⟩,⟨Z1545,(R Z5399 u84 84),Z1545,Z1545⟩,⟨(R u37 Z2706 37),(R Z6951 u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3524⟩,⟨⟨Z906,(R Z4580 u100 100),Z906,Z906⟩,⟨(R Z1813 u100 100),Z6062,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2861,Z7126,Z2861,Z2861⟩,Z3752⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4048 u8 8),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u88 (R Z1252 u84 84) 88),(R Z4771 u8 8),(R u88 (R Z1252 u84 84) 88),(R u88 (R Z1252 u84 84) 88)⟩,⟨(R u108 Z2261 108),(R Z6372 u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u46 Z3161 46),(R Z7361 u128 128),(R u46 Z3161 46),(R u46 Z3161 46)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4286 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1446 u84 84),(R Z5127 u14 14),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u57 Z2490 57),(R Z6621 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3343,Z7736,Z3343,Z3343⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4462,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u27 Z1572 27),Z5488,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2760,Z6999,Z2760,Z2760⟩,Z3591⟩,⟨⟨(R u91 Z979 91),Z4616,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1893 101),Z6096,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u121 Z2932 121),(R (R Z7151 u104 104) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4132 u14 14),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1331,(R Z4829 u8 8),Z1331,Z1331⟩,⟨(R u101 Z2316 101),Z6524,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3209 u110 110),Z7513,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z504,Z4324,Z504,Z504⟩,⟨Z1501,(R Z5163 u14 14),Z1501,Z1501⟩,⟨(R u116 Z2570 116),(R Z6711 u128 128),(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3413,(R Z7774 u104 104),Z3413,Z3413⟩⟩,⟨⟨Z764,Z4508,Z764,Z764⟩,⟨(R u16 Z1625 16),Z5734,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2798,(R Z7036 u128 128),Z2798,Z2798⟩,Z3639⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z4659,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1996 101),Z6136,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2950 57),(R Z7207 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3883,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1138,Z4698,Z1138,Z1138⟩,⟨(R u46 Z2124 46),(R Z6202 u104 104),(R u46 Z2124 46),(R u46 Z2124 46)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7264 u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z289,(R Z4184 u14 14),Z289,Z289⟩,⟨(R u91 Z1380 91),(R Z5069 u14 14),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2406 u39 39),Z6561,(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨Z3271,Z7558,Z3271,Z3271⟩⟩,⟨⟨(R u16 Z566 16),(R Z4382 u100 100),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1532,Z5241,Z1532,Z1532⟩,⟨Z2646,(R Z6916 u128 128),Z2646,Z2646⟩,Z3495⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4548,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1759 u100 100),Z5870,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2837,Z7085,Z2837,Z2837⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4010 u8 8) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u88 Z1230 88),(R (R (R Z4752 u8 8) u14 14) u84 84),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R Z2194 u44 44),Z6274,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z3118 57),Z7317,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u68 Z380 68),Z4244,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u27 Z1399 27),(R Z5096 u14 14),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u46 Z2437 46),Z6594,(R u46 Z2437 46),(R u46 Z2437 46)⟩,⟨Z3290,(R Z7704 u128 128),Z3290,Z3290⟩⟩,⟨⟨(R (R Z643 u5 5) u14 14),Z4426,(R (R Z643 u5 5) u14 14),(R (R Z643 u5 5) u14 14)⟩,⟨Z1551,Z5432,Z1551,Z1551⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6958 u128 128),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3543⟩,⟨⟨(R Z930 u84 84),(R Z4588 u100 100),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1819,Z6068,Z1819,Z1819⟩,⟨(R (R Z2881 u24 24) u52 52),Z7132,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4084 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4777 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 (R Z2270 u100 100) 108),Z6393,(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨(R u46 Z3172 46),Z7368,(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨Z463,(R Z4294 u84 84),Z463,Z463⟩,⟨(R u21 Z1456 21),(R Z5132 u14 14),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u121 Z2529 121),(R (R Z6627 u104 104) u128 128),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3375,(R Z7743 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z4470,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨(R u91 Z1586 91),Z5493,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2768,Z7006,Z2768,Z2768⟩,Z3599⟩,⟨⟨(R (R Z1010 u4 4) u24 24),Z4626,(R (R Z1010 u4 4) u24 24),(R (R Z1010 u4 4) u24 24)⟩,⟨(R u101 Z1897 101),Z6102,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u121 Z2938 121),Z7170,(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3817⟩⟩,⟨⟨⟨(R u68 Z178 68),(R Z4146 u14 14),(R u68 Z178 68),(R u68 Z178 68)⟩,⟨Z1351,(R (R Z4861 u8 8) u100 100),Z1351,Z1351⟩,⟨(R Z2325 u110 110),(R Z6531 u128 128),(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨Z3233,(R Z7521 u128 128),Z3233,Z3233⟩⟩,⟨⟨Z509,Z4336,Z509,Z509⟩,⟨Z1507,(R Z5175 u14 14),Z1507,Z1507⟩,⟨(R u116 Z2579 116),Z6890,(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3433,(R Z7790 u128 128),Z3433,Z3433⟩⟩,⟨⟨(R Z771 u80 80),(R Z4516 u100 100),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5748,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2802,Z7043,Z2802,Z2802⟩,Z3652⟩,⟨⟨(R u21 Z1100 21),Z4666,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z2000 101),(R Z6140 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2954 57),Z7239,(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3980 u8 8) u14 14),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1148,Z4712,Z1148,Z1148⟩,⟨(R Z2141 u44 44),Z6222,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7271 u104 104) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z296,Z4196,Z296,Z296⟩,⟨(R u91 Z1384 91),(R (R Z5076 u14 14) u84 84),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2415,(R Z6568 u128 128),Z2415,Z2415⟩,⟨Z3275,(R Z7565 u128 128),Z3275,Z3275⟩⟩,⟨⟨(R u108 Z595 108),Z4394,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1537,Z5294,Z1537,Z1537⟩,⟨(R u116 Z2684 116),(R Z6924 u104 104),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3510⟩,⟨⟨(R u65 Z866 65),(R Z4560 u100 100),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1763,Z6030,Z1763,Z1763⟩,⟨Z2850,Z7092,Z2850,Z2850⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4024 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1237 88),(R (R Z4756 u8 8) u14 14),(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R u108 Z2203 108),Z6288,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z3136 121),Z7348,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z406,(R Z4264 u84 84),Z406,Z406⟩,⟨(R u27 Z1403 27),(R Z5101 u14 14),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u16 Z2444 16),(R Z6600 u128 128),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3322,(R (R Z7711 u104 104) u128 128),Z3322,Z3322⟩⟩,⟨⟨Z666,Z4442,Z666,Z666⟩,⟨(R u27 Z1558 27),(R Z5444 u100 100),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u101 Z2732 101),Z6987,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3568⟩,⟨⟨(R Z935 u84 84),Z4598,(R Z935 u84 84),(R Z935 u84 84)⟩,⟨(R u37 Z1882 37),(R Z6072 u104 104),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u88 Z2889 88),(R Z7137 u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4106,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4792 u8 8) u84 84),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 (R Z2275 u100 100) 108),Z6495,(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨(R u46 Z3178 46),(R Z7375 u104 104),(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨(R Z481 u14 14),(R Z4304 u84 84),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1483,(R Z5137 u14 14),Z1483,Z1483⟩,⟨Z2548,Z6681,Z2548,Z2548⟩,⟨Z3382,Z7760,Z3382,Z3382⟩⟩,⟨⟨(R u16 Z728 16),Z4486,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u91 Z1596 91),Z5566,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2777 u38 38),(R Z7013 u104 104),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3613⟩,⟨⟨(R (R (R Z1014 u4 4) u24 24) u52 52),Z4638,(R (R (R Z1014 u4 4) u24 24) u52 52),(R (R (R Z1014 u4 4) u24 24) u52 52)⟩,⟨(R u101 Z1902 101),Z6125,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2942 121),Z7178,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3826⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u84 84) u100 100),(R Z4156 u14 14),(R (R (R u68 Z191 68) u84 84) u100 100),(R (R (R u68 Z191 68) u84 84) u100 100)⟩,⟨Z1355,(R Z4884 u8 8),Z1355,Z1355⟩,⟨(R u46 (R (R Z2351 u14 14) u38 38) 46),Z6535,(R u46 (R (R Z2351 u14 14) u38 38) 46),(R u46 (R (R Z2351 u14 14) u38 38) 46)⟩,⟨Z3257,Z7528,Z3257,Z3257⟩⟩,⟨⟨(R u27 Z522 27),Z4348,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1518,(R Z5183 u14 14),Z1518,Z1518⟩,⟨(R u116 Z2583 116),Z6896,(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3445,(R Z7809 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R Z775 u80 80),Z4524,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5805,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2806,Z7050,Z2806,Z2806⟩,Z3663⟩,⟨⟨(R u21 Z1104 21),Z4674,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u39 39),Z6159,(R (R (R Z2034 u8 8) u38 38) u39 39),(R (R (R Z2034 u8 8) u38 38) u39 39)⟩,⟨(R u121 Z2974 121),Z7246,(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1115,Z4684,Z1115,Z1115⟩,⟨(R u57 Z2076 57),(R Z6166 u128 128),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2979 121),Z7254,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4166 u14 14),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1364 27),(R Z4906 u14 14),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2388,Z6550,Z2388,Z2388⟩,⟨Z3263,Z7536,Z3263,Z3263⟩⟩,⟨⟨(R u91 Z550 91),Z4362,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1525 u14 14),(R Z5190 u14 14),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2606,Z6903,Z2606,Z2606⟩,⟨Z3470,(R (R Z7817 u104 104) u128 128),Z3470,Z3470⟩⟩,⟨⟨(R u16 Z796 16),Z4534,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1712,Z5847,Z1712,Z1712⟩,⟨Z2815,Z7059,Z2815,Z2815⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3992 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1180 88),Z4722,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u108 Z2158 108),Z6238,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z7291 u128 128),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z4208,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u91 Z1392 91),(R Z5089 u14 14),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2429,Z6582,Z2429,Z2429⟩,⟨Z3280,Z7694,Z3280,Z3280⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z4404,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨Z1542,(R Z5371 u84 84),Z1542,Z1542⟩,⟨(R u116 (R (R Z2699 u84 84) u100 100) 116),Z6948,(R u116 (R (R Z2699 u84 84) u100 100) 116),(R u116 (R (R Z2699 u84 84) u100 100) 116)⟩,Z3519⟩,⟨⟨Z898,(R Z4574 u100 100),Z898,Z898⟩,⟨(R Z1788 u39 39),Z6048,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2857,(R Z7120 u104 104),Z2857,Z2857⟩,Z3747⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4038 u8 8),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u88 (R Z1248 u84 84) 88),(R (R Z4765 u8 8) u14 14),(R u88 (R Z1248 u84 84) 88),(R u88 (R Z1248 u84 84) 88)⟩,⟨(R u108 Z2255 108),Z6366,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z3149 121),Z7357,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z429,(R Z4278 u84 84),Z429,Z429⟩,⟨(R u91 Z1426 91),(R Z5115 u14 14),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u16 Z2455 16),(R Z6618 u104 104),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3337,(R Z7731 u128 128),Z3337,Z3337⟩⟩,⟨⟨Z703,Z4456,Z703,Z703⟩,⟨(R u27 Z1566 27),Z5462,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2754,(R Z6993 u104 104),Z2754,Z2754⟩,Z3578⟩,⟨⟨(R u27 Z954 27),Z4608,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1890 101),Z6093,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2929 57),(R Z7147 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3791⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4124 u14 14),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1324,(R Z4811 u8 8),Z1324,Z1324⟩,⟨(R u46 (R u37 Z2285 37) 46),(R Z6504 u104 104),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R Z3206 u128 128),Z7395,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z498,Z4314,Z498,Z498⟩,⟨(R Z1498 u85 85),(R Z5159 u14 14),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2562 u52 52),(R Z6705 u128 128),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3403,(R Z7768 u128 128),Z3403,Z3403⟩⟩,⟨⟨Z739,Z4500,Z739,Z739⟩,⟨(R u16 Z1616 16),Z5691,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨Z2794,(R Z7030 u128 128),Z2794,Z2794⟩,Z3633⟩,⟨⟨(R u21 Z1057 21),Z4654,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z1941 101),Z6132,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2947 57),Z7204,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3876,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u88 Z1135 88),Z4692,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2112,Z6194,Z2112,Z2112⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7260,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),(R Z4176 u14 14),(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38)⟩,⟨(R u27 Z1377 27),(R Z5060 u14 14),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2401,Z6558,Z2401,Z2401⟩,⟨Z3268,(R Z7543 u104 104),Z3268,Z3268⟩⟩,⟨⟨(R u91 Z558 91),Z4370,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1529,(R Z5212 u100 100),Z1529,Z1529⟩,⟨(R u116 Z2621 116),Z6912,(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3489,(R Z7852 u128 128),Z3489,Z3489⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4542,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R Z1735 u38 38),Z5851,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2829 u39 39),Z7066,(R Z2829 u39 39),(R Z2829 u39 39)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4004 u8 8),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1184 88),Z4730,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2170,(R Z6261 u104 104),Z2170,Z2170⟩,⟨Z3105,Z7311,Z3105,Z3105⟩⟩,⟨⟨Z348,Z4228,Z348,Z348⟩,⟨(R u27 Z1396 27),(R Z5093 u14 14),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2433,Z6591,Z2433,Z2433⟩,⟨Z3284,Z7700,Z3284,Z3284⟩⟩,⟨⟨(R (R Z639 u5 5) u14 14),Z4412,(R (R Z639 u5 5) u14 14),(R (R Z639 u5 5) u14 14)⟩,⟨Z1546,(R Z5401 u84 84),Z1546,Z1546⟩,⟨(R u37 Z2708 37),Z6954,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3525⟩,⟨⟨Z908,(R Z4582 u100 100),Z908,Z908⟩,⟨(R Z1814 u100 100),Z6063,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2862,(R Z7127 u128 128),Z2862,Z2862⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4052 u14 14),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R Z1253 u84 84) 88),(R Z4772 u8 8),(R u88 (R Z1253 u84 84) 88),(R u88 (R Z1253 u84 84) 88)⟩,⟨(R u108 Z2262 108),Z6382,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u46 Z3166 46),(R Z7362 u104 104),(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4288 u84 84),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1447,(R (R Z5128 u14 14) u100 100),Z1447,Z1447⟩,⟨(R u57 Z2493 57),(R Z6622 u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3347,Z7738,Z3347,Z3347⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4464,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u91 Z1580 91),Z5490,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2762,(R Z7000 u128 128),Z2762,Z2762⟩,Z3593⟩,⟨⟨(R u91 Z980 91),Z4620,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1894 101),(R Z6098 u128 128),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2934 121),Z7164,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4136 u14 14),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1345,(R Z4831 u8 8),Z1345,Z1345⟩,⟨(R u101 Z2317 101),Z6525,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R (R Z3210 u110 110) u128 128),(R Z7514 u104 104),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨Z506,Z4326,Z506,Z506⟩,⟨Z1502,(R Z5168 u14 14),Z1502,Z1502⟩,⟨(R u116 Z2571 116),Z6884,(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3415,(R (R Z7775 u104 104) u128 128),Z3415,Z3415⟩⟩,⟨⟨Z765,Z4510,Z765,Z765⟩,⟨(R Z1628 u24 24),Z5735,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2799,Z7037,Z2799,Z2799⟩,Z3641⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z4660,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1997 101),(R Z6137 u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2951 57),Z7210,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3888,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1139,Z4700,Z1139,Z1139⟩,⟨(R u46 Z2134 46),(R Z6204 u104 104),(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7267 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z293,(R Z4186 u14 14),Z293,Z293⟩,⟨(R u91 Z1381 91),(R Z5071 u14 14),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2407 u39 39),Z6562,(R Z2407 u39 39),(R Z2407 u39 39)⟩,⟨Z3272,Z7559,Z3272,Z3272⟩⟩,⟨⟨(R u16 Z577 16),(R Z4384 u100 100),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1534,Z5252,Z1534,Z1534⟩,⟨(R u116 Z2674 116),Z6918,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3496⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4550,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1760 u100 100),Z5871,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2839,Z7086,Z2839,Z2839⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4012 u8 8) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1231 88),(R (R Z4753 u8 8) u14 14),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R Z2195 u44 44),Z6282,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z3123 57),Z7343,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u88 Z382 88),Z4248,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u27 Z1400 27),(R Z5098 u14 14),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u46 Z2438 46),(R Z6597 u128 128),(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨Z3317,(R Z7707 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z647,Z4428,Z647,Z647⟩,⟨Z1552,Z5436,Z1552,Z1552⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6982,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3563⟩,⟨⟨(R Z932 u84 84),Z4590,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R (R Z1842 u4 4) u44 44) u52 52),(R Z6069 u104 104),(R (R (R Z1842 u4 4) u44 44) u52 52),(R (R (R Z1842 u4 4) u44 44) u52 52)⟩,⟨(R (R Z2882 u24 24) u52 52),Z7134,(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4088,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4782 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 (R Z2271 u100 100) 108),Z6394,(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨Z3173,(R Z7369 u128 128),Z3173,Z3173⟩⟩,⟨⟨Z469,(R Z4298 u84 84),Z469,Z469⟩,⟨Z1470,(R Z5134 u14 14),Z1470,Z1470⟩,⟨Z2537,(R (R Z6628 u104 104) u128 128),Z2537,Z2537⟩,⟨Z3376,(R Z7745 u104 104),Z3376,Z3376⟩⟩,⟨⟨Z724,Z4472,Z724,Z724⟩,⟨(R u91 Z1590 91),Z5519,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2771,Z7007,Z2771,Z2771⟩,Z3602⟩,⟨⟨(R (R Z1011 u24 24) u52 52),Z4628,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨(R u101 Z1898 101),Z6106,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2939 121),(R Z7171 u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3820⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u84 84),(R Z4148 u14 14),(R (R u68 Z188 68) u84 84),(R (R u68 Z188 68) u84 84)⟩,⟨Z1352,(R (R Z4862 u8 8) u100 100),Z1352,Z1352⟩,⟨(R u46 Z2335 46),(R Z6532 u128 128),(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨Z3236,Z7522,Z3236,Z3236⟩⟩,⟨⟨Z510,Z4342,Z510,Z510⟩,⟨Z1509,(R Z5176 u14 14),Z1509,Z1509⟩,⟨(R u116 Z2580 116),Z6891,(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3437,Z7794,Z3437,Z3437⟩⟩,⟨⟨(R Z772 u80 80),Z4518,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1659,Z5750,Z1659,Z1659⟩,⟨Z2803,Z7044,Z2803,Z2803⟩,Z3658⟩,⟨⟨(R u21 Z1101 21),Z4668,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2028,Z6150,Z2028,Z2028⟩,⟨(R u57 Z2955 57),(R Z7240 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3982 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1160 21),Z4714,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u108 Z2145 108),Z6224,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z3052,Z7284,Z3052,Z3052⟩⟩,⟨⟨Z298,Z4198,Z298,Z298⟩,⟨(R u91 Z1385 91),(R (R Z5081 u14 14) u84 84),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2416,(R Z6569 u104 104),Z2416,Z2416⟩,⟨Z3276,(R Z7566 u128 128),Z3276,Z3276⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z4396,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨Z1538,Z5301,Z1538,Z1538⟩,⟨(R u116 (R Z2695 u84 84) 116),Z6927,(R u116 (R Z2695 u84 84) 116),(R u116 (R Z2695 u84 84) 116)⟩,Z3512⟩,⟨⟨(R Z878 u85 85),(R Z4562 u100 100),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1765,Z6032,Z1765,Z1765⟩,⟨Z2853,Z7093,Z2853,Z2853⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4026 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1241 88),(R (R Z4759 u8 8) u14 14),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2222,(R Z6290 u128 128),Z2222,Z2222⟩,⟨(R u121 Z3137 121),Z7350,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4270 u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1404 27),(R Z5108 u14 14),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u16 Z2445 16),(R Z6609 u104 104),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3326,Z7724,Z3326,Z3326⟩⟩,⟨⟨Z668,Z4444,Z668,Z668⟩,⟨(R u27 Z1559 27),Z5447,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u101 Z2734 101),Z6989,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3572⟩,⟨⟨Z936,Z4600,Z936,Z936⟩,⟨(R u37 Z1883 37),Z6081,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u116 (R u88 Z2892 88) 116),Z7140,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4108,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4795 u8 8) u84 84),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2276,Z6498,Z2276,Z2276⟩,⟨Z3180,(R (R Z7376 u104 104) u128 128),Z3180,Z3180⟩⟩,⟨⟨(R Z482 u14 14),(R Z4306 u84 84),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1489,(R Z5141 u14 14),Z1489,Z1489⟩,⟨Z2551,Z6683,Z2551,Z2551⟩,⟨Z3384,Z7761,Z3384,Z3384⟩⟩,⟨⟨(R u16 Z729 16),Z4488,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u91 Z1597 91),Z5568,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2778 u38 38),(R Z7014 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3615⟩,⟨⟨(R (R (R Z1015 u4 4) u24 24) u52 52),Z4640,(R (R (R Z1015 u4 4) u24 24) u52 52),(R (R (R Z1015 u4 4) u24 24) u52 52)⟩,⟨(R u101 Z1903 101),Z6126,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2943 121),Z7179,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3828⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u84 84) u100 100),(R Z4158 u14 14),(R (R (R u68 Z192 68) u84 84) u100 100),(R (R (R u68 Z192 68) u84 84) u100 100)⟩,⟨Z1356,(R Z4885 u8 8),Z1356,Z1356⟩,⟨(R u46 (R (R Z2353 u14 14) u38 38) 46),Z6536,(R u46 (R (R Z2353 u14 14) u38 38) 46),(R u46 (R (R Z2353 u14 14) u38 38) 46)⟩,⟨(R Z3258 u128 128),Z7529,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u27 Z524 27),Z4354,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R Z1521 u14 14),(R Z5185 u14 14),(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2584,Z6898,Z2584,Z2584⟩,⟨Z3446,(R Z7810 u104 104),Z3446,Z3446⟩⟩,⟨⟨Z776,Z4526,Z776,Z776⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5812,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2808,Z7051,Z2808,Z2808⟩,Z3666⟩,⟨⟨(R u21 Z1105 21),Z4676,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),Z6161,(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,⟨(R u121 Z2975 121),(R Z7247 u128 128),(R u121 Z2975 121),(R u121 Z2975 121)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3873,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 Z1132 88),Z4686,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u57 Z2080 57),Z6170,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u121 Z2980 121),Z7255,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z247,(R Z4168 u14 14),Z247,Z247⟩,⟨(R u27 Z1367 27),Z5010,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2389,Z6551,Z2389,Z2389⟩,⟨Z3265,Z7537,Z3265,Z3265⟩⟩,⟨⟨(R u91 Z554 91),Z4364,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1526 u14 14),(R Z5191 u14 14),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R Z2616 u52 52),Z6907,(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3471,Z7846,Z3471,Z3471⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),Z4536,(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨Z1726,Z5848,Z1726,Z1726⟩,⟨Z2821,(R Z7060 u104 104),Z2821,Z2821⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3994 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1181 88),Z4724,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u108 Z2159 108),Z6250,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R Z7292 u128 128),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z4212,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u91 Z1393 91),(R Z5090 u14 14),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2430,Z6584,Z2430,Z2430⟩,⟨Z3281,Z7695,Z3281,Z3281⟩⟩,⟨⟨Z618,Z4406,Z618,Z618⟩,⟨Z1543,(R (R Z5375 u84 84) u100 100),Z1543,Z1543⟩,⟨Z2700,Z6949,Z2700,Z2700⟩,Z3521⟩,⟨⟨Z901,(R Z4576 u100 100),Z901,Z901⟩,⟨(R Z1791 u39 39),Z6058,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2858,Z7123,Z2858,Z2858⟩,Z3749⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4040 u8 8),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u88 (R Z1249 u84 84) 88),(R (R Z4766 u8 8) u14 14),(R u88 (R Z1249 u84 84) 88),(R u88 (R Z1249 u84 84) 88)⟩,⟨(R u108 Z2256 108),Z6368,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3155,Z7359,Z3155,Z3155⟩⟩,⟨⟨(R u65 Z434 65),(R Z4280 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1427 91),(R Z5116 u14 14),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R (R (R Z2485 u80 80) u104 104) u110 110) u128 128),(R Z6619 u104 104),(R (R (R (R Z2485 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2485 u80 80) u104 104) u110 110) u128 128)⟩,⟨Z3340,(R Z7732 u128 128),Z3340,Z3340⟩⟩,⟨⟨Z705,Z4458,Z705,Z705⟩,⟨(R u27 Z1570 27),Z5463,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2755,Z6996,Z2755,Z2755⟩,Z3579⟩,⟨⟨(R u91 Z973 91),Z4610,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1891 101),Z6094,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2930 121),(R Z7149 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3792⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4126 u14 14) u84 84),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1329,(R Z4826 u8 8),Z1329,Z1329⟩,⟨(R u37 Z2291 37),Z6514,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R (R Z3207 u110 110) u128 128),(R Z7397 u128 128),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨Z499,Z4316,Z499,Z499⟩,⟨(R Z1499 u85 85),(R Z5161 u14 14),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2563 u52 52),(R Z6707 u128 128),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3410,(R Z7771 u104 104),Z3410,Z3410⟩⟩,⟨⟨Z761,Z4502,Z761,Z761⟩,⟨(R u16 Z1618 16),(R Z5710 u100 100),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2796,Z7034,Z2796,Z2796⟩,Z3635⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z4656,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R (R Z1957 u104 104) u110 110),Z6133,(R (R Z1957 u104 104) u110 110),(R (R Z1957 u104 104) u110 110)⟩,⟨(R u57 Z2948 57),Z7205,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u88 Z1136 88),Z4694,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2117,Z6197,Z2117,Z2117⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7262,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u14 14) u38 38),(R Z4180 u14 14),(R (R (R Z272 u5 5) u14 14) u38 38),(R (R (R Z272 u5 5) u14 14) u38 38)⟩,⟨(R u91 Z1378 91),(R Z5061 u14 14),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2403 u39 39),Z6559,(R Z2403 u39 39),(R Z2403 u39 39)⟩,⟨Z3269,(R Z7544 u104 104),Z3269,Z3269⟩⟩,⟨⟨Z560,Z4378,Z560,Z560⟩,⟨Z1530,Z5215,Z1530,Z1530⟩,⟨(R u116 Z2626 116),Z6914,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3491⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),Z4544,(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨(R Z1737 u38 38),Z5852,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2830 u39 39),(R Z7067 u128 128),(R Z2830 u39 39),(R Z2830 u39 39)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4006 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1200 u85 85),Z4732,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2191 u44 44),(R Z6262 u104 104),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u57 Z3106 57),(R Z7312 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z349,Z4232,Z349,Z349⟩,⟨(R u27 Z1397 27),(R Z5094 u14 14),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2434,Z6592,Z2434,Z2434⟩,⟨Z3285,Z7702,Z3285,Z3285⟩⟩,⟨⟨(R (R Z640 u5 5) u14 14),Z4416,(R (R Z640 u5 5) u14 14),(R (R Z640 u5 5) u14 14)⟩,⟨Z1547,Z5425,Z1547,Z1547⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6956,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3536⟩,⟨⟨Z914,(R Z4584 u100 100),Z914,Z914⟩,⟨(R Z1815 u100 100),Z6064,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2867,Z7128,Z2867,Z2867⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4072,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1254,(R (R Z4774 u8 8) u100 100),Z1254,Z1254⟩,⟨(R u108 Z2265 108),Z6390,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3167,Z7365,Z3167,Z3167⟩⟩,⟨⟨(R u65 Z450 65),(R Z4290 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u21 Z1449 21),(R Z5129 u14 14),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2511,(R Z6624 u104 104),Z2511,Z2511⟩,⟨Z3372,Z7739,Z3372,Z3372⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4466,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u91 Z1584 91),Z5491,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2764,(R Z7001 u104 104),Z2764,Z2764⟩,Z3596⟩,⟨⟨(R u91 Z982 91),Z4622,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1895 101),(R Z6100 u128 128),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2935 121),Z7165,(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4140 u14 14),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1347,(R Z4836 u8 8),Z1347,Z1347⟩,⟨(R u101 Z2320 101),(R Z6529 u128 128),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3211,Z7517,Z3211,Z3211⟩⟩,⟨⟨Z507,Z4328,Z507,Z507⟩,⟨Z1504,(R Z5170 u14 14),Z1504,Z1504⟩,⟨Z2573,Z6885,Z2573,Z2573⟩,⟨Z3417,Z7788,Z3417,Z3417⟩⟩,⟨⟨Z766,Z4512,Z766,Z766⟩,⟨(R u88 Z1634 88),Z5736,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2800,Z7039,Z2800,Z2800⟩,Z3642⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z4662,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1998 101),(R Z6138 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2952 57),Z7212,(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3891,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1140,Z4704,Z1140,Z1140⟩,⟨(R u46 Z2135 46),Z6213,(R u46 Z2135 46),(R u46 Z2135 46)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7269 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z294,(R Z4188 u14 14),Z294,Z294⟩,⟨(R u91 Z1382 91),(R (R Z5073 u14 14) u84 84),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2411,Z6563,Z2411,Z2411⟩,⟨Z3273,(R Z7560 u128 128),Z3273,Z3273⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4388,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1535,(R Z5270 u100 100),Z1535,Z1535⟩,⟨(R u116 Z2675 116),Z6922,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3508⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4552,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1761 u100 100),Z5872,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2841,(R Z7087 u104 104),Z2841,Z2841⟩,Z3721⟩⟩,⟨⟨⟨Z35,(R Z4016 u8 8),Z35,Z35⟩,⟨(R u88 Z1235 88),(R (R Z4754 u8 8) u14 14),(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u108 Z2197 108),Z6285,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z3124 57),Z7344,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u88 (R u68 Z385 68) 88),(R Z4256 u84 84),(R u88 (R u68 Z385 68) 88),(R u88 (R u68 Z385 68) 88)⟩,⟨(R u27 Z1401 27),(R Z5099 u14 14),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u46 (R u16 Z2439 16) 46),(R Z6598 u128 128),(R u46 (R u16 Z2439 16) 46),(R u46 (R u16 Z2439 16) 46)⟩,⟨Z3319,(R Z7709 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z648,(R Z4432 u100 100),Z648,Z648⟩,⟨Z1553,Z5441,Z1553,Z1553⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6983,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3564⟩,⟨⟨(R Z933 u84 84),Z4592,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R (R Z1843 u4 4) u44 44) u52 52),(R Z6070 u104 104),(R (R (R Z1843 u4 4) u44 44) u52 52),(R (R (R Z1843 u4 4) u44 44) u52 52)⟩,⟨(R (R Z2884 u24 24) u52 52),Z7135,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4096,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4783 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 (R Z2273 u100 100) 108),Z6493,(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨(R u46 Z3174 46),(R Z7372 u104 104),(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨Z475,(R Z4300 u84 84),Z475,Z475⟩,⟨Z1476,(R Z5135 u14 14),Z1476,Z1476⟩,⟨Z2541,Z6678,Z2541,Z2541⟩,⟨Z3378,(R Z7746 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u16 Z725 16),(R Z4476 u100 100),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u91 Z1591 91),Z5530,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2774 u38 38),(R Z7008 u128 128),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3603⟩,⟨⟨(R (R (R Z1012 u4 4) u24 24) u52 52),Z4634,(R (R (R Z1012 u4 4) u24 24) u52 52),(R (R (R Z1012 u4 4) u24 24) u52 52)⟩,⟨(R u101 Z1899 101),Z6113,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2940 121),(R Z7172 u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3823⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u100 100),(R (R Z4150 u14 14) u100 100),(R (R u68 Z189 68) u100 100),(R (R u68 Z189 68) u100 100)⟩,⟨Z1353,(R Z4876 u8 8),Z1353,Z1353⟩,⟨(R u46 Z2341 46),Z6533,(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨Z3251,(R Z7523 u104 104),Z3251,Z3251⟩⟩,⟨⟨Z511,Z4344,Z511,Z511⟩,⟨Z1511,(R Z5177 u14 14),Z1511,Z1511⟩,⟨(R u116 Z2581 116),Z6892,(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3441,(R Z7795 u128 128),Z3441,Z3441⟩⟩,⟨⟨(R Z773 u80 80),Z4520,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5798,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2804,(R Z7045 u104 104),Z2804,Z2804⟩,Z3660⟩,⟨⟨(R u21 Z1102 21),Z4670,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R Z2032 u38 38) u39 39),Z6157,(R (R Z2032 u38 38) u39 39),(R (R Z2032 u38 38) u39 39)⟩,⟨(R u57 Z2956 57),Z7243,(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3983 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 Z1162 21),Z4716,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u108 Z2147 108),Z6225,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7285,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z300,Z4204,Z300,Z300⟩,⟨(R u91 Z1387 91),(R (R Z5084 u14 14) u84 84),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2418,(R Z6570 u104 104),Z2418,Z2418⟩,⟨Z3277,Z7688,Z3277,Z3277⟩⟩,⟨⟨(R u68 Z605 68),Z4398,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1539,(R (R Z5317 u84 84) u100 100),Z1539,Z1539⟩,⟨(R u116 (R (R Z2696 u84 84) u100 100) 116),Z6929,(R u116 (R (R Z2696 u84 84) u100 100) 116),(R u116 (R (R Z2696 u84 84) u100 100) 116)⟩,Z3514⟩,⟨⟨Z883,(R Z4564 u100 100),Z883,Z883⟩,⟨Z1773,Z6034,Z1773,Z1773⟩,⟨Z2854,(R Z7094 u128 128),Z2854,Z2854⟩,Z3743⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4028 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1242 88),(R (R Z4761 u8 8) u14 14),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u108 Z2250 108),Z6357,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z3138 121),(R Z7352 u128 128),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4272 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u91 Z1421 91),(R Z5110 u14 14),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u46 Z2449 46),(R Z6610 u104 104),(R u46 Z2449 46),(R u46 Z2449 46)⟩,⟨Z3327,Z7725,Z3327,Z3327⟩⟩,⟨⟨Z669,Z4446,Z669,Z669⟩,⟨(R u27 Z1560 27),Z5452,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u101 Z2738 101),Z6990,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3574⟩,⟨⟨(R u27 Z941 27),Z4602,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1885 37),Z6082,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u116 (R u88 Z2898 88) 116),Z7142,(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4116,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4803 u8 8) u100 100),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u46 (R u37 Z2278 37) 46),(R Z6501 u104 104),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨Z3193,Z7389,Z3193,Z3193⟩⟩,⟨⟨(R Z484 u14 14),(R Z4308 u84 84),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R Z1494 u85 85),(R Z5146 u14 14),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2558,(R Z6687 u128 128),Z2558,Z2558⟩,⟨Z3385,(R Z7762 u128 128),Z3385,Z3385⟩⟩,⟨⟨(R u16 Z731 16),Z4490,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u91 Z1598 91),Z5570,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2779 u38 38),(R (R Z7015 u104 104) u128 128),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3616⟩,⟨⟨(R u21 Z1044 21),Z4644,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1904 101),Z6129,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u121 Z2944 121),(R Z7180 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3829⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u84 84) u100 100),(R Z4160 u14 14),(R (R (R u68 Z193 68) u84 84) u100 100),(R (R (R u68 Z193 68) u84 84) u100 100)⟩,⟨Z1357,(R Z4886 u8 8),Z1357,Z1357⟩,⟨(R u46 (R (R Z2354 u14 14) u38 38) 46),(R Z6538 u104 104),(R u46 (R (R Z2354 u14 14) u38 38) 46),(R u46 (R (R Z2354 u14 14) u38 38) 46)⟩,⟨(R Z3259 u128 128),(R Z7530 u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u27 Z531 27),Z4356,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1522,(R Z5187 u14 14),Z1522,Z1522⟩,⟨Z2586,Z6899,Z2586,Z2586⟩,⟨Z3447,(R (R Z7811 u104 104) u128 128),Z3447,Z3447⟩⟩,⟨⟨(R u16 Z783 16),Z4528,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5819,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2810,(R Z7052 u128 128),Z2810,Z2810⟩,Z3668⟩,⟨⟨Z1112,Z4678,Z1112,Z1112⟩,⟨(R (R Z2037 u8 8) u38 38),Z6162,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 Z2976 121),Z7248,(R u121 Z2976 121),(R u121 Z2976 121)⟩,Z3863⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30836 ok30836)
