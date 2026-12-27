import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s31948 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 13087653934) (lf 155655) (lf 155655)) (node (lf 15503532199) (lf 139654620758136) (lf 15503532199) (lf 15503532199)) (node (lf 127557309112456) (lf 103366105989132) (lf 127557309112456) (lf 127557309112456)) (node (lf 558507933760831588) (lf 9445624763136495632410) (lf 558507933760831588) (lf 558507933760831588))) (node (node (lf 1171471) (lf 95666840666158) (lf 1171471) (lf 1171471)) (node (lf 131404458745999) (lf 1026930676673052700) (lf 131404458745999) (lf 131404458745999)) (node (lf 8053850198) (lf 1071978769118249054) (lf 8053850198) (lf 8053850198)) (node (lf 8121131109) (lf 8707755018878469062716) (lf 8121131109) (lf 8121131109))) (node (node (lf 8043618172539944263818) (lf 1135043458626453624) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12416622745) (lf 8412580083304722071596) (lf 12416622745) (lf 12416622745)) (node (lf 1843297) (lf 990869989521211404) (lf 1843297) (lf 1843297)) (lf 139105067180253)) (node (node (lf 8191210140077751713934) (lf 136350985551916) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9298023808194401697948) (lf 125358554284132) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1099008067021611172) (lf 1153043558988234764) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 141304224751809))) (node (node (node (lf 1335443) (lf 15436177510) (lf 1335443) (lf 1335443)) (node (lf 128104447402149) (lf 9371720692151699734552) (lf 128104447402149) (lf 128104447402149)) (node (lf 7449731143) (lf 135805524606988) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574767) (lf 7674584212968361459744) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161240211) (lf 109964048818240) (lf 14161240211) (lf 14161240211)) (node (lf 61575738523688) (lf 900822190659158046) (lf 61575738523688) (lf 61575738523688)) (node (lf 14967070875) (lf 990866690986311688) (lf 14967070875) (lf 14967070875)) (node (lf 991351) (lf 8560280150977884684358) (lf 991351) (lf 991351))) (node (node (lf 6241394717) (lf 138548666662936) (lf 6241394717) (lf 6241394717)) (node (lf 138001528610971) (lf 1008900882047959084) (lf 138001528610971) (lf 138001528610971)) (node (lf 70925010313249) (lf 1153006175592333324) (lf 70925010313249) (lf 70925010313249)) (lf 9445872510601273245884)) (node (node (lf 123708011454621) (lf 138550545711156) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114325179) (lf 136353669906544) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266164902) (lf 8707583856803861233678) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391797))) (node (node (node (lf 10134560903) (lf 878296495806578716) (lf 10134560903) (lf 10134560903)) (node (lf 58278008946722) (lf 7084306414808068325404) (lf 58278008946722) (lf 58278008946722)) (node (lf 15034097864) (lf 806234503990509600) (lf 15034097864) (lf 15034097864)) (node (lf 70926084202601) (lf 8560226086891635212320) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 14429708439) (lf 136352864755832) (lf 14429708439) (lf 14429708439)) (node (lf 9002857885867424759972) (lf 1008916278968844328) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709890928797) (lf 7674539163777948139528) (lf 123709890928797) (lf 123709890928797)) (node (lf 1153058410315284712) (lf 8781641085360360095824) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 120958896832669) (lf 139648446742556) (lf 120958896832669) (lf 120958896832669)) (node (lf 68723570860061) (lf 7084387492795500675124) (lf 68723570860061) (lf 68723570860061)) (node (lf 1013431976714698912) (lf 1062939679260966924) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 9445881521099733975230)) (node (node (lf 55528894341157) (lf 138551351017536) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197728441) (lf 9150621013826612281444) (lf 141300197728441) (lf 141300197728441)) (node (lf 128108608659657) (lf 8781541969884674048014) (lf 128108608659657) (lf 128108608659657)) (lf 3539301))) (node (node (node (lf 92919001325701) (lf 837761898996252712) (lf 92919001325701) (lf 92919001325701)) (node (lf 7315365933) (lf 7084360458003596869660) (lf 7315365933) (lf 7315365933)) (node (lf 6376054855) (lf 1112511167039520838) (lf 6376054855) (lf 6376054855)) (node (lf 2023669) (lf 7305757420083579682852) (lf 2023669) (lf 2023669))) (node (node (lf 32437673631771) (lf 1117015862219309152) (lf 32437673631771) (lf 32437673631771)) (node (lf 1368215) (lf 9150611973642008690728) (lf 1368215) (lf 1368215)) (node (lf 4649011904371877396558) (lf 8560280116893024223240) (lf 4649011904371877396558) (lf 4649011904371877396558)) (node (lf 17114816699) (lf 8781695135152958406748) (lf 17114816699) (lf 17114816699))) (node (node (lf 88521357582479) (lf 123156577386536) (lf 88521357582479) (lf 88521357582479)) (node (lf 103916399665309) (lf 116561118363712) (lf 103916399665309) (lf 103916399665309)) (node (lf 7047258149) (lf 1071965570347876364) (lf 7047258149) (lf 7047258149)) (lf 70926889590849)) (node (node (lf 99517413499013) (lf 16913170556) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023060679) (lf 999897532694511624) (lf 127008023060679) (lf 127008023060679)) (node (lf 893035) (lf 9445795893325266255886) (lf 893035) (lf 893035)) (lf 3416479)))) (node (node (node (node (lf 1106053) (lf 13087752250) (lf 1106053) (lf 1106053)) (node (lf 15503581351) (lf 954848893110288408) (lf 15503581351) (lf 15503581351)) (node (lf 7114276942) (lf 114361222430732) (lf 7114276942) (lf 7114276942)) (node (lf 139104127639781) (lf 8781587012478017601562) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 42884040736783) (lf 116561320247348) (lf 42884040736783) (lf 42884040736783)) (node (lf 130854635823246) (lf 1008922875233304604) (lf 130854635823246) (lf 130854635823246)) (node (lf 1794139) (lf 1153049059969204328) (lf 1794139) (lf 1794139)) (node (lf 7852564533) (lf 8781587031169715273788) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214830107) (lf 92369177608216) (lf 2214830107) (lf 2214830107)) (node (lf 16711688377) (lf 1008916279237279788) (lf 16711688377) (lf 16711688377)) (node (lf 53332690051105) (lf 1071934784021839884) (lf 53332690051105) (lf 53332690051105)) (lf 141304224719069)) (node (node (lf 288248520107065368) (lf 105564793733166) (lf 288248520107065368) (lf 288248520107065368)) (node (lf 4362592315) (lf 123158725001312) (lf 4362592315) (lf 4362592315)) (node (lf 108203214782563847118798886) (lf 1071986461069115404) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 1157564759124410560))) (node (node (node (lf 11074084997) (lf 16644137080) (lf 11074084997) (lf 11074084997)) (node (lf 128104447385737) (lf 116561655562264) (lf 128104447385737) (lf 128104447385737)) (node (lf 7449731087) (lf 140754065293324) (lf 7449731087) (lf 7449731087)) (node (lf 4649083970762813587502) (lf 8117414157129253093408) (lf 4649083970762813587502) (lf 4649083970762813587502))) (node (node (lf 3489857554) (lf 1026927930309902400) (lf 3489857554) (lf 3489857554)) (node (lf 417827) (lf 954857690277183528) (lf 417827) (lf 417827)) (node (lf 1810525) (lf 1071931485486940168) (lf 1810525) (lf 1810525)) (node (lf 2040055) (lf 8560289158177139441734) (lf 2040055) (lf 2040055))) (node (node (lf 4093878285) (lf 94568469331996) (lf 4093878285) (lf 4093878285)) (node (lf 1126003273486450842) (lf 1135001672419770412) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 70925010214945) (lf 936836688792256524) (lf 70925010214945) (lf 70925010214945)) (lf 115457138711704186634616894)) (node (node (lf 8265006124671624773784) (lf 123157785346106) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1581121) (lf 1144052858045317244) (lf 1581121) (lf 1581121)) (node (lf 66527500755045) (lf 8117306060842591354894) (lf 66527500755045) (lf 66527500755045)) (lf 3408183))) (node (node (node (lf 11208351879) (lf 864776899690758172) (lf 11208351879) (lf 11208351879)) (node (lf 499757) (lf 6641602571436743295004) (lf 499757) (lf 499757)) (node (lf 14698602707) (lf 1153019921635999776) (lf 14698602707) (lf 14698602707)) (node (lf 8657969263) (lf 8191345248612301635616) (lf 8657969263) (lf 8657969263))) (node (node (lf 2214797321) (lf 14228217968) (lf 2214797321) (lf 2214797321)) (node (lf 93696104730989123072213014) (lf 1117002670025932840) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1008927827197329564) (lf 7674584199774221926408) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1153058410315186360) (lf 8781650092559614853200) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 34636831121423) (lf 14228373534) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738221912093) (lf 9298023803242437673012) (lf 35738221912093) (lf 35738221912093)) (node (lf 1153045214430625952) (lf 936852081955274764) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 70927023841401)) (node (node (lf 450388552992464930) (lf 15302459492) (lf 450388552992464930) (lf 450388552992464930)) (node (lf 1153027620231151800) (lf 1144050653250650224) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 128108608430249) (lf 8707800029585975410702) (lf 128108608430249) (lf 128108608430249)) (lf 3441009))) (node (node (node (lf 756688309476966532) (lf 1116999921246863400) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130304812884133) (lf 9297969746852769595420) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609976631447) (lf 999913478498795600) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007219) (lf 8191246171619522560036) (lf 2007219) (lf 2007219))) (node (node (lf 405340461017030674) (lf 125357412712548) (lf 405340461017030674) (lf 405340461017030674)) (node (lf 1515577) (lf 783720900679024684) (lf 1515577) (lf 1515577)) (node (lf 140202833862875) (lf 8707863076682223829000) (lf 140202833862875) (lf 140202833862875)) (node (lf 2072701) (lf 9445777922907221852254) (lf 2072701) (lf 2072701))) (node (node (lf 122608365609119) (lf 136350717116456) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557138605) (lf 1008911877164236864) (lf 106115557138605) (lf 106115557138605)) (node (lf 107598678076773038304280612) (lf 1044949469739221004) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 70926621089889)) (node (node (lf 6641602578041397330052) (lf 139652339056726) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 963880284776317062) (lf 1153019920025387016) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1007723) (lf 8191075029336124031002) (lf 1007723) (lf 1007723)) (lf 3359103)))) (node (node (node (node (lf 1597573) (lf 1638595) (lf 1597573) (lf 1597573)) (node (lf 2751782921) (lf 900814493674995736) (lf 2751782921) (lf 2751782921)) (node (lf 1794187) (lf 135804450734092) (lf 1794187) (lf 1794187)) (node (lf 138554371817700) (lf 9445723842328297963546) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 95668115988618) (lf 107214464221236) (lf 95668115988618) (lf 95668115988618)) (node (lf 4362461225) (lf 1026906484464451612) (lf 4362461225) (lf 4362461225)) (node (lf 6241869851) (lf 1153057310131617900) (lf 6241869851) (lf 6241869851)) (node (lf 16712114357) (lf 8781641074365243818044) (lf 16712114357) (lf 16712114357))) (node (node (lf 1946378253) (lf 105563317338136) (lf 1946378253) (lf 1946378253)) (node (lf 9150449853405299277976) (lf 1117002670294368300) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 70925010329681) (lf 846761396367736844) (lf 70925010329681) (lf 70925010329681)) (lf 139104664527069)) (node (node (lf 88521357631641) (lf 126455514972206) (lf 88521357631641) (lf 88521357631641)) (node (lf 8523341871) (lf 126457259884646) (lf 8523341871) (lf 8523341871)) (node (lf 131407277777095) (lf 6051225688587089690638) (lf 131407277777095) (lf 131407277777095)) (lf 1157563659344150720))) (node (node (node (lf 1543577607) (lf 17047249022) (lf 1543577607) (lf 1543577607)) (node (lf 1044928033423917192) (lf 116558434009112) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6443114574) (lf 1071955127135223822) (lf 6443114574) (lf 6443114574)) (node (lf 139654017663206) (lf 7674737335355692335136) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 2080563219) (lf 1116998270033264704) (lf 2080563219) (lf 2080563219)) (node (lf 1466515) (lf 900818892795314216) (lf 1466515) (lf 1466515)) (node (lf 558499136593936412) (lf 7674485120582419595272) (lf 558499136593936412) (lf 558499136593936412)) (node (lf 2039929) (lf 8707908146763358076998) (lf 2039929) (lf 2039929))) (node (node (lf 103914654638235) (lf 105563585773596) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738222026797) (lf 1008916279371497518) (lf 35738222026797) (lf 35738222026797)) (node (lf 141302345490641) (lf 1062937480237678604) (lf 141302345490641) (lf 141302345490641)) (lf 141304358887615)) (node (node (lf 1335331) (lf 13423345728) (lf 1335331) (lf 1335331)) (node (lf 70922862567457) (lf 1117010363386036310) (lf 70922862567457) (lf 70922862567457)) (node (lf 66527500754985) (lf 8117414147233648443406) (lf 66527500754985) (lf 66527500754985)) (lf 3522875))) (node (node (node (lf 7305658333200028598407) (lf 107212853608476) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3020201997) (lf 8486276978811053899804) (lf 3020201997) (lf 3020201997)) (node (lf 134155184283858) (lf 1044933530847346724) (lf 134155184283858) (lf 134155184283858)) (node (lf 7584194641) (lf 9445723845626832846880) (lf 7584194641) (lf 7584194641))) (node (node (lf 88520954929289) (lf 138552693776508) (lf 88520954929289) (lf 88520954929289)) (node (lf 1515671) (lf 116559507750952) (lf 1515671) (lf 1515671)) (node (lf 1826911) (lf 9445471630853560107016) (lf 1826911) (lf 1826911)) (node (lf 8523833403) (lf 8781713142954398154832) (lf 8523833403) (lf 8523833403))) (node (node (lf 52228882882575) (lf 136350046027806) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723570810925) (lf 1135017069743407162) (lf 68723570810925) (lf 68723570810925)) (node (lf 15772459235) (lf 1062952873400696844) (lf 15772459235) (lf 15772459235)) (lf 70927023808625)) (node (node (lf 99517413499043) (lf 16913072252) (lf 99517413499043) (lf 99517413499043)) (node (lf 1153027620096901280) (lf 74774776741896) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 136904835670185) (lf 8707854072781503954958) (lf 136904835670185) (lf 136904835670185)) (lf 3539315))) (node (node (node (lf 900812294652502150) (lf 109962706640940) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 15839232173) (lf 837755300114546716) (lf 15839232173) (lf 15839232173)) (node (lf 1108007568553951382) (lf 1062963873282097232) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056403) (lf 8707854084876131860516) (lf 2056403) (lf 2056403))) (node (node (lf 120407194837147) (lf 126456924340326) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120639541) (lf 954862088592195628) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862815) (lf 9445795890026731372552) (lf 140202833862815) (lf 140202833862815)) (node (lf 68726792364093) (lf 9445795942803289505896) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 122608365592731) (lf 105564659515436) (lf 122608365592731) (lf 122608365592731)) (node (lf 139101174472877) (lf 1026926275673751616) (lf 139101174472877) (lf 139101174472877)) (node (lf 134706081112293) (lf 999920069864292364) (lf 134706081112293) (lf 134706081112293)) (lf 4759827490548327645248)) (node (node (lf 8412526040113556504708) (lf 139653010145376) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912455614601) (lf 135799215603724) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943843) (lf 7674584209669826576410) (lf 16040943843) (lf 16040943843)) (lf 13087473688)))) (node (node (node (node (lf 1597575) (lf 15033524320) (lf 1597575) (lf 1597575)) (node (lf 57727112224777) (lf 8412490000317058220056) (lf 57727112224777) (lf 57727112224777)) (node (lf 6376005711) (lf 127555362160652) (lf 6376005711) (lf 6376005711)) (node (lf 138554371768492) (lf 9445732849527552720922) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 221203) (lf 878307492936286266) (lf 221203) (lf 221203)) (node (lf 7583670313) (lf 9298275991627431346204) (lf 7583670313) (lf 7583670313)) (node (lf 16846135515) (lf 738665108095467528) (lf 16846135515) (lf 16846135515)) (node (lf 16443547861) (lf 8560226107782356140102) (lf 16443547861) (lf 16443547861))) (node (node (lf 51129237069837) (lf 125354526933016) (lf 51129237069837) (lf 51129237069837)) (node (lf 94905178124558541550665754) (lf 116559776186412) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8657838173) (lf 999883785980035084) (lf 8657838173) (lf 8657838173)) (lf 9445872513900345131196)) (node (node (lf 123705863954585) (lf 105565196386356) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575583) (lf 1008923978503028822) (lf 12953575583) (lf 12953575583)) (node (lf 131407143297191) (lf 6051252710184853962766) (lf 131407143297191) (lf 131407143297191)) (lf 3490079))) (node (node (node (lf 4764852231) (lf 107212585173016) (lf 4764852231) (lf 4764852231)) (node (lf 7181131811) (lf 9298167903037351002136) (lf 7181131811) (lf 7181131811)) (node (lf 15034097864) (lf 936847139119169562) (lf 15034097864) (lf 15034097864)) (node (lf 1144045712696983726) (lf 8707755003485306273824) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14429659287) (lf 1144019867797536832) (lf 14429659287) (lf 14429659287)) (node (lf 103916265447589) (lf 837761897184313384) (lf 103916265447589) (lf 103916265447589)) (node (lf 139103322218715) (lf 8707502788712033533960) (lf 139103322218715) (lf 139103322218715)) (node (lf 113643749955258445950943288) (lf 9445804931310846591046) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 103364831715482) (lf 125354795368476) (lf 103364831715482) (lf 103364831715482)) (node (lf 33539064504349) (lf 1135023666007867438) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709890896033) (lf 936838887815544844) (lf 123709890896033) (lf 123709890896033)) (lf 140204578693311)) (node (node (lf 15235063971) (lf 125357211287616) (lf 15235063971) (lf 15235063971)) (node (lf 106115691421857) (lf 1144037459111051360) (lf 106115691421857) (lf 106115691421857)) (node (lf 66528037642281) (lf 9445579720543152078862) (lf 66528037642281) (lf 66528037642281)) (lf 3408215))) (node (node (node (lf 21991843241990) (lf 1135014318951071772) (lf 21991843241990) (lf 21991843241990)) (node (lf 4094009381) (lf 7084333436405832597532) (lf 4094009381) (lf 4094009381)) (node (lf 134155184283858) (lf 1071960077420576828) (lf 134155184283858) (lf 134155184283858)) (node (lf 8657969233) (lf 8781695102167609573408) (lf 8657969233) (lf 8657969233))) (node (node (lf 101165338640520) (lf 117660831318102) (lf 101165338640520) (lf 101165338640520)) (node (lf 1466519) (lf 1008898683024703528) (lf 1466519) (lf 1466519)) (node (lf 69825498701855) (lf 8707800026287440527368) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980599003) (lf 8707863122861712195676) (lf 16980599003) (lf 16980599003))) (node (node (lf 88521357615255) (lf 95668786282536) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557187765) (lf 1008916280579457088) (lf 106115557187765) (lf 106115557187765)) (node (lf 8634112179769926238370) (lf 990900775847247884) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70927023743041)) (node (node (lf 95119098552453) (lf 15302557796) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630279) (lf 891811141637423112) (lf 1630279) (lf 1630279)) (node (lf 1117020816129196200) (lf 9445732842930482954254) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3449251))) (node (node (node (lf 229389) (lf 107213927350316) (lf 229389) (lf 229389)) (node (lf 909359) (lf 8265006121918684200988) (lf 909359) (lf 909359)) (node (lf 8120967255) (lf 1153035865829670992) (lf 8120967255) (lf 8120967255)) (node (lf 1728691) (lf 9445795905419894161444) (lf 1728691) (lf 1728691))) (node (node (lf 102815008776339) (lf 136352529055856) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120639529) (lf 837764096207568940) (lf 8120639529) (lf 8120639529)) (node (lf 1008928926708973726) (lf 738668406630367244) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 114852675792889672121417788)) (node (node (lf 8191075032088930599054) (lf 123156845821996) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139100905971869) (lf 9298276011418640646208) (lf 139100905971869) (lf 139100905971869)) (node (lf 1099008067021611234) (lf 1153042459476590604) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 141304358969569)) (node (node (lf 6912598055) (lf 16643981424) (lf 6912598055) (lf 6912598055)) (node (lf 114362699792520) (lf 98417028366348) (lf 114362699792520) (lf 114362699792520)) (node (lf 68727060930661) (lf 7674737332057157451802) (lf 68727060930661) (lf 68727060930661)) (lf 11275427880))))) (node (node (node (node (node (lf 286727) (lf 12080734260) (lf 286727) (lf 286727)) (node (lf 11745419427) (lf 139654889193596) (lf 11745419427) (lf 11745419427)) (node (lf 745551) (lf 108863664209932) (lf 745551) (lf 745551)) (node (lf 504463088763568172) (lf 8117504225823265783834) (lf 504463088763568172) (lf 504463088763568172))) (node (node (lf 25290780827654) (lf 837768496066019380) (lf 25290780827654) (lf 25290780827654)) (node (lf 104465350049934) (lf 109961632677916) (lf 104465350049934) (lf 104465350049934)) (node (lf 6443155480) (lf 1153057309192093790) (lf 6443155480) (lf 6443155480)) (node (lf 8121131061) (lf 8117504244514963456060) (lf 8121131061) (lf 8121131061))) (node (node (lf 8043618171440365453450) (lf 1144050654123114616) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711622837) (lf 864785693971841068) (lf 16711622837) (lf 16711622837)) (node (lf 6510338141) (lf 999877188910170124) (lf 6510338141) (lf 6510338141)) (lf 139105067180221)) (node (node (lf 1318945) (lf 138550008840236) (lf 1318945) (lf 1318945)) (node (lf 9298023808194401632412) (lf 14228717680) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1892455) (lf 1062977062656868364) (lf 1892455) (lf 1892455)) (lf 141304224555201))) (node (node (node (lf 1597587) (lf 15436636262) (lf 1597587) (lf 1597587)) (node (lf 128104447402121) (lf 900815593186639896) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302181903) (lf 130853897093132) (lf 5302181903) (lf 5302181903)) (node (lf 69826438324327) (lf 8117306070738196004896) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 945853788618670227) (lf 116561118584896) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 61576946499628) (lf 109961766895646) (lf 61576946499628) (lf 61576946499628)) (node (lf 14698569883) (lf 999873890375270408) (lf 14698569883) (lf 14698569883)) (node (lf 1040503) (lf 8707854103567829532742) (lf 1040503) (lf 1040503))) (node (node (lf 33537319477261) (lf 139648178307096) (lf 33537319477261) (lf 33537319477261)) (node (lf 855787295844221082) (lf 9150611975841031946284) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8657838161) (lf 738678302235164684) (lf 8657838161) (lf 8657838161)) (lf 2089087)) (node (node (lf 123708011454617) (lf 105565599039546) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819226783) (lf 138552693194864) (lf 12819226783) (lf 12819226783)) (node (lf 9076870067985174806694) (lf 8781370833098833657870) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473717))) (node (node (node (lf 11208302727) (lf 810733704162213916) (lf 11208302727) (lf 11208302727)) (node (lf 58278008963106) (lf 8412471988117571960860) (lf 58278008963106) (lf 58278008963106)) (node (lf 49483795292178) (lf 1112497970349654048) (lf 49483795292178) (lf 49483795292178)) (node (lf 62129856913489) (lf 8707800039481580060704) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14429642887) (lf 139651400097918) (lf 14429642887) (lf 14429642887)) (node (lf 1098981675520925874) (lf 1026930677478359080) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 139103322218653) (lf 8191047997842755108872) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445854497302812360888) (lf 9445723872015111913552) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1302559) (lf 92369580261406) (lf 1302559) (lf 1302559)) (node (lf 35738221977645) (lf 900822192135553076) (lf 35738221977645) (lf 35738221977645)) (node (lf 1153045214564941984) (lf 1071946878649925644) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 9445881518900173848766)) (node (node (lf 234211372563734562) (lf 139650862661696) (lf 234211372563734562) (lf 234211372563734562)) (node (lf 141300197728417) (lf 1117018059967430756) (lf 141300197728417) (lf 141300197728417)) (node (lf 128108608659625) (lf 9445624756539425865742) (lf 128108608659625) (lf 128108608659625)) (lf 3408231))) (node (node (node (lf 110511187370117) (lf 1026927928699289640) (lf 110511187370117) (lf 110511187370117)) (node (lf 7315234829) (lf 900818891990007836) (lf 7315234829) (lf 7315234829)) (node (lf 5839052823) (lf 1112516664597741638) (lf 5839052823) (lf 5839052823)) (node (lf 2056437) (lf 8707709969688055742500) (lf 2056437) (lf 2056437))) (node (node (lf 32437673615379) (lf 1135030264486920288) (lf 32437673615379) (lf 32437673615379)) (node (lf 2023591) (lf 1035920280788975656) (lf 2023591) (lf 2023591)) (node (lf 3542202753600629358622) (lf 8707854069482969071624) (lf 3542202753600629358622) (lf 3542202753600629358622)) (node (lf 16846250171) (lf 9445777921807710224476) (lf 16846250171) (lf 16846250171))) (node (node (lf 122606352326807) (lf 125355600674856) (lf 122606352326807) (lf 122606352326807)) (node (lf 139100906021045) (lf 1117009268706312256) (lf 139100906021045) (lf 139100906021045)) (node (lf 7852630117) (lf 1153030364848504844) (lf 7852630117) (lf 7852630117)) (lf 70926889525345)) (node (node (lf 125906229502117) (lf 17047388286) (lf 125906229502117) (lf 125906229502117)) (node (lf 127007083520135) (lf 1044933528968298504) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449960547) (lf 6936696432321592819738) (lf 7449960547) (lf 7449960547)) (lf 3441021)))) (node (node (node (node (lf 1138821) (lf 12886040640) (lf 1138821) (lf 1138821)) (node (lf 15503515783) (lf 6346391613663047041048) (lf 15503515783) (lf 15503515783)) (node (lf 1794243) (lf 114357195898892) (lf 1794243) (lf 1794243)) (node (lf 130307900350637) (lf 9445669799132769419290) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 351306061715726342) (lf 1026927929504596020) (lf 351306061715726342) (lf 351306061715726342)) (node (lf 1071961176664227982) (lf 1008892085954936860) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6376104027) (lf 1153057309863182440) (lf 6376104027) (lf 6376104027)) (node (lf 16980582645) (lf 9445669817824467091516) (lf 16980582645) (lf 16980582645))) (node (node (lf 18143888236557) (lf 94568200896536) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416524441) (lf 1026930677746794540) (lf 12416524441) (lf 12416524441)) (node (lf 6510338129) (lf 1152999578522468364) (lf 6510338129) (lf 6510338129)) (lf 141304224653533)) (node (node (lf 432363708182921240) (lf 13423198254) (lf 432363708182921240) (lf 432363708182921240)) (node (lf 8523358271) (lf 1135030264822464608) (lf 8523358271) (lf 8523358271)) (node (lf 108203214782563847118569510) (lf 1153051255569743884) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 9482770506747171569856))) (node (node (node (lf 11006967941) (lf 16644595832) (lf 11006967941) (lf 11006967941)) (node (lf 128105521160329) (lf 963886878691082264) (lf 128105521160329) (lf 128105521160329)) (node (lf 1712209) (lf 806232303759261710) (lf 1712209) (lf 1712209)) (node (lf 131407411994799) (lf 8191201133424225517600) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3489890322) (lf 1035935129564659776) (lf 3489890322) (lf 3489890322)) (node (lf 1482931) (lf 774711502401011752) (lf 1482931) (lf 1482931)) (node (lf 68725987057693) (lf 1152996279987568648) (lf 68725987057693) (lf 68725987057693)) (node (lf 2089207) (lf 8707863110767084290118) (lf 2089207) (lf 2089207))) (node (node (lf 6241361933) (lf 95667980976156) (lf 6241361933) (lf 6241361933)) (node (lf 1126004372998078618) (lf 1144008871808729132) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025212113) (lf 990879885126008844) (lf 123710025212113) (lf 123710025212113)) (lf 141304358985967)) (node (node (lf 1008911880453079196) (lf 12483166266) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4362592289) (lf 1008923971792142422) (lf 4362592289) (lf 4362592289)) (node (lf 57731273498665) (lf 8707601871202370748430) (lf 57731273498665) (lf 57731273498665)) (lf 3522871))) (node (node (node (lf 13355835527) (lf 116558702665756) (lf 13355835527) (lf 13355835527)) (node (lf 368653) (lf 6862963500321660567580) (lf 368653) (lf 368653)) (node (lf 14430134419) (lf 1153057305031344160) (lf 14430134419) (lf 14430134419)) (node (lf 7584211025) (lf 8560280130087163756576) (lf 7584211025) (lf 7584211025))) (node (node (lf 270361) (lf 14228676720) (lf 270361) (lf 270361)) (node (lf 1515699) (lf 1135017068535447592) (lf 1515699) (lf 1515699)) (node (lf 1135030266232520860) (lf 8117306057544056471560) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056315) (lf 9445732879214366670928) (lf 2056315) (lf 2056315))) (node (node (lf 52229017165839) (lf 117658348077086) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723839311917) (lf 116561655791668) (lf 68723839311917) (lf 68723839311917)) (node (lf 6913040483) (lf 990895278289027084) (lf 6913040483) (lf 6913040483)) (lf 70927023841393)) (node (node (lf 450388552992489509) (lf 15436677222) (lf 450388552992489509) (lf 450388552992489509)) (node (lf 9445602264933595545760) (lf 1144052852273938544) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136904835899593) (lf 8781587005880947834894) (lf 136904835899593) (lf 136904835899593)) (lf 3457393))) (node (node (node (lf 900803497552822404) (lf 1144021519011135528) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12617883812) (lf 7084387479601361141788) (lf 12617883812) (lf 12617883812)) (node (lf 118211661586583) (lf 1112511167710609488) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056439) (lf 8117504231320823922724) (lf 2056439) (lf 2056439))) (node (node (lf 405355854179819538) (lf 1117018065000661092) (lf 405355854179819538) (lf 405355854179819538)) (node (lf 4362543157) (lf 6862999537914772619308) (lf 4362543157) (lf 4362543157)) (node (lf 123710025195679) (lf 9445732839631948070920) (lf 123710025195679) (lf 123710025195679)) (node (lf 70926889492573) (lf 8781713150650979549278) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 87421577519247) (lf 95669054717996) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557138589) (lf 9150593972437638709312) (lf 106115557138589) (lf 106115557138589)) (node (lf 130307766132963) (lf 1062963868517138444) (lf 130307766132963) (lf 130307766132963)) (lf 70926621089857)) (node (node (lf 8412526040113757855906) (lf 15033303136) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1035937878814244998) (lf 78068748238860) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040960235) (lf 8707583863400931000346) (lf 16040960235) (lf 16040960235)) (lf 3383707)))) (node (node (node (node (lf 1138823) (lf 1736843) (lf 1138823) (lf 1138823)) (node (lf 3825541157) (lf 954857689203441688) (lf 3825541157) (lf 3825541157)) (node (lf 1925259) (lf 122057803939852) (lf 1925259) (lf 1925259)) (node (lf 130307833233580) (lf 8560289133987883630618) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 783713206178758790) (lf 1116999922052169780) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7583686697) (lf 9150611967044938924060) (lf 7583686697) (lf 7583686697)) (node (lf 6376087579) (lf 639585914816921608) (lf 6376087579) (lf 6376087579)) (node (lf 16980549861) (lf 8707863105269526151228) (lf 16980549861) (lf 16980549861))) (node (node (lf 4093878299) (lf 13423018008) (lf 4093878299) (lf 4093878299)) (node (lf 1531963) (lf 963886880033259564) (lf 1531963) (lf 1531963)) (node (lf 53332689952801) (lf 891797393312530444) (lf 53332689952801) (lf 53332689952801)) (lf 139104664527037)) (node (node (lf 106113677910173) (lf 11677859886) (lf 106113677910173) (lf 106113677910173)) (node (lf 8523341855) (lf 1117019164847833190) (lf 8523341855) (lf 8523341855)) (node (lf 131407277777063) (lf 7674539167076483022862) (lf 131407277777063) (lf 131407277777063)) (lf 3547567))) (node (node (node (lf 2617319431) (lf 878307490654584856) (lf 2617319431) (lf 2617319431)) (node (lf 1044936279962468488) (lf 1117009266021957656) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7516856398) (lf 1153019920428040206) (lf 7516856398) (lf 7516856398)) (node (lf 131407344877742) (lf 8117459193125526880288) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10268893331) (lf 1116999922857476160) (lf 10268893331) (lf 10268893331)) (node (lf 1482805) (lf 810740299420041256) (lf 1482805) (lf 1482805)) (node (lf 68175962783772) (lf 8117206978352254140424) (lf 68175962783772) (lf 68175962783772)) (node (lf 8121131113) (lf 9445777909713082318918) (lf 8121131113) (lf 8121131113))) (node (node (lf 121506840682651) (lf 13423050780) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738222026781) (lf 109962840637486) (lf 35738222026781) (lf 35738222026781)) (node (lf 123710025113761) (lf 1071944679626637324) (lf 123710025113761) (lf 123710025113761)) (lf 141304358756543)) (node (node (lf 303139) (lf 14228652096) (lf 303139) (lf 303139)) (node (lf 4362543137) (lf 1144031961552912470) (lf 4362543137) (lf 4362543137)) (node (lf 66528037642341) (lf 8191201123528620867598) (lf 66528037642341) (lf 66528037642341)) (lf 3375425))) (node (node (node (lf 1122313) (lf 1116978478823964700) (lf 1122313) (lf 1122313)) (node (lf 7315234853) (lf 774704905331245084) (lf 7315234853) (lf 7315234853)) (node (lf 14765695186) (lf 1071955128611618852) (lf 14765695186) (lf 14765695186)) (node (lf 70926084153425) (lf 8707863089876363362336) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 101715631349897) (lf 139652204945534) (lf 101715631349897) (lf 101715631349897)) (node (lf 2023609) (lf 1117009267095699496) (lf 2023609) (lf 2023609)) (node (lf 69825498701911) (lf 8117414143935113560072) (lf 69825498701911) (lf 69825498701911)) (node (lf 8255135803) (lf 9445795929609149972560) (lf 8255135803) (lf 8255135803))) (node (node (lf 52231030431759) (lf 138549069316126) (lf 52231030431759) (lf 52231030431759)) (node (lf 68723570810909) (lf 1008922877246570554) (lf 68723570810909) (lf 68723570810909)) (node (lf 15772475619) (lf 1071960072789655564) (lf 15772475619) (lf 15772475619)) (lf 70927023808609)) (node (node (lf 125905692565667) (lf 17047289982) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630403) (lf 135798812934152) (lf 1630403) (lf 1630403)) (node (lf 1117020816129425608) (lf 8781641049076476379150) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3375481))) (node (node (node (lf 900812294652502148) (lf 1008900883859898412) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 129754989961380) (lf 9297996768450533867548) (lf 129754989961380) (lf 129754989961380)) (node (lf 1108003719927611542) (lf 1112518864292118608) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056371) (lf 9445723847825856102436) (lf 2056371) (lf 2056371))) (node (node (lf 102814874558611) (lf 1117019164512288870) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362543145) (lf 9297969755648862617644) (lf 4362543145) (lf 4362543145)) (node (lf 122610245099679) (lf 9445804897225986129928) (lf 122610245099679) (lf 122610245099679)) (lf 114852675792889672658419804)) (node (node (lf 122606218043535) (lf 13423181868) (lf 122606218043535) (lf 122606218043535)) (node (lf 139101174472861) (lf 9150620994035402981440) (lf 139101174472861) (lf 139101174472861)) (node (lf 130307766132901) (lf 1044956066809085964) (lf 130307766132901) (lf 130307766132901)) (lf 141304359002361)) (node (node (lf 8412526040113757855876) (lf 15301738596) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 128106595147913) (lf 98416625664012) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846282987) (lf 8117306067439661121562) (lf 16846282987) (lf 16846282987)) (lf 10470121500)))) (node (node (node (node (lf 1204363) (lf 15033983072) (lf 1204363) (lf 1204363)) (node (lf 7046766601) (lf 774702706307989528) (lf 7046766601) (lf 7046766601)) (node (lf 7449747535) (lf 127551335628812) (lf 7449747535) (lf 7449747535)) (node (lf 1957999) (lf 8707908122574102265882) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 102263910432826) (lf 1812127763) (lf 1812127763)) (node (lf 7583834157) (lf 9372062967922403770396) (lf 7583834157) (lf 7583834157)) (node (lf 14832853147) (lf 846751500762972168) (lf 14832853147) (lf 14832853147)) (node (lf 16443547829) (lf 8707800060372300988486) (lf 16443547829) (lf 16443547829))) (node (node (lf 51131384569883) (lf 126454038577176) (lf 51131384569883) (lf 51131384569883)) (node (lf 105016045559963) (lf 1117009267364134956) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510321697) (lf 1044919782924828684) (lf 6510321697) (lf 6510321697)) (lf 9445872513900345000124)) (node (node (lf 123708011454623) (lf 13423247412) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114341567) (lf 1026938377012543574) (lf 17114341567) (lf 17114341567)) (node (lf 9076870068535266394310) (lf 6936696425724523053070) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375401))) (node (node (node (lf 4764917767) (lf 756690508633669660) (lf 4764917767) (lf 4764917767)) (node (lf 31888924573730) (lf 1116976278525575192) (lf 31888924573730) (lf 31888924573730)) (node (lf 15034097864) (lf 990890334647713818) (lf 15034097864) (lf 15034097864)) (node (lf 62129856946281) (lf 9445624766435030515744) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671546515) (lf 14228717707) (lf 10671546515) (lf 10671546515)) (node (lf 134702591025317) (lf 900825489865179176) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709890977949) (lf 8781289765007005958152) (lf 123709890977949) (lf 123709890977949)) (node (lf 141303956283625) (lf 8191345275000580702288) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 120957017759898) (lf 10469900316) (lf 120957017759898) (lf 120957017759898)) (node (lf 68723570860085) (lf 1144030865262624814) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345474209) (lf 990882084149297164) (lf 141302345474209) (lf 141302345474209)) (lf 140203773386943)) (node (node (lf 1017911383462019235) (lf 126456722931776) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 141300197744829) (lf 9298276029010826690656) (lf 141300197744829) (lf 141300197744829)) (node (lf 504460889471877160) (lf 8117459183229922230286) (lf 504460889471877160) (lf 504460889471877160)) (lf 3514795))) (node (node (node (lf 2684551177) (lf 783713205909569566) (lf 2684551177) (lf 2684551177)) (node (lf 3020201997) (lf 954858788983521308) (lf 3020201997) (lf 3020201997)) (node (lf 16376365269) (lf 936857586157355078) (lf 16376365269) (lf 16376365269)) (node (lf 111225898279995991999184976) (lf 9445777888822361391136) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 828750302635278472) (lf 1144031966183538774) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564839) (lf 9150593959243499175976) (lf 1564839) (lf 1564839)) (node (lf 69825364451359) (lf 8781587002582412951560) (lf 69825364451359) (lf 69825364451359)) (node (lf 16980598971) (lf 8781650099156684619868) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521357615247) (lf 105564391079976) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557187757) (lf 109964048597056) (lf 106115557187757) (lf 106115557187757)) (node (lf 1876069) (lf 999907975236206604) (lf 1876069) (lf 1876069)) (lf 70927023611969)) (node (node (lf 125905692598437) (lf 15436775526) (lf 125905692598437) (lf 125905692598437)) (node (lf 56080865017927) (lf 936847137911209992) (lf 56080865017927) (lf 56080865017927)) (node (lf 1117020815994978472) (lf 8707908115977032499214) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3473785))) (node (node (node (lf 360461) (lf 1135014320024813612) (lf 360461) (lf 360461)) (node (lf 7449468943) (lf 864776897878818844) (lf 7449468943) (lf 7449468943)) (node (lf 6510272537) (lf 1044956071842349148) (lf 6510272537) (lf 6510272537)) (node (lf 9224480056518695862450) (lf 7674737350748855124028) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 120407194820755) (lf 138551552344176) (lf 120407194820755) (lf 120407194820755)) (node (lf 8120639513) (lf 9297996777246626889772) (lf 8120639513) (lf 8120639513)) (node (lf 1144037465621479582) (lf 846754799297871884) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 114852675792886373586534460)) (node (node (lf 8191210140627843104918) (lf 125355869110316) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139100905906333) (lf 9372062987713613070400) (lf 139100905906333) (lf 139100905906333)) (node (lf 1062977070778040484) (lf 1044957166320730124) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 141304358969537)) (node (node (lf 11342766243) (lf 16912449648) (lf 11342766243) (lf 11342766243)) (node (lf 1044949476249747592) (lf 87968916439052) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 62129722662957) (lf 8191246166121964421146) (lf 62129722662957) (lf 62129722662957)) (lf 13087604776))))) (node (node (node (node (node (lf 286739) (lf 13087703092) (lf 286739) (lf 286739)) (node (lf 15503515811) (lf 6346382606463792283672) (lf 15503515811) (lf 15503515811)) (node (lf 876623) (lf 135802974158860) (lf 876623) (lf 876623)) (node (lf 558507933760831532) (lf 8191291202118238208026) (lf 558507933760831532) (lf 558507933760831532))) (node (node (lf 42882966872070) (lf 878304193998700596) (lf 42882966872070) (lf 42882966872070)) (node (lf 130854635823270) (lf 1117002669220626460) (lf 130854635823270) (lf 130854635823270)) (node (lf 8053768216) (lf 1062977067421630568) (lf 8053768216) (lf 8053768216)) (node (lf 8389566565) (lf 8191291220809935880252) (lf 8389566565) (lf 8389566565))) (node (node (lf 8043618172539877081226) (lf 1144052853146370172) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953526441) (lf 9298023798844391161900) (lf 12953526441) (lf 12953526441)) (node (lf 53332690051153) (lf 1044913185854963724) (lf 53332690051153) (lf 53332690051153)) (lf 139105067049149)) (node (node (lf 35736342749213) (lf 139649520484396) (lf 35736342749213) (lf 35736342749213)) (node (lf 9298010295745849426076) (lf 136353670561912) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 61029942616135) (lf 1071984262045827084) (lf 61029942616135) (lf 61029942616135)) (lf 141303956119745))) (node (node (node (lf 1597603) (lf 1138800) (lf 1597603) (lf 1597603)) (node (lf 101716168319113) (lf 9150395792063801491480) (lf 101716168319113) (lf 101716168319113)) (node (lf 7449862223) (lf 135805658841100) (lf 7449862223) (lf 7449862223)) (node (lf 4132570630350539702318) (lf 8191093047033168429088) (lf 4132570630350539702318) (lf 4132570630350539702318))) (node (node (lf 3557007385) (lf 963877535526600768) (lf 3557007385) (lf 3557007385)) (node (lf 434227) (lf 1117009266424610846) (lf 434227) (lf 434227)) (node (lf 16846119067) (lf 1044909887320064008) (lf 16846119067) (lf 16846119067)) (node (lf 974951) (lf 8781641079862801956934) (lf 974951) (lf 974951))) (node (node (lf 51129505521677) (lf 86871887822876) (lf 51129505521677) (lf 51129505521677)) (node (lf 1126004373065261234) (lf 9298185928430976794668) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6510223393) (lf 846764694902669324) (lf 6510223393) (lf 6510223393)) (lf 70927023726687)) (node (node (lf 864779649745649816) (lf 13423296570) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 17114325167) (lf 139652204839024) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 9445453619753585475598) (lf 1908841) (lf 1908841)) (lf 3522869))) (node (node (node (lf 13355786375) (lf 837755301926486044) (lf 13355786375) (lf 13355786375)) (node (lf 1417261) (lf 756690506821730332) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 936847139521822752) (lf 14430150867) (lf 14430150867)) (node (lf 7584211049) (lf 8781587015776552484896) (lf 7584211049) (lf 7584211049))) (node (node (lf 7895918115861830975622) (lf 117661972848726) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1098979476296319140) (lf 1035937876733116456) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 139103053717661) (lf 9445426594857286320136) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153058410315284664) (lf 8560289163674697580624) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 18144022454287) (lf 94568603549726) (lf 18144022454287) (lf 18144022454287)) (node (lf 35738221977629) (lf 9297996781644673400884) (lf 35738221977629) (lf 35738221977629)) (node (lf 9445746397716005126304) (lf 1153011673150554124) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 9408965512754617893054)) (node (node (lf 450384154677518370) (lf 1736904) (lf 450384154677518370) (lf 450384154677518370)) (node (lf 141300197695649) (lf 1117019159479058534) (lf 141300197695649) (lf 141300197695649)) (node (lf 136904835915977) (lf 8117504219226196017166) (lf 136904835915977) (lf 136904835915977)) (lf 3424615))) (node (node (node (lf 110512261111941) (lf 1035935127954047016) (lf 110512261111941) (lf 110512261111941)) (node (lf 59926403915789) (lf 954862087518453788) (lf 59926403915789) (lf 59926403915789)) (node (lf 103367511432038389123694614) (lf 1153030368271532102) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007267) (lf 7674737337554715590692) (lf 2007267) (lf 2007267))) (node (node (lf 50031738740763) (lf 1144037463741677664) (lf 50031738740763) (lf 50031738740763)) (node (lf 2023575) (lf 9150620980841263448104) (lf 2023575) (lf 2023575)) (node (lf 4649011904371877330974) (lf 8781641045777941495816) (lf 4649011904371877330974) (lf 4649011904371877330974)) (node (lf 16846119099) (lf 9445804943405474496604) (lf 16846119099) (lf 16846119099))) (node (node (lf 105014166282383) (lf 126455112319016) (lf 105014166282383) (lf 105014166282383)) (node (lf 103916399599773) (lf 1135023667215827008) (lf 103916399599773) (lf 103916399599773)) (node (lf 7315693605) (lf 990906273405468684) (lf 7315693605) (lf 7315693605)) (lf 70926889525313)) (node (node (lf 125905692565637) (lf 123159664394326) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023044231) (lf 1112516660436992008) (lf 127008023044231) (lf 127008023044231)) (node (lf 8255299691) (lf 7674566195271317061658) (lf 8255299691) (lf 8255299691)) (lf 3473789)))) (node (node (node (node (lf 1204357) (lf 13087801408) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 8264898033328603856920) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925315) (lf 135803645329420) (lf 1925315) (lf 1925315)) (node (lf 139104127639725) (lf 8191345245313766752282) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 86871016292486) (lf 1035935128759353396) (lf 86871016292486) (lf 86871016292486)) (node (lf 3154485289) (lf 9150593952646429409308) (lf 3154485289) (lf 3154485289)) (node (lf 6241869907) (lf 1071986465699643500) (lf 6241869907) (lf 6241869907)) (node (lf 16712114405) (lf 8191345264005464424508) (lf 16712114405) (lf 16712114405))) (node (node (lf 33537319477275) (lf 95667712540696) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711622825) (lf 1035937877001551916) (lf 16711622825) (lf 16711622825)) (node (lf 8657838175) (lf 720660604922314764) (lf 8657838175) (lf 8657838175)) (lf 141304224653501)) (node (node (lf 3542063110672340975640) (lf 14228504622) (lf 3542063110672340975640) (lf 3542063110672340975640)) (node (lf 4228341791) (lf 125357748256868) (lf 4228341791) (lf 4228341791)) (node (lf 131407277777123) (lf 1153052355081388044) (lf 131407277777123) (lf 131407277777123)) (lf 1157564759124213952))) (node (node (node (lf 1105927) (lf 16912572540) (lf 1105927) (lf 1105927)) (node (lf 828755251310133384) (lf 1008922874964869144) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 62128917192783) (lf 936847138313863182) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203773485231) (lf 8560136014899087638560) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3489890328) (lf 105562445316160) (lf 3489890328) (lf 3489890328)) (node (lf 1532083) (lf 900815594260381736) (lf 1532083) (lf 1532083)) (node (lf 68176164135002) (lf 5682236760618164142088) (lf 68176164135002) (lf 68176164135002)) (node (lf 2023655) (lf 8781650087062056714310) (lf 2023655) (lf 2023655))) (node (node (lf 6241624093) (lf 98966515908636) (lf 6241624093) (lf 6241624093)) (node (lf 1548349) (lf 900825490267832366) (lf 1548349) (lf 1548349)) (node (lf 141302345490653) (lf 999887084514967564) (lf 141302345490653) (lf 141302345490653)) (lf 141304358985951)) (node (node (lf 1008911880453079192) (lf 136351925076026) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4362575905) (lf 1035945569556414550) (lf 4362575905) (lf 4362575905)) (node (lf 66528037642343) (lf 9445471634152094990350) (lf 66528037642343) (lf 66528037642343)) (lf 3359035))) (node (node (node (lf 13355901063) (lf 116561320050716) (lf 13355901063) (lf 13355901063)) (node (lf 892973) (lf 7084324429206577840156) (lf 892973) (lf 892973)) (node (lf 14698569875) (lf 891811143516471332) (lf 14698569875) (lf 14698569875)) (node (lf 7584194665) (lf 8707854082677108604960) (lf 7584194665) (lf 7584194665))) (node (node (lf 204809) (lf 136353670062200) (lf 204809) (lf 204809)) (node (lf 1564857) (lf 963886879764824104) (lf 1564857) (lf 1564857)) (node (lf 1135028616763703452) (lf 8191093033839028895752) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8523849851) (lf 8781695128555888640080) (lf 8523849851) (lf 8523849851))) (node (node (lf 17044242358287) (lf 123155906297886) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723839311901) (lf 1135017069340753972) (lf 68723839311901) (lf 68723839311901)) (node (lf 7181492323) (lf 999902477677985804) (lf 7181492323) (lf 7181492323)) (lf 70927023841377)) (node (node (lf 95119098552483) (lf 1638512) (lf 95119098552483) (lf 95119098552483)) (node (lf 1153027620231151776) (lf 74770213339144) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 136904835899561) (lf 8191345238716696985614) (lf 136904835899561) (lf 136904835899561)) (lf 3482023))) (node (node (node (lf 900812293645844612) (lf 837764098019508268) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 129754989961380) (lf 900822190524940316) (lf 129754989961380) (lf 129754989961380)) (node (lf 122609976533143) (lf 1044949474772582480) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023635) (lf 8191291207615796346916) (lf 2023635) (lf 2023635))) (node (node (lf 87421711769747) (lf 1135032463510175844) (lf 87421711769747) (lf 87421711769747)) (node (lf 3825639465) (lf 7084360466799689891884) (lf 3825639465) (lf 3825639465)) (node (lf 140202833862871) (lf 8781695088973470040072) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889492541) (lf 9445795937305731367006) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 105014032031887) (lf 98967589650476) (lf 105014032031887) (lf 105014032031887)) (node (lf 139101174472885) (lf 9298167925027583557696) (lf 139101174472885) (lf 139101174472885)) (node (lf 128108474425509) (lf 1071971067906097164) (lf 128108474425509) (lf 128108474425509)) (lf 70926620958785)) (node (node (lf 8412490009117514285188) (lf 136354475212896) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035945575395639430) (lf 98415820259340) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726115) (lf 6936714446720102334490) (lf 15906726115) (lf 15906726115)) (lf 3408255)))) (node (node (node (node (lf 1204359) (lf 1736899) (lf 1204359) (lf 1204359)) (node (lf 2751766537) (lf 7895981166252251250712) (lf 2751766537) (lf 2751766537)) (node (lf 128657491771530) (lf 135804584968204) (lf 128657491771530) (lf 128657491771530)) (node (lf 138554371817644) (lf 8707863086577828479002) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 1204243) (lf 1144021519816441908) (lf 1204243) (lf 1204243)) (node (lf 7583834159) (lf 1116978477548830748) (lf 7583834159) (lf 7583834159)) (node (lf 14967087323) (lf 693629111150673928) (lf 14967087323) (lf 14967087323)) (node (lf 16980549845) (lf 8117504250012521594950) (lf 16980549845) (lf 16980549845))) (node (node (lf 6241361947) (lf 14228324376) (lf 6241361947) (lf 6241361947)) (node (lf 4094124059) (lf 1008922876307046444) (lf 4094124059) (lf 4094124059)) (node (lf 70925010329633) (lf 936833390257324044) (lf 70925010329633) (lf 70925010329633)) (lf 139104664395965)) (node (node (lf 123705863954589) (lf 136351119769646) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953575611) (lf 136352864600176) (lf 12953575611) (lf 12953575611)) (node (lf 128108608413863) (lf 8707556835206096961550) (lf 128108608413863) (lf 128108608413863)) (lf 3383707))) (node (node (node (lf 4764803079) (lf 116561320017944) (lf 4764803079) (lf 4764803079)) (node (lf 1044936279962452104) (lf 1008889886931681304) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 61579094270030) (lf 1153057303823384590) (lf 61579094270030) (lf 61579094270030)) (node (lf 139654017663150) (lf 8191246169420499304480) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 10671562903) (lf 1135012668542779456) (lf 10671562903) (lf 10671562903)) (node (lf 4094074917) (lf 900822191330246696) (lf 4094074917) (lf 4094074917)) (node (lf 68176164134940) (lf 8190993954647226564616) (lf 68176164134940) (lf 68176164134940)) (node (lf 8658034793) (lf 8781713137456840015942) (lf 8658034793) (lf 8658034793))) (node (node (lf 121508719730843) (lf 14228357148) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311931) (lf 1008922876441264174) (lf 68723839311931) (lf 68723839311931)) (node (lf 141302345490593) (lf 1153009474127265804) (lf 141302345490593) (lf 141302345490593)) (lf 140204578824415)) (node (node (lf 319523) (lf 117660629778496) (lf 319523) (lf 319523)) (node (lf 8657575969) (lf 1117015860944175200) (lf 8657575969) (lf 8657575969)) (node (lf 62129454227497) (lf 8707709957593427836942) (lf 62129454227497) (lf 62129454227497)) (lf 3522881))) (node (node (node (lf 1610686470) (lf 1116999920441557020) (lf 1610686470) (lf 1610686470)) (node (lf 4094009357) (lf 9150359765465805717532) (lf 4094009357) (lf 4094009357)) (node (lf 134155184283858) (lf 1153019921904435236) (lf 134155184283858) (lf 134155184283858)) (node (lf 8657969257) (lf 9445732852826087604256) (lf 8657969257) (lf 8657969257))) (node (node (lf 87971199107208) (lf 1035945575126450262) (lf 87971199107208) (lf 87971199107208)) (node (lf 1564851) (lf 8265105207707556298792) (lf 1564851) (lf 1564851)) (node (lf 53332690001951) (lf 8117459179931387346952) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114833147) (lf 9445804936808404729936) (lf 17114833147) (lf 17114833147))) (node (node (lf 86441664369572614550798358) (lf 139648580960286) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723570745373) (lf 1117009268303659066) (lf 68723570745373) (lf 68723570745373)) (node (lf 15504007331) (lf 1153024867290284044) (lf 15504007331) (lf 15504007331)) (lf 70927023808577)) (node (node (lf 125906229436579) (lf 14363033686) (lf 125906229436579) (lf 125906229436579)) (node (lf 1728707) (lf 806229004821676040) (lf 1728707) (lf 1728707)) (node (lf 1117020816129425576) (lf 9445723835731228196878) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3408249))) (node (node (node (lf 1171595) (lf 1008913530458210348) (lf 1171595) (lf 1171595)) (node (lf 1433647) (lf 900825489059872796) (lf 1433647) (lf 1433647)) (node (lf 1108007568553853078) (lf 1071971072536854608) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1859795) (lf 9445732855025110859812) (lf 1859795) (lf 1859795))) (node (node (lf 120407060603027) (lf 1144040762276560998) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362543129) (lf 7084387488397454164012) (lf 4362543129) (lf 4362543129)) (node (lf 140202699579551) (lf 693632409685573644) (lf 140202699579551) (lf 140202699579551)) (lf 114852675792889672658419772)) (node (node (lf 122608365592719) (lf 14228488236) (lf 122608365592719) (lf 122608365592719)) (node (lf 103915996946589) (lf 1116998268758130752) (lf 103915996946589) (lf 103915996946589)) (node (lf 134705812644005) (lf 1062970465587003404) (lf 134705812644005) (lf 134705812644005)) (lf 141304359002337)) (node (node (lf 1368103) (lf 136354743648356) (lf 1368103) (lf 1368103)) (node (lf 128107132035209) (lf 135800021008396) (lf 128107132035209) (lf 128107132035209)) (node (lf 1126030764565946594) (lf 7674692296060883664922) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 13087506460)))) (node (node (node (node (lf 1335435) (lf 15301959780) (lf 1335435) (lf 1335435)) (node (lf 89464347826474012186542088) (lf 9150359763266782461976) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 5436465167) (lf 135805256138764) (lf 5436465167) (lf 5436465167)) (node (lf 69826572574823) (lf 9445777885523826507802) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10403111059) (lf 1135009370007896122) (lf 10403111059) (lf 10403111059)) (node (lf 7583834153) (lf 954855490582806558) (lf 7583834153) (lf 7583834153)) (node (lf 14967070931) (lf 891787497707765768) (lf 14967070931) (lf 14967070931)) (node (lf 16443416757) (lf 8781587036667273412678) (lf 16443416757) (lf 16443416757))) (node (node (lf 2214830093) (lf 10201464856) (lf 2214830093) (lf 2214830093)) (node (lf 138001528627387) (lf 1135023665873649708) (lf 138001528627387) (lf 138001528627387)) (node (lf 70925010313297) (lf 1062934181702746124) (lf 70925010313297) (lf 70925010313297)) (lf 9445872513899808129212)) (node (node (lf 106113677893785) (lf 14228553780) (lf 106113677893785) (lf 106113677893785)) (node (lf 12819325103) (lf 1117010369560117334) (lf 12819325103) (lf 12819325103)) (node (lf 9076870068535266394278) (lf 7674566188674247294990) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457321))) (node (node (node (lf 4765048839) (lf 878294296783290396) (lf 4765048839) (lf 4765048839)) (node (lf 58277203640354) (lf 6346436651858344083484) (lf 58277203640354) (lf 58277203640354)) (node (lf 1712328) (lf 1112510064575086618) (lf 1712328) (lf 1712328)) (node (lf 70926084202605) (lf 8117504229121800667168) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 14429642899) (lf 14228717763) (lf 14429642899) (lf 14429642899)) (node (lf 134702859460773) (lf 864783494948585512) (lf 134702859460773) (lf 134702859460773)) (node (lf 139103053766869) (lf 9445372551661757775880) (lf 139103053766869) (lf 139103053766869)) (node (lf 136905641238713) (lf 8560280156475442823248) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 990895282853224602) (lf 136349911810076) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 33539064438813) (lf 1008901981559586862) (lf 33539064438813) (lf 33539064438813)) (node (lf 141302345375905) (lf 999889283538255884) (lf 141302345375905) (lf 141302345375905)) (lf 9445881521099734106334)) (node (node (lf 1351717) (lf 12885819456) (lf 1351717) (lf 1351717)) (node (lf 141300197744801) (lf 9372063005305799114848) (lf 141300197744801) (lf 141300197744801)) (node (lf 540493534982864936) (lf 8560181040999756775438) (lf 540493534982864936) (lf 540493534982864936)) (lf 3391845))) (node (node (node (lf 92919001325703) (lf 864777999202385950) (lf 92919001325703) (lf 92919001325703)) (node (lf 7315234853) (lf 783712104586002460) (lf 7315234853) (lf 7315234853)) (node (lf 1761367) (lf 1112503470458011718) (lf 1761367) (lf 1761367)) (node (lf 1007733) (lf 8781713116566119088160) (lf 1007733) (lf 1007733))) (node (node (lf 101165808427144) (lf 123154631360608) (lf 101165808427144) (lf 101165808427144)) (node (lf 1564823) (lf 8486529186987256873000) (lf 1564823) (lf 1564823)) (node (lf 69825364418591) (lf 9445669789237164769288) (lf 69825364418591) (lf 69825364418591)) (node (lf 17114816747) (lf 9445732885811436437596) (lf 17114816747) (lf 17114816747))) (node (node (lf 105014166282395) (lf 13423149096) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557187741) (lf 1008922877649223744) (lf 106115557187741) (lf 106115557187741)) (node (lf 6778806309) (lf 1044943972181000204) (lf 6778806309) (lf 6778806309)) (lf 70926889590897)) (node (node (lf 125906229469349) (lf 1736816) (lf 125906229469349) (lf 125906229469349)) (node (lf 47284235067398) (lf 1112503466297262088) (lf 47284235067398) (lf 47284235067398)) (node (lf 1925227) (lf 8781695092272004923406) (lf 1925227) (lf 1925227)) (lf 3375485))) (node (node (node (lf 2953019405) (lf 109962840858670) (lf 2953019405) (lf 2953019405)) (node (lf 7449468943) (lf 9150449837458353291292) (lf 7449468943) (lf 7449468943)) (node (lf 8120885273) (lf 1153042462899437660) (lf 8120885273) (lf 8120885273)) (node (lf 2007157) (lf 8117459208518689669180) (lf 2007157) (lf 2007157))) (node (node (lf 6862900449933387776138) (lf 139651063988336) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953526453) (lf 900825490133614636) (lf 12953526453) (lf 12953526453)) (node (lf 1144037465621446814) (lf 891790796242665484) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 141304224768237)) (node (node (lf 8191210140627843104910) (lf 126455380754476) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 7084401006900703232156) (lf 117661972889686) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1099005867797004452) (lf 1062971565098647564) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 141304358772929)) (node (node (lf 11745435815) (lf 17046683760) (lf 11745435815) (lf 11745435815)) (node (lf 127556839325832) (lf 135800423710732) (lf 127556839325832) (lf 127556839325832)) (node (lf 68727060930605) (lf 8560181047596826542106) (lf 68727060930605) (lf 68727060930605)) (lf 11543863340))))) (node (node (node (node (node (lf 2281848838) (lf 12483387450) (lf 2281848838) (lf 2281848838)) (node (lf 11745419399) (lf 7084252369413516525592) (lf 11745419399) (lf 11745419399)) (node (lf 876635) (lf 114354578415628) (lf 876635) (lf 876635)) (node (lf 558507933760782380) (lf 8707800036183045177370) (lf 558507933760782380) (lf 558507933760782380))) (node (node (lf 42884040613894) (lf 878307492533633076) (lf 42884040613894) (lf 42884040613894)) (node (lf 130853629116558) (lf 1135017067730141212) (lf 130853629116558) (lf 130853629116558)) (node (lf 8053850136) (lf 1112519965414375528) (lf 8053850136) (lf 8053850136)) (node (lf 8389566517) (lf 8707800054874742849596) (lf 8389566517) (lf 8389566517))) (node (node (lf 1286173) (lf 85772107743256) (lf 1286173) (lf 1286173)) (node (lf 12953526425) (lf 116561655726124) (lf 12953526425) (lf 12953526425)) (node (lf 70925010329693) (lf 1062927584632881164) (lf 70925010329693) (lf 70925010329693)) (lf 141304224719085)) (node (node (lf 35736342732825) (lf 98967723868206) (lf 35736342732825) (lf 35736342732825)) (node (lf 9298023808193998979228) (lf 117661166862422) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 61029942616103) (lf 1153049056546455564) (lf 61029942616103) (lf 61029942616103)) (lf 1157564759124410592))) (node (node (node (lf 7158066364012550996100) (lf 1597552) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128105521160357) (lf 954868684319883288) (lf 128105521160357) (lf 128105521160357)) (node (lf 6375989263) (lf 140749501890572) (lf 6375989263) (lf 6375989263)) (node (lf 4649083970763082022958) (lf 7674692299359418548256) (lf 4649083970763082022958) (lf 4649083970763082022958))) (node (node (lf 1879244818) (lf 1008911878976176192) (lf 1879244818) (lf 1879244818)) (node (lf 483379) (lf 900814494748737576) (lf 483379) (lf 483379)) (node (lf 9224371956933029675162) (lf 1062924286097981448) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974935) (lf 9445723866517553774662) (lf 974935) (lf 974935))) (node (node (lf 51131384602653) (lf 92369446043676) (lf 51131384602653) (lf 51131384602653)) (node (lf 9224227824150620029082) (lf 9371972904725949218860) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8657838113) (lf 891800691847462924) (lf 8657838113) (lf 8657838113)) (lf 115457138711704186634747966)) (node (node (lf 1008894837821505688) (lf 14228602938) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 17114325151) (lf 1144050659022061688) (lf 17114325151) (lf 17114325151)) (node (lf 62129454243941) (lf 7305649321597894688782) (lf 62129454243941) (lf 62129454243941)) (lf 3359031))) (node (node (node (lf 10134610055) (lf 878304192388087836) (lf 10134610055) (lf 10134610055)) (node (lf 368677) (lf 9150341751067296202780) (lf 368677) (lf 368677)) (node (lf 14698586323) (lf 1062947929088426016) (lf 14698586323) (lf 14698586323)) (node (lf 70926084202577) (lf 9445669802431304302624) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1253401) (lf 123159530987616) (lf 1253401) (lf 1253401)) (node (lf 1098981675319574692) (lf 109962437984296) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1135030266232520916) (lf 8707583853505326350344) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1121531563521933496) (lf 8707863116264642429008) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 52229017165851) (lf 105563719991326) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723839311925) (lf 954868686198931508) (lf 68723839311925) (lf 68723839311925)) (node (lf 1153045214564843680) (lf 891816085010481164) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 2105473)) (node (node (lf 450388552724029474) (lf 15034024032) (lf 450388552724029474) (lf 450388552724029474)) (node (lf 869299194305118368) (lf 1135043453861691504) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 136904835915945) (lf 8191291195521168441358) (lf 136904835915945) (lf 136904835915945)) (lf 3539303))) (node (node (node (lf 110512261243017) (lf 107213658914856) (lf 110512261243017) (lf 110512261243017)) (node (lf 59927477723149) (lf 810733702350274588) (lf 59927477723149) (lf 59927477723149)) (node (lf 122609976631495) (lf 990906279244038224) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007251) (lf 8117459195324550135844) (lf 2007251) (lf 2007251))) (node (node (lf 261225272941174802) (lf 1035953271707844708) (lf 261225272941174802) (lf 261225272941174802)) (node (lf 9076653869361316282518) (lf 1116985074618597416) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 4649011904371608895518) (lf 9445723832432693313544) (lf 4649011904371608895518) (lf 4649011904371608895518)) (node (lf 9372081034554964132026) (lf 8707908159957497610334) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 122606352326799) (lf 11275206696) (lf 122606352326799) (lf 122606352326799)) (node (lf 139100906021021) (lf 1144030866470584384) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852564517) (lf 999913472794427404) (lf 7852564517) (lf 7852564517)) (lf 70926889394241)) (node (node (lf 125906229436549) (lf 14362214486) (lf 125906229436549) (lf 125906229436549)) (node (lf 1035945575462789314) (lf 1071955126732570632) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 909419) (lf 8117288053041151606810) (lf 909419) (lf 909419)) (lf 3539325)))) (node (node (node (node (lf 1335429) (lf 1638539) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 7084324427007554584600) (lf 1384489) (lf 1384489)) (node (lf 1925339) (lf 120958292295692) (lf 1925339) (lf 1925339)) (node (lf 139104127590573) (lf 8781641055673546145818) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95667109314694) (lf 98965375549492) (lf 95667109314694) (lf 95667109314694)) (node (lf 7583686701) (lf 9298167905236374257692) (lf 7583686701) (lf 7583686701)) (node (lf 8255152219) (lf 1153051258992459884) (lf 8255152219) (lf 8255152219)) (node (lf 16712114389) (lf 8560280145480326545468) (lf 16712114389) (lf 16712114389))) (node (node (lf 51129505521691) (lf 98966247473176) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711622809) (lf 109962706419756) (lf 16711622809) (lf 16711622809)) (node (lf 6510338081) (lf 738675003700232204) (lf 6510338081) (lf 6510338081)) (lf 141304224522429)) (node (node (lf 432380750814478360) (lf 123156980039726) (lf 432380750814478360) (lf 432380750814478360)) (node (lf 8523341883) (lf 1117018065336205412) (lf 8523341883) (lf 8523341883)) (node (lf 128108608643271) (lf 5903651735997144842254) (lf 128108608643271) (lf 128108608643271)) (lf 1157564758855778496))) (node (node (node (lf 1006706695) (lf 16913031292) (lf 1006706695) (lf 1006706695)) (node (lf 1044936279962468516) (lf 1026937273474383896) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 61579094270030) (lf 1062947927880466446) (lf 61579094270030) (lf 61579094270030)) (node (lf 140203773452463) (lf 8781496943784004911136) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2080579607) (lf 107215269527616) (lf 2080579607) (lf 2080579607)) (node (lf 1466531) (lf 783718701655769128) (lf 1466531) (lf 1466531)) (node (lf 52782799994908) (lf 5903597689503081414664) (lf 52782799994908) (lf 52782799994908)) (node (lf 2023639) (lf 9445732873716808532038) (lf 2023639) (lf 2023639))) (node (node (lf 51131384569869) (lf 102265050841116) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222026805) (lf 864786793483468846) (lf 35738222026805) (lf 35738222026805)) (node (lf 123710025212065) (lf 1044923081459761164) (lf 123710025212065) (lf 123710025212065)) (lf 141304358887647)) (node (node (lf 1008911880453062808) (lf 138550948364346) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 8657575997) (lf 9150621006130030886998) (lf 8657575997) (lf 8657575997)) (node (lf 62129454243881) (lf 7305757407988951777294) (lf 62129454243881) (lf 62129454243881)) (lf 3506491))) (node (node (node (lf 13356032135) (lf 85771236016156) (lf 13356032135) (lf 13356032135)) (node (lf 4094009381) (lf 8264916049926136627228) (lf 4094009381) (lf 4094009381)) (node (lf 8043744303020015894674) (lf 990890335318802468) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8657969261) (lf 8781641058972081029152) (lf 8657969261) (lf 8657969261))) (node (node (lf 2214797321) (lf 138552693317756) (lf 2214797321) (lf 2214797321)) (node (lf 1515687) (lf 1008922876038610984) (lf 1515687) (lf 1515687)) (node (lf 1135030266232471708) (lf 8781388844198808289288) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8389615675) (lf 9445777915210640457808) (lf 8389615675) (lf 8389615675))) (node (node (lf 52228882915343) (lf 10604118046) (lf 52228882915343) (lf 52228882915343)) (node (lf 33538661785629) (lf 9298023806540972556346) (lf 33538661785629) (lf 33538661785629)) (node (lf 15504023779) (lf 1044938474622779404) (lf 15504023779) (lf 15504023779)) (lf 70927023841345)) (node (node (lf 125905424130211) (lf 16644636792) (lf 125905424130211) (lf 125905424130211)) (node (lf 1153027620231119008) (lf 98415417589768) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 128108474212521) (lf 8560280120191559106574) (lf 128108474212521) (lf 128108474212521)) (lf 3391859))) (node (node (node (lf 7379454317793297612932) (lf 878304193461829676) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15839109284) (lf 8264979100320919928860) (lf 15839109284) (lf 15839109284)) (node (lf 1108007568553951430) (lf 1112516665268830288) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056419) (lf 8191345250811324891172) (lf 2056419) (lf 2056419))) (node (node (lf 102815008792731) (lf 1144039662764933220) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825639449) (lf 900818893063749676) (lf 3825639449) (lf 3825639449)) (node (lf 123710025162911) (lf 9445777875628221857800) (lf 123710025162911) (lf 123710025162911)) (node (lf 70926889361469) (lf 9445804944504986124382) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 122606218076303) (lf 102266124582956) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557073053) (lf 9371954901322555981888) (lf 106115557073053) (lf 106115557073053)) (node (lf 130307497681061) (lf 1153035862406725644) (lf 130307497681061) (lf 130307497681061)) (lf 70926084087873)) (node (node (lf 8412526037914533249156) (lf 138553498501216) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128107132035271) (lf 78073311641612) (lf 128107132035271) (lf 128107132035271)) (node (lf 16846266603) (lf 7305649328194964455450) (lf 16846266603) (lf 16846266603)) (lf 3441023)))) (node (node (node (node (lf 1335431) (lf 14362894422) (lf 1335431) (lf 1335431)) (node (lf 7046766629) (lf 8264916047727113371672) (lf 7046766629) (lf 7046766629)) (node (lf 5436465223) (lf 127550328561676) (lf 5436465223) (lf 5436465223)) (node (lf 1135037413930598572) (lf 8781650062872800903194) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 188435) (lf 864793392365174842) (lf 188435) (lf 188435)) (node (lf 4362444841) (lf 1134992876326748188) (lf 4362444841) (lf 4362444841)) (node (lf 14832853203) (lf 720650709317550088) (lf 14832853203) (lf 14832853203)) (node (lf 16980549813) (lf 8191291226307494019142) (lf 16980549813) (lf 16980549813))) (node (node (lf 33537051025421) (lf 123155503644696) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228341787) (lf 1026937274816561196) (lf 4228341787) (lf 4228341787)) (node (lf 6510321745) (lf 990876586591076364) (lf 6510321745) (lf 6510321745)) (lf 139104127525053)) (node (node (lf 106113677910169) (lf 102266661453876) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575599) (lf 139651399532656) (lf 12953575599) (lf 12953575599)) (node (lf 131407143526599) (lf 8781343811501069385742) (lf 131407143526599) (lf 131407143526599)) (lf 3359007))) (node (node (node (lf 2617368583) (lf 1035935126880305176) (lf 2617368583) (lf 2617368583)) (node (lf 7181131821) (lf 9150593950447406153752) (lf 7181131821) (lf 7181131821)) (node (lf 7516979281) (lf 806234503587856410) (lf 7516979281) (lf 7516979281)) (node (lf 139654017630382) (lf 8560181050895361425440) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10268893319) (lf 1135014321366990912) (lf 10268893319) (lf 10268893319)) (node (lf 93091568025198314593337380) (lf 954865386858692648) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709890978005) (lf 8559928836122088685576) (lf 123709890978005) (lf 123709890978005)) (node (lf 8121032761) (lf 9445795924111591833670) (lf 8121032761) (lf 8121032761))) (node (node (lf 121508719763613) (lf 123155772080156) (lf 121508719763613) (lf 121508719763613)) (node (lf 33539064504365) (lf 116559910404142) (lf 33539064504365) (lf 33539064504365)) (node (lf 141302345474257) (lf 891802890870751244) (lf 141302345474257) (lf 141302345474257)) (lf 140204578824383)) (node (node (lf 11208532131) (lf 123158187999296) (lf 11208532131) (lf 11208532131)) (node (lf 96718788228421268288241696) (lf 1135030259722092640) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66527500738601) (lf 8781496933888400261134) (lf 66527500738601) (lf 66527500738601)) (lf 3547567))) (node (node (node (lf 2684428294) (lf 1134992877333479452) (lf 2684428294) (lf 2684428294)) (node (lf 7315234829) (lf 9297933718055750565916) (lf 7315234829) (lf 7315234829)) (node (lf 16376307922) (lf 1044938479656304700) (lf 16376307922) (lf 16376307922)) (node (lf 7584161873) (lf 8707908125872637149216) (lf 7584161873) (lf 7584161873))) (node (node (lf 101165808427158) (lf 117657073221718) (lf 101165808427158) (lf 101165808427158)) (node (lf 1466535) (lf 8486466136592473571368) (lf 1466535) (lf 1466535)) (node (lf 53332689936415) (lf 8191291192222633558024) (lf 53332689936415) (lf 53332689936415)) (node (lf 16980599019) (lf 8560289170271767347292) (lf 16980599019) (lf 16980599019))) (node (node (lf 86441664369572614550765582) (lf 94569274638376) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4575080794195117834268) (lf 116561655889984) (lf 4575080794195117834268) (lf 4575080794195117834268)) (node (lf 15772442787) (lf 936857579513495564) (lf 15772442787) (lf 15772442787)) (lf 70927023743073)) (node (node (lf 99517413531813) (lf 15034122336) (lf 99517413531813) (lf 99517413531813)) (node (lf 1859779) (lf 846775145363636232) (lf 1859779) (lf 1859779)) (node (lf 1049465172316979368) (lf 8707863079980758712334) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3424633))) (node (node (node (lf 1269899) (lf 1026927928967725100) (lf 1269899) (lf 1269899)) (node (lf 385039) (lf 954868684588318748) (lf 385039) (lf 385039)) (node (lf 9076798001593970114710) (lf 1112519963803762768) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1859763) (lf 9445777891021384646692) (lf 1859763) (lf 1859763))) (node (node (lf 120409073885339) (lf 136348770959472) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120705081) (lf 900822191598682156) (lf 8120705081) (lf 8120705081)) (node (lf 1144037465621479638) (lf 720654007852449804) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 114852675792889672658288700)) (node (node (lf 7010483411371519295630) (lf 117659287601196) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139100905971885) (lf 1135012667536048192) (lf 139100905971885) (lf 139100905971885)) (node (lf 134706081079461) (lf 1071977664975962124) (lf 134706081079461) (lf 134706081079461)) (lf 141304359002305)) (node (node (lf 6912548903) (lf 15435956326) (lf 6912548903) (lf 6912548903)) (node (lf 127557309112518) (lf 87964353036300) (lf 127557309112518) (lf 127557309112518)) (node (lf 1941613) (lf 8117414153830718210074) (lf 1941613) (lf 1941613)) (lf 10604339230)))) (node (node (node (node (lf 1597579) (lf 15302418532) (lf 1597579) (lf 1597579)) (node (lf 92919941079177) (lf 9297933715856727310360) (lf 92919941079177) (lf 92919941079177)) (node (lf 6375989319) (lf 129754385448972) (lf 6375989319) (lf 6375989319)) (node (lf 62129856897071) (lf 8781713113267584204826) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14161207443) (lf 1144021520219095098) (lf 14161207443) (lf 14161207443)) (node (lf 35187459457064) (lf 8264898036627138740254) (lf 35187459457064) (lf 35187459457064)) (node (lf 16846151899) (lf 936823494652559368) (lf 16846151899) (lf 16846151899)) (node (lf 9298276040562678857908) (lf 9445669823322025230406) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 4093911069) (lf 136349643374616) (lf 4093911069) (lf 4093911069)) (node (lf 138001394393243) (lf 8412724198492798189612) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332555735073) (lf 1071941381091704844) (lf 53332555735073) (lf 53332555735073)) (lf 9335178535360133824700)) (node (node (lf 123705863938201) (lf 12080513076) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819325087) (lf 1117015867118256224) (lf 12819325087) (lf 12819325087)) (node (lf 9076843046387410583718) (lf 8117288046444081840142) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375413))) (node (node (node (lf 9597689991) (lf 774704907143184412) (lf 9597689991) (lf 9597689991)) (node (lf 58278008963116) (lf 6420223628153316507676) (lf 58278008963116) (lf 58278008963116)) (node (lf 1835217) (lf 1112511164086730778) (lf 1835217) (lf 1835217)) (node (lf 7584211053) (lf 8191291205416773091360) (lf 7584211053) (lf 7584211053))) (node (node (lf 10671546503) (lf 13422911600) (lf 10671546503) (lf 10671546503)) (node (lf 846777897163571364) (lf 116561655693352) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 139103322218709) (lf 6936669400828223897608) (lf 139103322218709) (lf 139103322218709)) (node (lf 141303956185273) (lf 8707854109065387671632) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 120958896808090) (lf 138548935098396) (lf 120958896808090) (lf 120958896808090)) (node (lf 68723570860077) (lf 1116988373153480750) (lf 68723570860077) (lf 68723570860077)) (node (lf 1153045214564942032) (lf 1044925280483049484) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 9445881521099734106302)) (node (node (lf 55528894308389) (lf 136352327729216) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557171361) (lf 1035953266137808996) (lf 106115557171361) (lf 106115557171361)) (node (lf 136904835916005) (lf 8707754993589701623822) (lf 136904835916005) (lf 136904835916005)) (lf 3457381))) (node (node (node (lf 110511187370119) (lf 1144021518340046878) (lf 110511187370119) (lf 110511187370119)) (node (lf 4094009357) (lf 6862999529118679597084) (lf 4094009357) (lf 4094009357)) (node (lf 6376054867) (lf 1112510067527876678) (lf 6376054867) (lf 6376054867)) (node (lf 111830139851395718072385586) (lf 9445795903220870905888) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1269787) (lf 123158389456992) (lf 1269787) (lf 1269787)) (node (lf 2023615) (lf 1026913081534218280) (lf 2023615) (lf 2023615)) (node (lf 69825364353055) (lf 8191345235418162102280) (lf 69825364353055) (lf 69825364353055)) (node (lf 17114816731) (lf 8707908158857985982556) (lf 17114816731) (lf 17114816731))) (node (node (lf 122606352326811) (lf 14228455464) (lf 122606352326811) (lf 122606352326811)) (node (lf 139101174472891) (lf 1026937276158738496) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315726437) (lf 1062958370958917644) (lf 7315726437) (lf 7315726437)) (lf 70926889590881)) (node (node (lf 125905424130181) (lf 16644735096) (lf 125905424130181) (lf 125905424130181)) (node (lf 56080328089606) (lf 990890333439754248) (lf 56080328089606) (lf 56080328089606)) (node (lf 7449976939) (lf 8781713106670514438158) (lf 7449976939) (lf 7449976939)) (lf 3391869))) (node (node (node (lf 2953019405) (lf 116559910625326) (lf 2953019405) (lf 2953019405)) (node (lf 131403384938639) (lf 9298023790048298139676) (lf 131403384938639) (lf 131403384938639)) (node (lf 8120967193) (lf 1062971569863491678) (lf 8120967193) (lf 8120967193)) (node (lf 8389599349) (lf 8560181066288524214332) (lf 8389599349) (lf 8389599349))) (node (node (lf 8043492070650799079562) (lf 1135043454868357240) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12416622761) (lf 8265006130714777223212) (lf 12416622761) (lf 12416622761)) (node (lf 1144036915530088606) (lf 936826793187459084) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 141304224768221)) (node (node (lf 8191210140627843072142) (lf 11543642156) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9298023808194401697964) (lf 123159531028576) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1099008066820260004) (lf 1071978764487606284) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 141304224751841)) (node (node (lf 11342766215) (lf 138555109113976) (lf 11342766215) (lf 11342766215)) (node (lf 1044949476249747592) (lf 98417296834572) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 68726792429613) (lf 8707755000186771390490) (lf 68726792429613) (lf 68726792429613)) (lf 13087637548))))))
set_option maxRecDepth 524288 in
private def p31948 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40147f38e352012405480284191ab63aac3768eaf0a76411424d901700f9412618a80eaa08b1ba4821c4cb201f041c03e5009a00a1ba424a852f0996041c8229005083a410c20d900520121bb4807500982ce125403e9008a07f3f4417386bf0f21401e0949006a013358c7ea8d609c6b401471a841d207d38d680290091c6a40fe6ab8fe11c6140268029009207e411603e8d56a07f402449d9005207e410e03e8cfca07f106c802903f075a41148218fed079a411e1388970a08b01f46b0504382de04e281fc07d1a4d38d680284191c6a356c091903ea08309c4526503f883201f46ad503d9d5a3a742128e969d5b106c20c8eaca07709c45815039849a18127b6c4951fda3db427d50378a3212b281ac539087540ce01184149fab14d47ea50318e7613ea817c27712d540b603d8cfca0571cbc31a502984e2294a813c78d09f61e3c36c868b0e3d409636d8324a0470f5c33d5021875a0a8a80fc307078d407628384b09fe310147f8501b8a7a10fa80cc21b1939405e6ad81171bf5405603d8d56a0271b8419250119d023f4c6a3500f80fa357a806ce31021a37e2805c531087d4026094811f1a4d401e03e900584c2097c6af5003822e01f2800c4031f3d3ffe01f8f389ffb13f47fdc49d1ff31abc2394ff7880a18127fac07b1ac53fce29284369fcf3fac7f34ff1862a08fa7f7c49509f53fb624a872f0a5a13ea7f5c249049a3a027f4c529086d3f8e03a8fe29fcf1014302807b1abd3f9629184369fc700fc0464fe1824601f27efc2610c093f7632c84369fb71abc35584fe9fb31abc35584f69faf1af433d4fd58e5e13ea7e9c26300f5099e37882670c093f461de83c505cd3f3e15882af004d3f3628b85251c913f2e18a896e9f93059c27c4fc788623f1620184ae9f873f0c7e2850b0a2e3b727e2cfc31d86140c7654fc38a1a148c28c8eba9f83047403c4fbf80da01ac18580d69f7b05840b282e69f77147c21b4fb98616036a7dbc40f09f1241605e84708f4f1aac1d087a68e831aac3a048ff861a08ca310c6cd0d461d2c310872691730aac18082c286470ab419148b591fe241445a8749117124163aa876112093ed616882cd03013dd67ba88289e8714bc2654323873e0c8a362c6a90d891fa63548f428d931aa436447d38fa61fa278cc6a91e313e5603b80751f293ece1878f189f6303040bb4faf816a035a7b9c075072e3dca7d6c2cf079d0c6615383189f570b4416681769f530b3406b4fa78fd61fa27d2c6a9061a1b0a7d1c2dd079d3e860d083cc9f3f02640744f9d874a0a0a7cdc68f1ea93d0e2e88f429f3303047cbc44508e53e561d1828305c205da3dac7b50f6e1f9a3d6c7eb0f593e4e0fe8283059a08ba7c8c3a3050506163f981850fed3e3e03b80751a5a34340a78cf69f1b08042cf4f8b872e3e027c4c56b0cf53d7e354830d1ebd3e1e35485cd0d853e1632c864f0c923b427c1c6a91ebd3e060fe82829eff19c438d4f7d874a18ca458c8b111ba23dc3b688ac916322c47be8769114d3df63b5876d11b93dee1cd83c89ee304b468b47a587423dc23c9c7930f49234e35586d50e7906160c2880a9147234c3aa88a29ef321243b5884e9eef0aac1b682fd0d2e0b0a3e9c7eb0fa53dd6416876110151e763e6879c9ee70f3c16782829ee301dc15686e106551f5e3ec87d69edf1a4c38d42c785560b1a7b6c6d50e313dae15582fd058505f63d087d482f305e416e817c9ed304546864f59874e3d626f4c3151bd13d9e34b871a9ecb1e4c3da4f5980ee01d40608f589ec71aa434883030d853d862a7859e8f431f843d047a78dc21d023cac7950f4e0b227afc68b0d851f2e3e687ca9ebb19cc17348e18d360b12458c8b10ede23827adc0c505cd3d6627a818092070ab435586e10cf50b0615582c0858b0aac16248ff91fe240c3a788b085131b5439f4287850e0b6c1444f5781720362106c1b704193d5622284568e43126c07f42bf85560afa38ec7210cc61c727a9c2ad0db60ca2567c6a90d1a3cea2c0c2ad064515ee3548ace87a31ab410285550b3903762bd86650b01035606e82d101a90f361e882cd07993d465ba8bc70e9e2f227a7c6990af13d3618582329e970c141198f4985b60f227a3c3090d910fae1e983ea9e8b1aa47a1c30d0d9108d611a82dd0e85116e182830b0359114e229866708b53d06331867108a13cfe18582b101663c1211ac6ab08e219c439e423184620b3c11a4f3b861a1b1a519cf3b14653cf618786c8959f0c3c3634acd95a62b3c23c8acc9e7728b4515c47914553ce603a808e9e6f1a343604f3584b601ea799c64d1e63157c3014f2f8432015a796c025003a3cae2f584149e53127433d4f278e2219ea792c5eb0c253c8e13d80869e43128420a4f1f842a3c7601a80569e37179c13c823c9e331a2c3624f17842e3c562b081c49e270c1c1e747cf8fc21f3a788c63f0c053c3e01c80869e1b08a40364f07874e1b547834f0b810e101411e4f0981a20b9a783c6ab09e21dd43a04f058d5a08041734f0387421b841934f01839e077c0134eff860e067406b4efd8d5618bc77dc2090b452b9677d8bc50b6a2b9277dc5a70b562b9a77cc2010b3928be23f8479145d2e6e2d3854b0ad128be5178b9b1def02e42384ef58a961622209c413081a3bce0e681d9004d289617582f51449) (ReplayFast.packedGroup 6 0x38d4210842302ee3b942958f6d020e3e646cf8077094205bc7ed80ff0202005415880a1013a024c239828109fe1cd41924ee59dca3db47fb8d9f9b3e048c0938d009b3f367c0978cf69fef041c7fb8f999f32048c08681271a2d3fde250816f00ea03fc08084fb20620ac48094f999f3204bc08d8d0c9f3334ac08b8de69edb3db4727812f1a653db609181271aed3b9608384950996132434a8ff71eda3e6438c866b0ce21cd47724ff7823e04a46994f9784c23932772d05f09ed3936202908e9bd70eb44de4dd58de2270258cc66f0be6167c31c4267938626dc3a989be82ef38d4211817704ce4002193c5210961099e13381771dca1eec19383ad04921eec85690b11fed0c9e698825f215a34c412f8e4d21620f3438e8e5f075e1bbc855426782ee38d4211900104923b94133832715f30f341d69046864f3e5c12482712052131458c426784ce1eec29581771dca38d42118da11a6205d40b7825f1bd60c9c72f83af212a414a193cdeb188e3e5c37f832704e20c5457c426782ee3b947f683cd04ce0eb46ea5001a13a341a6eac2492075099e1e68d311cbe097c80041779dca1eec71a842304c2099c1d690a7215242bc6ea87bb1dca099c85390a9215e0eb413085312166103c250902b027a0e8c53d817705a20f1a859c72f207613dc1cc83c70d5e030423983090cce19c438f8786a15f09848564dd5879a1c7485586ed0de23752854c3ad04c242a429883cd075a098481d50a9a15e3fda7d8c3a31f61414e24a90529fef0f3481d426784c23b943dd8e3508463fdc13390a9215b05bc8564267880a33dc1338d9ea153098485490b18a6242be39784fb094242b609e9028a15309841e6871d215201ec69a83af215709c458250a98dda1bc47284ff79dca1eec71a842321523fdc83e8cf69fef0984202816f0c0a14ac24a8ff6a1533fb41e6826100f634d4800c3af20753fde37490529dcb1eec71a842108463fdc0a190a71dca377c0b790009dcb108485483ad087e108429883cd0e3a3b945bb50a984c210148478e4ea003400470f50a7a0b61eea829c13909953b9637686f11dc93fde71a84211fee01e46c44ff7a0a638d485382611fed429e13084210de201f46bb50539c6a108421190531a1241d46ef50539c6a10848298d89213b097c03e5053880a098430287bb092a3f6c29584fb09f238d421086e90dda131c84e90531b194276130807c8f7738d420b87bb1d0e3f4c6a450818dd618127fec1671da51eee3dd8e350846107c20b909d1b8e3724840815f1b26044c7fe50a188e61cd427b4ffd882e108c130807d19fd31ce7fe8ebf0dde31ca7fec6ed0de23b0c769c075011a011c29a872f1ffa4112639c075011a011c6398ed30a6a1cbc82284fd093a11ca3ecc6bf0f1d1f163ec87c4a13b1eec71a841f082e42040b3815b1c0a09248018d66a10338d484e841f082e420485090a5825204b46b250a1a14204a46b350a1a14e3fb485290a0a14f04a46b550a58492101482550a38356069c18383c8a14304a46b750819c6a105c12490a31c6a420412484050c0a105c12486f12141420620b8249083e420420b909d04923fb48518249080a181420b82490dda01f46b750a380fa35aa850c07d1ac9427e03d8d6ea13b105c84dc4211da2098403d8d6ca133111433d4f1d84363c723ddce35082e1eec7138d49023a38d420b87bb1a9241d4743508d8de23f7a120c24101d5422618a8cc09c170c547054e07802e07b23ddce35082e381c844908d1c6a105c7039089080a09843dd908f8de218123ddd0871ac91e663dd8798a11310147218e3d04ce34a283fc0cf1221090600282409c0f38d4703908f0a5a105c83f908d082e423c296908920fd422e0868d149c0f38d4703908aa12f132434a8f6ca12b1ba4849c31506ad4246210841720023822847c41f082e359c76382632105422e20b907f211642368438d6aa117105c844c40504c2412c8438d6ea0ff10147218e4704c2412e37686049c0f38d42108423083e105c83f8ec71b923b447218fed028605bc8258e06a10f097c7f0507f880a098483f8604a107107c20b9082a10b156c301507fa0fe38d2841cd671fc238fa83fc2610846105c83f8cff1fc2367283fc6e904c2107c20b907f210301ec6b3507f8842105c83e90111ad941f6130807aa0231cbc808507b88a6277283cc12500f941de28d84aea0eb098c03e5073816a3efa808c78d0f0e0c241e38175050213ec20786349f2f3fb40b98f969c6b38d48085071825201f2837c0cf123a26f4836c30720130f1c16e80d8a00f033c02d4fe7880a3cc271ace351fce401c804504385ba0f1a802c21b00b538d68028e3520da357c82185391fc238e2821d06d1abe40147f386e92086126c8018dfea0db401471a8fe70dda41b429c85371c763f846b1506d887e38d2835cfed1f331cbc27b86af1f3141a606580a6a0cf1e343c3906586120f1a831c4f720c31abc82fc0c108e5417604c80eaa0b714ac21f505983fa0a1282bc21b019a016a829c73320a541561568324a0a7111403a847305c2011c1428092a0a30c3c1734f43892a3d0a827d04d08293e5e24a852d0e5e131c27b86af1f2d41362f985f10cf5412e08690009c6b3f9c8028e3500f64022822c1671fa9405e74d86f11d29405603a8090a013357c3788d589c6b)) (q (ReplayFast.packedGroup 6 0x3e32482c44b12090a2635582889c4f0c347c34e058d5a3d82390c0770e41380e3548f3c9bff1aa479b4df58d523d1a6dcc6a91e75040603b810081fb01dc07e410380ee040a082c07702090fb61e983ec87cf0f4c1f3409380ea024a39ec6ab0e79289617b8a2486570ab41954329855a0ca23a2c6ab0e891cfe355873e81ff01dc07f444f87aa113a363c6a90d8d1b0e35486c28d831aa436047438d561d0a051c2b101450b0e15582c28b3f1ab42cf4db38d5a3bea2d1c6ad0b45166e356859a98ef1ab477c459d8d5a16722d0c6ad0b410fa61e983e88ab30f5c2ac41bb855e06ea046c075011931d63578ef688df1abc23744778d5e11da238c6af08e111d63578474959f17345674c73822201fa635c6b50b792be60668945805e01523e7c49918e91eee35a89f88f531c9431344df892a14bc7e444d788c20f72192c15f09f10996132807a82ef010402182e680e7033402a407180e20024039410d8a6e10fa048c1770122043473d8e87083e10843278e851d123a2c7fe8091021a05dc73d841f0842389c7448e870c9e3a2c742824d1a9209c4192816f1bea042c494813d0a5a36cc80843259a92389c7f690791d050b26164865f0f9e1ea2086c177082e1944740409182ee043419280910f76107c763864f1d9502460bb810d064a1c7c57c8c770122107c26b815b1bf2316c639824904e23f2a26bc177021a0c9438f8af918ee02441248271128a260c26b84df12f21dd44c24091811e31a4635809102b63ef46348c731c0a09246b38271022e37fc6dc409198d631a4047824900ea02440468281008e3f441738c6904e2260c4b890251bff0a744b78957065e0bfc4b641f3844e0b9a0f5c1f3001e07aa63bcaf9021a05dc192871f0dd231dc29d808f1c06107c74d8c5b18ba19346ff8e989c07023c6348c6b1d8e19347628dff9bfe05940b0903e811f01d4024827f011d37fe03a8091011a09fc1408047207d36e68498e049b6f05ac1734c77a02e107c75d86f11d8d2be6086824921062be263ac4970cf503ae00280ea98e7160419485f31ca52be60bb810d064a38c41248fe11aad1c7e81e841f08423b22192c41708321944755410d82ee04340b383250f76105c2108db90e3e1c74639824904e2260a38fc177021a059c19287bb082e01d404884211b72023400c84950a5e13ec216c62d08290c9603a810d02ce02340238049012205dc2168af91da614d40bb8325084231d47688c771fa2193476690270a6a3f440d687330e5a0b9c81f845b061e1c7c33286931df6175257cc1671fda426c192442d821a05dc20b8ffd064904360bb810d0f76105c1248af91b6d04360868dff085a041c7b68e02885b0924086842c845708ac1734dff821a05dc20b86511fd63a8c71c8127085b09c40a08928821b10b40868fed02de37946ff4e9d802210526f2cde50246422a6f2cd29022e37926ffc10d049214b480882711b6724a42628974821b36cc210842d1c8a37fc083810d1eda38226ffcdff02de050c8484e8d856a02aa3d5c2c90f6e1eaa6ffc52d092a01d4048808d00923f9a6d9c42d0a5a05dc1928fed049240440b786e9201a36ca216c52d02ee105c328842d064a3fb40ba816f0b0237fc18a89a89c07380c08d81271bc9380e71e810d1c0538d618283c69c1b176c2ec854f0b4536e67c28ed49b6f390c3278e469b6b00a411481f29b6738c46fc83ad21251eee3dd8e9b0cb23ada3ddc64f0ca23a7a192c3251d36106c75a43258c7e194474e41779c6a108c0bb832519f638d42118177064a36dc6d88db5083e36cc3dd840504c6402c8408db89b6f38d42118177064a1eec2108db7083e36cc8058db519f6098c746900f1c193a366da8cfb04c636e46cd83cd076a411a192c1770f7638d420f83252096353482f8ff702563a3282fc41f023a38aa825c32502ee1eec6cf81071eda416c7494f6d80ea12840b78f6c9d273a4c6928d11021e352a749ce93021604946fb4e939c5204646f1432582ee38d4192841f1d2641d46a6503b83b608c2772c3b50dd627026f5c3d50829373601a8472864b05dc3dd90a720161c7413883251a9635446aa824d0dd62ca2192c24b12fd05de3dd8e350846107c0bb83251bd6375c130841f08463fdc7268dcc9c1b14cc24a8e0d1e86132480581631dc93c0e1568f02a053100c2595013892a1322772c6950e3219ac33890a09c1b14cc24a90971e850c960bb87bb1c6a108420f8ee51b3e406c809832502b638346be81171c2938360ad907d02263462192c10700ea02440468281002a428c29c8e0d01fa03fc15684a50649404e0948d7e9edb03fc00a808c9c1b38346b8811b1a31383608b812f1c193b963dd81771c6a37ac772841f1fee1014130901b1ed9400636f87409fef14e421f4fe789f60e941424f97859a0a1276cc25f00f537ae3dd81771b3f14cc21f41779b3e05dc71a841f1bd63b6409181271ae13b66724812f1a5937ae6cf81770f7638d420f8deb1db210fc2808fc49bd71eec71a841f02ee367c6f583ad04c2393421e8fe707ea3e5a7f3d06f19bd3e5e7f38ed69edb181437686f11db9394e39882810c6937ae7248f971ca5367e0bb87bb1c6a367c20f8537079a3db46f58e529edb107c29b83cd1bd60984202904b1ca93b9620f909d1af9367e21f87ba88e7033c02a41778f76) (ReplayFast.packedGroup 6 0x165c1f651e18d5a1aac31c51df8d3a0b12731c25f04b6398a8eec2591a81476e69f85651b05466e3848699099d020e01780828fdb1b348cd86f70fa21fb28ecc0390846022a5a8c35306722d4250dc50b086b106421a4a19943e286c2fc8a18a26f1a0c89b51d78f261f9a3e4c7d70f911eb63d687dc972716e42d78b92a3ab103c8e9c6ad0d5618c28e8c0991d192e7e02683ea973b19448c54b9982263522519ca330d7211ee5ce847b173d1ae635c847d17312e3e2e08e04971b47445c78b8d0b6e2e525c7c5b50b722e3a8e8cac7159216cc56151cf8cae1f328e6c16f1fc5472e0a184f8a393059c58c51c78922043c83b51c580720f7a8e1c3a3050947060998720864b12841925025892240928dfc42709c546f60ad808ca377056c7f151b98a1610c28dbc03507b946d628b8430a367046403c51b183ee16ac10e51af8e861cf416686630d8946b62e88db8a35708242ce51a9894204028d3c0271f9e080c17346d78dae1b6420a51a58012005c0f851a38502059480a51a184f208fa8cfc3f3008a3a128cec04b1e71466e3668726a3331d3c1c583b6a32f198c33384ed08e20b743a051958cc219b422b519386f222e28c8c6971171463e2028432a31b19443e6518b883a10ca8c4c5eb0c29461e36a8740a03b122c80e5185892a1052321c41b0c8610ca8c1c3a70e89460622790d8a2ff141483a517d9f6e13dc1d3873ea2f717ac308479d8f3a1e8a8bcc40f0c2545de2969026a2eb04648b9c491095d45c635485d4a1b3186430986d721b145be16687b6a2db044403c516b87ba11ec053516982ce02328b3c70b0a76132c8b2c40f0c21458e33a85f4a2c309d480a515f8a3e10c28aec70b098d456e0d981c4a2b314b42655157800644ea827c3d3209d455618080d69d5b093475651538bd618d28a8c03500e5450634d9140a29f07140018056a2470974891511d849a44728a6c1730119452e2a7867aa29317841268602a28f00e42118084a28b101c83b514388c2138a8a0c1e3058144fe39786309f7f11b47df513d850e296a89dc5e1049a08f2879c10321e603fa89cc22903dd3c8e2148f22a26f0bc4350513585c20a12899c09920d144c6064912fa25e029a264c4cb09921a5436b867aa25f000402a50838132420a896c6e107421cfa895c49b02fe0e7c08151298fa21bd20c6c14307520632839d07300d5449e01790fea24b08142aa81baa24715941154f11818211d2115c5df1e21088e111822aa243124c88fc425081144762f08f32a237049403c511984fe0a04173511788963fe288ac50920e9444e24a84c6a22311a4227510f88ce113a886c1d5004d442e166817aa107051c84151098bce08f2883c04700920b9a6dbc16d1b6d441600b81eea2070f4c7955101809e0b9a87fc4270296021287ec39f20a943ee03b85eb1e420f5c85950f98192035448950f784fa022287ac5eb1e4301dc79050f3873e1eda4a2c0cf128943c628384aca1df0854876c02f00ad3c2e0d98f0aa1d7026408880a6a1d31c2c78c50c38d22430a7eac0291fa9439e34882c2a1bb118486e50e5884e053c04450e382ce3f8a870c08f1f7a3f8a7cfc4931f3d437e29d84caa1bb10842c283daa1b717bc86cc5ed0cf5435e30a84150dd2122425950d58d360b1a869c1e903da15dc16150d1804202540f490cf856602a2866c3df04ea160c31950cb84a23e362f38f8c9e4f105426585ef1e4d43263e7867b0bde1052863c075217b17ac2b990bca18b17ac76950c386061b12860c02103d942fe18182c29a9342b46a450bd8ada42ca85dc24500f542e6125807ea16f056c04950b5894619ea3e1c7c30f7a15a2859c61121631c446f5c7010f9e37ac33d50af873a1eda7cfc1111f3d42b6125807aa15704ac03c50a98e0e19ea853c70b0c214286001808680b308540668058a1371d143c650978b060f7a7c4c5711f1142562a7859ca1271dcc38d5091811a011c173508f888a11c2768c4291da1422e10d8056a107124c0744ef7806a108477b50818d3a22e283ac48b095d3c260698f08a0df11b40624ffd89163ff282fc10700f1412e21480391ded411e34a871aa07b146425a4fd5845201a27c2cfd50e5e3e12813c72f09ed409604c811501d102fe05d80bf004d405e2f08408a023115c266500f8cea15fa806c59107cd3ff628184ae9fd701140134fe78dd6193c3024fcb88c2120a7e4c17700d13ece2ef84089f1b09f47c3c1b304793e1620786308adb06e42b64f6184ae3c3a7a3c6711ff13cf60db80269e7712847ea4f378e5e1e32787c12b00f93bee24884089df3124482e4ef78b0a0f7a77ac4611d053b5601c808a9da71644319456d8ada16342ac4ed1805e3c8a766c02f010d3ade02580929d6b09dc0444ead8bc209dc11f4e9b89f63a2e37083a120a93a2613d8e7a9d0f177c13d86269d0b16441f54e8380720f7258cc04b011928ae13b8e7a8fd700bc3f0c277010d1f7e3358b188f9b105c21942358d5608d235cc47f14551a9e3528ef48b171a942c545898d4a1622232c6a708c91a8635086b88e531a8c39447278d461c9a15bc2a5056d1ede15690248e3f1c7c20b8eac8f631edc3d847bf8f9a1efa3e8c7e10fbd1ef63f087bc8f2f1fac3cb465f8fa2197a740c07700ea05e273dc4231e1d18863548fb287230e443104e398d5a))) (q (q (ReplayFast.packedGroup 6 0x392a9a6c6ad07d94d2e1fb806ca21306cc8845349884246da9a3c4930811447e24585e7223d4d1615882ad0205144e28985291db94d0e0b7808ca68304cc0ad92830e414cfe1128068a67b096c78b50b5894a42d221ac51308694cee20786168c8f191c2195339883646d299bc6b5090d4cd634b82c2a66710041f5533182ce4052997c011004a07a2996c2b903d54cae331866f0af942467de9090a6530fb41fe53278d5e0304173532586fe03bc1c353238e1a461a8b8c6ad22e10aa6023808c838f0aa415281c6a6431c5c09b8f428f5310943d4531f9db2352295ec53f035538ae3a78e2aa007095480152af8d0a4af219ec761255d0cce19e8332a63b105c8af4e878c7e3a1a0bec2f102f94a6e6ff929aa4f714d493d52b18eba4ac277ac4231de91ae606386b8a0df013483741f98b4e07e2925c02924951ca61c58728a38b108c8e251eb8a7647aa79dc15f1e753be608a8ef88c431dfc31051df8602477a8c9c697232515b62f8856c920b1abc4824e278d1a389a98dca0113861d845015319858607aa98bc3ef08794c561fa843ca6270fc421e5311893604cc265530f876a0a8a986c39705154c2e38b9300a61318fc3124f7d9efa18c2983c3f120694c16122807ea60700d402a5301893604d426652ff8242445297ec1310636057407e52fb82be128409880fea5f3161431252f79fc6470c7ff52f58cca1a342d185d6a5e716142dd4d55a15a3552978c65723154bbe20e91b4a5db149492052eb84f64392974c27713154b9e2298934a5cb106496152e3882e10c2970c41908614b7e25c8414a5bb10642828430a3f310648fc52db891612c2811c3d520454b66064818300a64b5e06a8914a5ab042489950838212420a969c40308614b460648121225d4b3e34786c0a59b122c965c41f08114b262788740a58f00d47cc52c5819a44ba961c6510865138e24584e2a583111423752bf833201aa956c48b223d4aae143898a82fb4aac0be91369e7b0f4c0278f3c9f33107c26b4cd3825604a46694e938172035a715c6cd255a46626f4c0771bd1378e6f1814f1c551a9e36786f68c3f3e6474941f983f2187c35352bd869617fc37a52bb85f21a8295cc0c103014ade78c8610a56b0e7414152b38d1e46b2958c67f0b721a82957c2f70cfe0cd436783b7255b1ed437a52ab8d060ada160c69705814aa63c083091e314a9e35a8d829b1f01dc03a8d9b062a363a952c13725254a8e34586c0a5430e943a147298e9e1b34394529f873a0caa94ec39d0c694a6e00e800b21863d140f748839106225a44ec14f10b5220e4418347113903ae11f823b080e03aa94cc7d10fa94a5e2148086a52b20ec2dc8852a5271c3c265529185fe1a6c0ee82c49d0b0fbc742528b8d224a2a947c39907954a3632b8432a5170c0c36350cd884643327bccf7910a51e6e7d3879aa32301dc09c819f232204fa944c7170c2946462088301026e0b0c8c8869d098d4a1e1e983d524154a1640d8819004d3dee184877b1ef54026183819d20114a0e00a808ca503047403e527f8d1e15ea93ec209051549ee399816909f549e618582e6a4ef1fa47018068a4eb0dbc1e651438916450a939c029057208940f442f385420bcc151527183663c6a937c7150cf5499e24a9266815f127427b409b813602bc0744b4780622d1a936c04b004d49ae2bd81aea4d30ae411381e8a4cf14ac27d526580920a128d0c5e72341498e299843a857f0c0415f52618196062a0ddc1bb004d497e022806ca4bb179c77d525b8e4a274a703c0091c0d496600b83d107d5495e1f89255808a0faa929c0c700b5494606385010359493e17f82bea49b012c742524b843e06dc0f452498aee15bc33d52479e7209d431352458a0a10d2153c2a7071a1eaa921c30101b1490632b84369d07108c741523f883610ca91ec5eb230a400420a50cd80724334043523b83da07ac0dc9239857a19ea839c03f20e63f8a91bc52308613a0e01c8e83010a11748e54f2f805e3cba91ac03507bd48ce3748600a46314ac21d4a77876a29da917c40320ed48b6222922b818211c2914c66508b1489e2b98618a44b056c58c52238942119c910c0a1089d487e2988438a43b033c485521b8e1a186290cc4950a5a4572880c04d2201485e0b7810495eb0c5457a5215816a13e2537c31514dd2d1e019879494ef149c0c74a2794ee289c0528b46a4270f4c20a5211823a047c6a8520f821601e2906c04b07d1482e05c8ff8a4130b7416680daa40f1ef43ea520580124412901c41b2403192c21951fd883a47f287ec10321fa03fa8ffc41723fb149421851fb804207ba8fcc513086147de8828068a3eb032c48a51f3866226628f4c4231d052e4e107805a95db1c5c38a8578959313c41d38742949711c45194349933e26f419789aa867b0d241a7833d16812926525833314920cbc526433394960ccc19c8aec958b2e4c56485ad15892c2e5878b0b0b662c42550c14f062a2a8258ec41923712bae2c886330506012c23883ec9497292c575834515e92bee15682ab23d12bc658e868715e12bce8f98b0515e60cbc57d51f3a3e62bd419d8aeca3e70cd41a38aeaa3e302d40c051ef816e02cc01351ed883a021a766c41d1d9947ae09b870f099d47a609b83c30e1e0e02731c2631cc5479e2b587cea3cb00bc01c8c9ca3c7) (ReplayFast.packedGroup 6 0x194403980cd0002016c0548485225e086c0be83531fbd0bce0b9862526e6106c20b84190fb219449de804b09520aa4202805303064df421b8fe50a0246c448290851a323ce413a824d229240e4179823f05463fc42b183890d4e1ed41db51b180964df49a9816723621254233846d1d6e3fb427d827f0c5e3514613873507d64524200855b271d4ef66ad8d6102ce3fb47f28d628fb3014c6108c1f1b12357c6be804b26fa059c8d8846d1d6e09fc17393bd1aea1f0c32c86571b16360c29a872f1fa21f629dec1671fda362c9d0c6591fc94dce96193729faf0b9c0f98fd6a71f0b9c0f9856d1faf3f5c2ea537382e64dcc8dc8d7ca6e746d46ba8167240648dc9c78d888c4b05cc3128ca727424dcc65053a18ca21f0a9b9c6511436328c0b384372406148c6548fed195542160ad91c0918b11844624625a77a19440b990e30c4a286c9b98d3c9f9742041618697099d18960b993a1018e00a4871803f0c4a08a403683f3210a304c7e58c02a10b3f8c0b990e32742031c9e2803f278243843128229277a19440ad8fbd03324214867c50b13d5421668c8d7f0132177c86790848c4b05cc87193a1018e4f149de86510c4a19e4334936708ae232a9e2d353180a3f2c60a462582e64e84068803f278200a49de865121c64f0c23a83f70c4a01b45c3821f271a3ef40498aa3074a13745cb53c380ea0f4c8ce8b1902ca3ef48d38209120a0fb29d0c03f278200a49d0806907a64d4c58c821f26ce3ef29e0c02901a64cfa9dfc397079118968718d5b082e438c60a8d5b182635ec87086251afd4ef60b990e3163a35f29ddc39705094ee61d78e46a76f177c2108408a76b159412e8215229d4db6090907688e70eb4115c0cb26d905ce0b98d6b0456327c6948dcd08e6355c001913b23394ebe4de89fd274b0e6c3a1513b84ea44ea9d1c725172d4e6622e93aaa7071b8c194537d87d20fb42c88400a6f716641f6521d882e46d2908c0cd0905463e37490398bc240e2810c2792041456608f91308f87145c21b4643892a45622c4c5df0c0910d639a86e68783152c3e1858882e7190c0b942a98ca2463a0b9c1730552480c699417382e6194404782a917f20f0413a8281049a4474697918d1a4e012c58c859107da4c9c151843726fa3f941d485171a6a34ac35f9398878346748c68d2685534dfc0b9c22b1a6205cc9c18ca71a820854047826f048e255c116830b243905ce9c1822b086a196432b8d8b1b064dec140808f194e34c460f80c902e60f046a8827124220eb4124892912e240244854173855205cc8fc8d7c878307cc17382b90d7e0f0406a8310a6f708ac6538f39233a00b49bd83f913154dee1498056886b10d458c937a886b34c496a8d1d02de10d46be537b8f9a357a78dc31501d5190e9a98c21231a3012115c643274a190c9d1822b223a35a41f98f1a8457190c6948d57275e190c9d1937b1ada355c210822aa76706dc0f7422b89a206f4029822aa6f7190c9d1937b2763467c9d3537b8c8634a46ab937b275f359c9d6c50f08c24eae0658482a6f74e8c321824d1a524eac13a93ad02de178411e823f000a0c4c9bd53ad8c864ea469453ab8c8634a401f809302de4ea696a8d14a74f44746b453a59a721ca49d146258b0a157c31f85df0c0616ec1468624a747190c6b5513585ba44d27e5c50b1f9506c60d8913aa74301ac7ea83f6a73f0e641b783c6a73b09e44c95049892641229cdc12109694e66397852d0f1d3e5e1678f96a72f0d1c0be5395813a009a9c9c2ab055e07ba987c659261d4e4617082cf01ad4e2616d817a8c874e24698864323fe357a9c7cfed1b154e36112821f05cd42160db8029249607bc1229084a71702d41735389a31a190c9bf8d2681f302ec07c53878bc2094c7c346438c8634c49768d83233e4e0a321c64326fe1944691918f8aca09748c78602a70b195c50d537f8ca23fca321c64326fe4e0e9018d88a7030e74142537f8c8634c4292919f2482360a810c24920414da62f39368a6fb10dc21984190a4a34b2321c651005200fc32183f3045201bc1f480b92292156c06b830f0bb5190e9be8642a50700840f446438ca24a0c32184370a4a34ca9bed19f0ca24474941cff31a5d46c60ba879b85023ada394c56504ba17849be91488c4f05bc9418104845718fc2ef824d04f208ac30286270c4a0a8415182f30e521e6c8d8537da2b60a4c7c3537ba0d2041c8d453798922043c2575377816a02743905375850205d404953738bc24dba0f9c22103e54dc604e8104a6db047c0c7420d8b260832926c249062a4682884c49b02013c6e9268d6d00960fac2ca858307d20f4c126827926e2359c23684671e36442469c4f1b9ada0934014822900de3c6c80a8fa905093c6e014807526da009c0d88f1aa6e309e42ef863f084a18929b7c56504ba180a8e1cb19238646729b6c16f01454dae09a8100a6d309e431240f9873e03e40bd536780ea00fc0148fcea6cb00fc02583fc9bcf044408e812b1bcd44360f3910ca1830034860536385560abc0f853619b660fbc2ce535fa68a040c05090daa6bb048c0978e3ca29b011c8a6535b82de4d66049801502094d5e1e983fb10214d562078614a6a71ab4357804b07d9393e0ad81009c5304ac0948e289c5f38bc0978e4e8c8f106c32353518a0a147472a534f8256)) (q (ReplayFast.packedGroup 6 0x10ac048547984ee2622a3bc2ad055651d64cc89a306762702626cbd9042a3132a39d2d517e93fae15782b107a63faa313c4a10c4d29fe53f833b14d551c609a9466a8df0b2c16c80daa8db1a1c353530587020dfc0839304a8d724bc496832f126151a60648916a8cf126c9a24be78c962f9a86cd0d90e2218620ddc04b07a601d490683eb120a16540dd54658ae24322a1fd43f1a79518e3c8878d0d7e1ccc17351638ce2458aa30c5530b39517e34d867aa8bb44b427d545b8d323d528f3c57123cd51661278f86a8af0c1c06d5455a2a2327a7e5c3011f95514e0b78092a8a312840b784f8989f313c267544f856a02b2a26c4a102de03fa193c491021e0c9aa25c697058d512686d940689cf1084392850d08c2139aa23d343288151166ae93ad1af5412629283f3273248325facbf517e60b9a5e2cd7b0d6a36025d7c72517652eb604c811320912b5e56b8bad0b722eba320c5850d6a19045e25443a106359aa20d2d51a3d4bce2b092f2a87f1c946a2543d8c8e361aa1dc41b083235faa1cd2d51a5d50de30a86190bda15f20e5c561039537de0888df6a76f0e1c992813a8ca705849db442f8ca610ba9f6c15b27d93dfe3338f7ea7af018c9eb5435816a05eaa19c70d027d50c608280ff026241529e2c717278950be2778470a4df1c3c9e247058e0a49ba9bbc13526ed144e28f8512a85b148475d542b9d964bfc7614f5d8cd63d72a14c6650be9313e24d813898830c1c06b4b91820a04fa563cc41024a313a562cac5172a2e442d88ac6928324ec4988759128132fe0948111197d509e34c84510cea15f2a12cf4f0cea115a99bc519266d508e35a8527090d4f760f590c127b950867e08e4aa4a3409404c87d902864944053541fa1563af2a0ec04507e20fa2103d1a7040e0b9aa0dc2551aa950669aa905fa0be132aa0bc2551a91505676b8ef51d41504e90983fca7b714ac9ed5411825e4076377901ca81f0fe42ed4b8997121d945ac540d8dde12d2809c52b2025502e24e84fea30345e48c0540987e60fa2a03c7170c2d50163368450a8070e6c31a45d98d5a1aa42ec540185ca0b4c06b53ff85560abc0f4525f87e2497a9fed0ab1cd54fee08180a10cf54fe61fe843ca7ef3c64362868f09993f7e1558fdea7eb04d4390420d809208329f9c77f21854fc63a4817ca7df1c8c13387550eb627b29f6c131034910be288842e9cef15942af8e76a7d716448068b9f0c623df423886710e814fa62138408a7cf04dc1c04be5802a0fa25f1cbe517c60b9a9f2d10108da0fb2300c5df0c7a18029f1c53909954f860948e8ea7bf04a46a453dd86c6040a9edc4951d054f6635486ab0f1d4f5e7e78f08a7ab06bc05a81aaa7a70d1c4b653d1a16a04129e7c53d08814f368388d48a7971edc745878ca7930fcc92f40eb862a045c07553c781324122193c6eb064d4f1624d813509954f0e29b8438a77b4d4c62f51138a56444a868c00d21a14ede01f93c10052438c1e9935326ce4f0a96dc50925b54d6e01f93c121c13cc6250935a812342b4048463b8bbe18ec798537d826644229b9c39506be1eda965c26f12f546c66db8eb6a2af0ed40c7513b8272133a548c5b71521168610485a08fa7126c08247278fa61c9a846c137099d3f7e17e82e69e1b09bc4b9423f80523c320b9c04b07d602a68ce8209238502467ef8091015205cc6b58d151ada177c0ad824d04f208fc6b2824d0c7e177c88f908d2342359c6a48313026246a211fc1330936393c189823e9fbf024405481731ad634540ad8fe3193e44ec6b285e1049a3f9c6b78f3b1ace4b1c6ab804b1fbd44ee0ad8fe3193e421400a8fde81d3092478d4091815205cc6b580910e5234e401480e9193e01cc00180351aae44ec75b4fdfa362024a074c1671ace124c0b08143001200a464f8099204a359407492c70226355c6a48fdf26fa4f146b64fdf9ace11742389211088a14348f58d6e812302a46b58173012235b47ef8b191aae4b2c6b391571aca4d1e24893b6a59710849b951579632355c87193bd193d3f7e0548d6b012235b42ef817302ce44846b34fd7819a06c608a80a6812302a46b580910e5234e2048c0a902e64b2c7f18c9f1ad6178412681b11aca12442048fe71ade3f5c13a8eb701260fe4048802d0786015c148829316b53f5e8ab8d6a83633f8c64f8fdf036115d62978495206106c67f1911d1ad230346048075012609d413f8281268e0f4c9be81b10b2215b4297849508da119c27d87350cf615d47eb53479fc6327c8a88d56a59702a46b5817302ca059c6b384931ace17849a3804b2596355a9a3cc0d1812023c848807527823ce413a93471aae0f4c9be81b1920a06c401353c5884a4dca9dec4df08ba4d229c7c63f0bbe42329a3d169011a359c0ad841f0bc24d1c68a462f8c5e17529b9c4931f6546c613a9157a2ae01ca7f8c517022a3f1a7efc02d00e53e1628287d98922045425747b58c96286a312c0dd13e5158e35786ab09f910de2b0824722b50ede1f58b190b2a05940b082231e1201c2179c48b202d02a60b9862526e6106c20b84190fb2194405482f30f8635da179c62526e6105c0b9841b08321f6432880a905e61f0c6b88167223a35cc2c88f851fca35e2179c7c31ab102a6312817326e6106c20b84190fb2194420282f31afe137c22e8fe50552) (q (ReplayFast.packedGroup 6 0x455e1d2873e970303748358b80843b0bb410e400f802e003c036514b84b6098c738513f97c60a127a8c283072e0e8c0d64c2ba6362f2e89f8f51179630aa89fc7510eb21d2c5bc51398cea31d25e5c76b0eaa1d845e5510585b219e423850df860a4efa595cb0316521d3c595506ba3b6157c2b08d409f6b3ed422d502f8a1e4982806c5030fb13fa622989c48c5718ac104946089c7118428184e29e6f1c2c86f4ed3894201dc9094d3f859e5182647c33b02f932369a1816f0c4e01249c090149903057c8e04c7d8d1e1b1a62cc51f0fb1315e0b784fa98ab14d479b4c53893a127c207872f2312184c3188707229531468568d3e989b1c348c44c47963210ec277920c977b13ac21f4b7b807e024a2aac2050aaa167a5b7c24724e129ae184868d0f0a1b123cec761272d087615b879d0439292633c866908a10cce524833314d6297c1988a6094d70d0c19b8a6a8eaf2dbc3ab8b6b0eb22ef23abc7570ede2dea5b7c76b0ed21d445b740b7816a02dc0464c339a9604546884c319f86275a617cef51ab130ae3a489c098274fbc4f845598bda1562601c51d1fb92f9e24a906a97c73ce41d1808c97c32f849a78d2e97c3048408e8d7297b300a4882806e959713a420a4ac38e16462255dc52122ad2ad622580bd01452ac634786c49463259c4ad829512b122f61cd83950dcd22ee02583ea870b0c5477c40039856304c1c280030cb2192c32b90ad183215cc6118c270bd6429c60791b5082e51dc60141c188ae131a001c8bb117a0b2c16b822d00c210ac32c864b000610040e0821514622ac458e8c80956308548e490ed186128c6030867305aa17ac2c8863114621d0487691c91865070662a8a3118a5000e32b864b0cb219e416c81c10006315462985eb201a164489f84708007192c10a8ab10ab6015c001824703892ac61568ab505562ac40308669059619e42ed85d70d8a164455d8c5915f6114455f4abb865e0cec55d87811595070633b86690afa070462848bd88560fe48a882cb05ae08b4626895c838308541558ac315620704a4648bb97ce196432b8be917c62f6420b85eb085619a433c845707f246d458e8bdf117a22ec8c28be097c70b2c16c82d505ae2f8c518c5eb28ed0e166098c2b070a28c221bc217086d0e1685682d70596169411980610cd219e45e7821b0f9a462c6018bed00963ce413a82a1048a52141c2845915a12bae1348384946328c4856923f184528c66098c2b00c219a4165867905b230bc575845701b203345184aeb8bd60b5c16a82cb0cf20b645f18ed315d647241414c2fa15a1f3460142af80ea0abc15883d324d9304e6158c2f0016004462b90ad188e10748da8b1d18fa303c6098c898bd6461263ed2031845315e03090e3215a2c746094c2f985e311c334867900ea00fc7e784571029311e8568bec986f118440b4c2f810230ac16b82d5185e0a0c62390ad17fe091c0d98c371e2e306261bc24704ee30dc1f9887d1fd5311e1558db5215a31f2617cc2b185e311c62b8c7da5e2306262bced925e2315a623c2af055615cc89c4c379cf6521a617c08105ae0b541358283290a40ba615cc1f158e01ea600c2771d992fce4038803065e202a4c3c9a513360cbc4d84385855a0aac38b8137070901862158061012201844c38c2f0ca23fcc615498784ee01844c3824d158f092c60f498785560b5c16a8283130e01844b5827104de0cb40de8ac70cb219443258657188e323c6468c8502fa2654292898f0f0a1de44c48637053a171c4ac4ac785ae0b54141899280c35224563405d80c201740134ac7958e52045f986590c96195c6138c23183217ac7698c03082e4b6c8af8c0e97e72fcca408fe9184d2fce5638993180230dca388bf3158e520413c8c230bd618d43979083182530de5638c0f132609e461185eb0c6a1cbc9228c12958f51f4a408275261e300456387170e1a51f4a408c2720f231f2563d305158e32246008c3704d251ca61bcc1905ae0b2c1178bff042e259a563cc0128fa520415682ab00fa3cd4083810b070a09a45639467186d4c1616b82d5050a4e7c98292db18020b54a3e82cb055a0aac1e78381020e01f413a947d29024c3c613539f99120b54a4082cb273e1d1c1da83cf13794e7ea3e939f00f6309a9cfd48105ae0b5414285eb28fa51dc03d931d18054c16a3e939e9913322432c8c0105aa0b2c15682ab29160f3c6138c7d0e2e4c12a45c2d705aa0a14644947d25b64e7e03d8c0ea5b7300438685eb28fa5204165928900f647e4609872f1fda14b4321939f0f19322696d94810a3e12a432b865905ae0b54142947d0856105c644948b291b01ec60c548b85ae0b5414285eb28ee521e03d8c02a8ef0b5c16a867905b2522a644c2cb05b23224632919f01b61524a348be8a5b7457ca404c01a90230041d6948705aa0b2c1e382ad05562034a3b8999134618344de8339062a19643749481291a2fcc6138f210e16304c96d8c0ea91b51f403e5487a90e3006a448c00a917164489f8aeaa91351f403d5487a90251f416a82cb078e0eb44b8547da8fa52161258249180151f6122824b28e70b5416582d905ae51f4a409485181e04d4a395485a8fa041ca4094838a3e3f148af548197f2092c03d8bf89b6b09a42b98db4a8ff0eb4406547d85aa0b2c15682ab06fa0e1438683cea8f7) (ReplayFast.packedGroup 6 0xee407088e103aa079c51794a9102637dc9488acc9bef1abc9438177004e24148d48ab49bcf07fc1b48de713b9204e22988129bcf0a644ba4ae587ae10345724a9992563f2c4944a8f87aa132c22c49e193c22a345478a8a93c3278454c8763152930fe373902296ab50dc06e4b3987ea0372572c6150afd2ade1cb83ce9297092c4a54aa587361d0254ec39b0ef60f3a37dce7b1a4d13666f384d91a2e042469544d38dbe3ca2070d24303fe0da407091df0d3a134c18082ab0ac6035c1dc94051e11158e014856289b304847b440e189b209340ff80e106d225ca26cca9d09a61bec0ff915503460dac1b684d91ae92a760ff8369049625d2517c69103fe0c0454e86c489572ce42558b3481c30c0406c81ff22aa0ee40cb81a3154a0da41b5835906da019c0318a2f218237dc07e8ae501c23f7a517c1ff06d245540d184d30df60dac1b6897509b2452c5174aa583fe0c0454ec3c301ad28be6ba825d1a75269e208840b004d254e3a487ec89a752a4269495188221332269d24303fe0dac1b684cf23be0da401484d30ac7087c6fb44d383fe0dac1b6835905562b948aa819707723c241e1937d01c3158c35486af09a630fc64180e112a1136626c8934822304540888d7881c3254c4d380e1126e27863af893e934f26bc3af89a892a725343af895292a324f44d680e112a1252e1238d3a8f634cec27d46fb83fe0db41b4861889bb42b46b941ff860213740ff82bf043e03620ffcf7703fd1a9e413880105261fea0ffc30121ce42044f0830109ba0b6c1e381a32102275ca57830109ba0b6c1e48747078e065c0ff908109561bec5528b55071a03841a086cf06321ec43f382c30cfa1a9a37dd4af09560c0426e82db07921d1c1e3819703460b8c0ff90810cfe1bec4d385b70586199c34d894b145d269e3a384ab0cfe4aec3ea87d1134e1a9e1a086a68df72a7455b838d01c20d0436786fb0d4d52be26e830105b60f1c0ce9081126952b624e84faa93f1e0c1e64fcd849a35427e5c28d124d19862dc92ba89bb13748408661079a067449a4a9b8ebe1d3454d466186020aac33082df1fa2035a7b8c2491aa113761808f7109b925562858fcc9297041c7e591a918651376083866107322b940ff908106020b0c7bb8fcb0cce136426e91a918ea134c6a681291ae113760838fcb18651366a4f89e089a7137426c895509a6252a4f4cd551a9a14446a444d989aa13644f44661860219847ef54ab811a0a0a075c25501d537b61808deca9530c047b8537b809e4dea547c75d151d3dc60d180d69bef06dc0f64c339ee230cc0958df698673dc461954a79a9e04ac7475299a5321bcaa52cde51a9113764f889e509ba2532a51c6a90d561e1aa50c5730bb52a3e54c8769151d2b96355839b1fbd198633082c295c3156c5728ae08fa705043e981389ee304a40898f709bdb0b0c33380a29783042c6f64ae58b6e16cc4334ae190d223e42da88ea95bb2b745728bc315c22f02a4fc4ab13ad5276024808c83ff0c041ca82c30cc641520fdc1ff03f53ede8d583ec8c5b103c27f8fb70c5a0e94298873ea93717cc20a54998a3e04947e351cb8e163552042c409010a12248e55497884647a498d845d081e409aa4acf7d230d425e01c8423212d524e3608dff0d161842a48c14b211d49e601f808f00d601b45f180b724f1523e20e914723d2135421841fb83f6009a340c6810b661a82a46cf11120a11bc2248104a9171b7439e505f892a1c2c82f4f2b80ea3caa928c11524a1522639983a309f5521e58c808d008e11d29a8c30927ed1a0e341913722521f52665d48726a2332aa43c217042a3382571c42315c53b569638e329bc70f4c1fe4bbf8cea19bc2534ae18b5e2b82571c27d1da92b7656e8bbf15be16a45714bbf8b6e16c45df4add8b7216b42d98adc8f931f243504d9b9bc6366a1f2c5c71c71030e482802707ca030c23a40db80a6036a70ecd55062a3872a40c1bf18a151f60b18169271951de31a86310412167a904d209286951ce20790cca05f052c817546d8d2a3d528b5c09922d61f62778d41b20e139de140809283970ad40e54b4584fe36da3d6c6cf0dea1bee3d683188df339dc778465d8df2197437d4b4186a20cfc5a0433186620d2c1a18b44a6c308549a8c21b18a115962b28c5097971c8c5e552b1867651b2106c22104194a8628f93508d7308249b0433d87120cf223dc6b908f53a1e2148e86837315bc0dc457582d215d288bc2f925612e960608ba4817b02f488b4c4580c23112638c00318e1491e21292468c531094314523ba72648ea264c40f09912e2e36e841495932b24950901497132e245c54fd781323f5a271c41f09c551960658486a73f145c2575397850e2cca6a8d0ad1aa14d3e26a8d4ca63700e43979097a12e18c28dcc41d23714c3e20f91b88ad7023c8d190908ab315aca3241b98372165c2ac5305848e0a8296dcf7d05054afe3188f7d200149c61da8d54a45319d49144d4da15a3532876c21b21d949b61f78438a11f10a487b4ba9809a02741f480c10e412e7e1f38b9f211d2e96277908e96cf0fd49e74b6585ba0a0a5b0cb6116ca2d9c3b28ba896cb1d2c3ac8b6496c32e8c5b0874f174949867f1803f257d25ee4bf89830bf225ea91fd11d1ae5476e88e8d5ea3833bd46be515f9e6a31425c0c4531701))))) (q (q (q (ReplayFast.packedGroup 6 0x10c626a87830861135626a8431887e10c2589c48b21e110be20c842e89ab182428080110016105424490ad12d61ba425684d489bb2afc2cd4431846e00a42b98400846f077c26e8431046e1dfc55547999c52047c9ca423789ba25ac11b81df0ae6182430786930f322f7c5898b4b157d2c4e2b785731626166a5efd49315892afea7d8e050c611376218850112d615cc3748abf09ba321c9708ed689bb17dc55f800312d615cc26e4abf8862004400585730c121ba455f8c6f18f6306460e8bde98f7140409584b498df2afc218896b0052004400585730c121a4c75e8ce1298614cca5c4abf886225ac01485730dd231bc55f8c7b1dae2c4c9638ea09627002c00486091626484a55fc501215635cca698d7a886325ac2b98abf086234442208d689a231104a0f4be9a83e35a2218cabf12d615cc2fb8003086213765f484dd215a4ce46c244318dd2321c6b98ed7083201e40948e8f08621c342888ee2990f42ac6bd850525a531be67090ab1949308e35686a915892d2e0058609242647545a54be9846e18245f486309697002c304951524261b649244b078f0252a255fc96b03ce15cc304860f08a62afca4992a90e1a308c21c8d49160e2d2c1a18b56984725ac229865717052afe4b581df157d2fa63568011001618245efc4150dae2f5e24e9248962753041f44af5893e492255fc453157e2e0c2dc8b84955725745eb89cc92d7077c555896b15ea2b14356856f0d262f7c21c8b130f9e002c3048e9c95eb2bd43568bdf15560044005856f0c121a4c20a843916261f3a57acbdf15561c0438582370022002c2b98609082a10e4318849716262bd49244bdf8022002c30492de97af16e44e74bd58972130c8794b138bee546257acc6f1916191c6434aab8d26183c3048573001600a455580090ade504ca6087cf0d5a4ca24b5c70b0ae61824a49495792fe255c149896a95571c2c38b82ad05960b545898aab290a0f245eb8be917aa0ebc57a4b138936504a11bc5730c12183c349823716261c2c3cc4b1385aa1b54008800b0e820a24644879980522aac5e790ab17bd08de36a86ab03ce0044005856f0c12183c34992492a26105424494c10946111c11b94370f9e1e9c38d837d020e004400586090c1e01e486b84d5805215cc6bc8ca11ae6195461142378dd21c343858777027e3c0c1998d4d186601e46a58d1120521e6477c8efb204a08dc26a8b12aa33000c8568c08aa2f0b6c2cf8f7caa2b002c00483e90892440aa89c6ab09a61052611c21b03be259a555c0530cf20b2c16b8233215a306410d8aab290a4a243868459184e19545684aab8cf22aac32286551846309c56184591551530635786d9298142561e8909503dd544639d8634aa1f207445f85b311811f8621387e0a51f3eac94754ef861653baa86c6d50d161dcc38c42f185e21a02a85c3a9053a28c2714ce29272a04b46954b1b942611fc58d54258d3250929cad395023a04846a553959c523492020c07700824e5262bc4a118ad542634c84b708a9541e1cc8397202950be32e91d7056d1e8e15b87a3173547be060942e80bb0c2c8f7805d01b14cce1b29332a49f075c9275505860a0f22a81c2fd06d20f1aa80c4950995440688083ec9a2f42b468b5107a20e024aa7fc2fd06d20f22a7ec6ad04120b9aa7dc631041218d2a7cc5550b3e0f5c01354f78bd618c2a06c521281953d67ff81fd25ed53ce126824b048e3502a78c5eb23a6408c3e78f2aa9df07f49c554ed84d21862303c55f0c0d51261349448a9d7059c0d454e9976a2edc3b08b68a52714ec9495167a2ce3cda935c68f24d5539e38794e5878631528b3d1e722cd538e29c94e0a5e7085c97954e187ea10e21f3c6af0d5a0f9a0bfc2d1059a05faa6fc6090829156624b84110ab12f9e24a852d17ce131aa6ec2fd060a07baa6dc1b3053a0712a6cc6fd0e0e408aa6bc7030e26408a915c48b0dd643c23d7c2db059a08ca3ccc6150dd212c2279d0bb25110e361268f32863313cc9154155871a0c640aa87990f5d53561cc817ea9a7122c25654d186560e02a67c5eb29254a9624a92a4a5a74b4c25653e989164fa2a66c4a101fd51cea398e82a99701141f9806ea9930c140fe822ca98f092c6984e839d06140497154c588ce0fb2a61c49d082953062249248a97f24ec14d8930a0bf14b482f54b980a6033406a845714513436a5c824b1a1916665f1817a87d7013c2cc83eaa97b145c92053c9805208a49e44455888e1152a5dc5eb219952e603d8d0c973f16445cf54b7a3de035aa5ac7030cf552ce493893b053a24c2a58c773230d52be0cb8faea9530c243615437873640029c5c3a3271550163438347056d4e4e1bc8f66857f0da415f50bf8d2242fa999c0ef06450c0e348830305894a468f780e08f471efc3d1528784924682921c3f10871485e20e841b1a11477e25f8450a2970b5c16a82cb05b22fd40878c0e987704940858c3aa1cf16cc4e74fef825a12ba7efc2ad0562128490b4ad78b0a118456b4fcb87ea498a7b4c04b266537de29781671fdd15962af85649bcf0a1480a4acd8b0618a2517cb6f18a126be014939291c30cbc0be4813800601ec60441ff93420cbc4d741d584ee30b2070d243295203840ff836b06da0754267869b08ae125c26541d588a6379c155830103fe0d641b59155032e) (ReplayFast.packedGroup 6 0x358c2738c190a5611bc60b4c199a6a47fc6b74c1787a6358c2958c371b01039e20580e696a73e2430848698b5a16bc4344aed9aaa139c1e690bb28fe34d2571c2010b4529fe411861d106129ce03d8d3492d715cc135479f8aca1e7a44cc88706762262431c8e910c616e447548a5865e3552419c8b3106611f445248c58e0a13323e9c42300f610cc1478e7a8f3f158473c47979dee363239cc3d31ac6102ca478e831b01139e27390ad1ade42b439c8797081632ac58e8d8121c63a0c685479787a6358a39cc4e707a6014c39c479587a61ce61fc881089cf10fc29c845307aa0f4c21f853308de42b46b188c51b011356008801924ed0c5e349857885df114c40a42b380ea127ca4d41e183a20784013422b85a23e8a0e0c045281106d668a81151ac9063653f832f068e29ca053c0770936440a04ac0951a361f6405385171ad1029e3ec809b8a0210fa04ac09b1af6029c0da84a102de063401b8c510bba182404a83130366458412141b5894201dc20a80192685063603b860b082a039e01180ff06ca0412053cd7b1a0a029c3058ed314563572053cd05094201dc01b8c51183a306405394d729bd029e0d98095062609dc123823a812b12842548bdf1a5e2f8406590690a3602b404a82b3020a06341bf409b8ab600dc97f8d2f0136341477a8d5d014e314488f8d85163a35a48c4824522b64d849898ca48137056c7f18ca5258e48946ae40378ae615dc2b78c19183a039c0e09249006e35ec04d8d7309164bfc69784531ffa140c08381151a3610c425180ff089e050c0ad845d237e3412053c48b0dd21c3425685071b0d026e2b9856f01ce09a4576896b01ce15bc2b98aed183a15dc60c87cf006e35ec04d8d1b014e132c09b822a814f029c6c390831a5e14e43238d68814f14eca1c409b81ce15bc2b98aed006e35ec60e8c190aee07049248431278a04d49808721088a050c04d8d870a6e2c746b4409b8c361ce42738d5d00960fb48d5919c806f15cc60e8c190aee15bc07381c12046026c68d8077006e35cc9e28c890a5614b46c2943d1ad100de2b9809b1a36039c60e85770ade070421892fb1a5e30648119249006e029c090922f0fa612a403b849d02de06d2053c31b00ee0c4c24e8143286253346978107026a35cc83b8403080e029c68281b589aa3f8ca618ca516a6357401a83dd08ba055e229844e814f09dc8508242813700dc18980e70ae64b5477c8d2f264235ca01bc4d101ce0cb42b98c1b182e06f45718d1b01324b5469793211ae63be48128491022a0c5c25980a70156026c1778687056e1e7c3cb879502ae00dc0da800696a7119c3168eb695c715cc60e8c190aee15bc07381c1204610c49e8814302de1f4e39c90f51b091ce68478d04838309a460e8c190bde1c0c0e087d31ae62b8c6bd849f0dce1cb439a87391b0e2d4c68d8bdf1a5e2f8429084af080631bc9e89371001a008404a80a7015603241598ca5271a07a2637cd85028605bc87b8d0497bf04c40af91a896a714643ec4ae3a23e25ae8c48d848fa717bc1d0c2692511070618986e5063e346c77c8d73038250e2115d0831a5d070609b896a81cf15cc60e8c190aee353c11580e71ae604b41c28d1b00ee0e8433885ef094a1f4c74581c11af6447c6c2904f157d07060af81c10a0214d425a86ef1b0d070662b84fd1a0a117476981c08fa715cc6a780e71ae60e1468d83a1094a17bc03b822b183a30642b785770fa635ec0af903327a11f4e2b98d4f01ce35cc1c28d1b074212942f7812d223e40745718d851b0e183c39586e6874315cc6a780e71ae60e1468d8c1d183249242518573183a353c0738d73070a346c218812d045630642b785770fa60e846b48b5327a2057c8bf8d7a96a715cc18990551d160e745a991531b092d4e2b992871a9d0e8660e8c1916a650c49e8839d07420c4c8a992871b092d4e0ca843e95c704b424584b30dd21852073c22b0ae6307460c856f0aee1f3c07381330fa625ae338870120211f4e21890fc838347a46ae40e781ce1c0433885731a9e346c18a8113183a15bc2bb8c190f9e08ac82e84931af614bc0e040e78ae6353c68d8315022615bc2bb822b06523fdc60c8c1d01321f3c82e80e70926050c6bd852f1ad21f4c7aa84f88fa748645a985231b0d0ec696a8d1a845715cc11586091a9e34bc2b78577076235cc3808d4f1a5e047c60e8c191bd601dc68d813906520c5442243b18dd215cc08f8c1d183212cc24484911a36503403b8d8729b2537a115c5731a9e34bc08f856f0aee0ec46b4896b045635cc28f8fc509a908ae6b48d2f1a9e307460c91f91af61f4c280852d04551f4e3e784c70fa6132a4b5c5731ad234bc8fe8d0489ab46d46b443b18ae6353c697811f076235cc97f940d1af6402c6c343b18ae6353c69784d50a0214dc115cd87076208aa26ac573183a15bc2bb8c190f9e34bc26384cb09aa1f4c682896b1aba490c481c94519491f4e09c807728a2315c0b784451206432401187d292d7307460c87cf099604e42638f5508ae13e41ea814321ea2b8c6c244d58ae630742b7857718321f3c2638d4f1a5e047c6bd85771eaa032c2878573090611846ae941d225e3292218c2b10142492211bc2cf0586492a0acc15926e1077e2b9823700521004218896b09aa1c340ef843f0a7a2d2e3cc81412965)) (q (ReplayFast.packedGroup 6 0x15a434283cb0e8e196c45588b3110e2e6c90382f08cb71a14512865b11e6224c1a387a28cb71a141e587470d421e743ed888d0f7e2e6a2fcc1bd0bf6075c39385f90ad1169e413843d07a60cfc1fe85d1105607e40fe833f045a0ba4417843d07960f4c1fe85d1081a173c308867d0da21e241d285a5021a10fc298842b0e8e1a843ed87cb0b4e3d043a2861b1196196a2d3c1f903fa0cfc11682ff059620bc21e83cb07a60ff42e885cf0da21e241d286ab07ae0f5434f867b0e560a1219fc6d107a60f5421f882f079614c423781f903fa10f42e6842b0e8e0fd4033833f045e0b34174830d05fe1e2444585a716724cac2fb87450c3611dc415874b0f92196a3a5c5ad11aa11f441b447791f211dc46c45a783f207f421e83f5067e08bc18685cd087e20bc1e58531081a18443e285a70e9623e23e2c7c50fdf207c2fc88268f8b0f4c1ea846f1d6230dc773474b8b4e23c42d488e8867f10f41fa86d103f207f42e6882f0796043421f85310a7a103400c874b23a63df4318872b29561de40a1833f0f8a1fbc0ee93b68fdf0f5c012801107aa07c49b192388f8b06f41e981d703b609a439385a70ad217e47588edf09c63b9a3a5d2f7050d0cfe11281bd087a0fd436881f903fa173441783cb021a10fc29e840d00321e2435583a520b20a0ca55833f03ae076c30887270b4e15a42fc8c851dbe395c5a291c71c350cfe745882f0796043421f853d081a102c01186150282040c19f861f10a10cfe2058023067e040c6a8861f0bfa2102393c8f1115e23e4474887b1121169e47385a70b5a23aa368c43f105e0f2c0fc81fd087a173420683970efa18c414245cd87ae0f4c46d438f91a20e3c3688727226d07e620688790c6a239441788311002209c41183cb0e960e443f787c50fae07e440f85790f121e1c415867f0b5a1a8489b82fb100a1fc415581dd0d36068c572889f2a0515e62e6857890f320bc1e588df0efa1dec43c48e587ae0f4c57148df901a200414a882691b717242cf48c385a20b8411940c19ff2030427d48a980a60ff2445c6870cfe224a43dc5a90f3921e601280110032008c39c4877a9e61ffa39cc817250917fe1ea83d320c115a647688a911d61e74445454b8e721d1c41788231056207c40687ff0cfe0bdc2ff854b0d42481c2b44579881a0f5c461868d03b618542bc45fb8bf621ec43b88788bf72b842fe85fb11d9232e2fc881e8cfb0f5c33e86850cfe15fc47548c78d7619ea442c347066a2212461c3d7184d215642a85b910a122de207917c90730b6441c443b887641ca44fc39b11bd225609b929291130f54a6148759876452a437c52d2549134e35584d28877498421d434b86962d02435c30f1ead09fe18394ae816702cc6f6420d84fe083242fc68b160d0c66224831887971ba41e54859a7b2518a426c4232635017e02f93d690730b449f245d98bb23832408c12129051356207935e87cb0f5c1e983e48797139c48083ca88ef11f441c43cb90561ce418486a908ee21641eb83d309aa22dc1e582d505b60e6c1ca8fa32046430c44a889f0b4619f4346833b11861fa442644d58e720c2423b8859065a204426a87e90b8a172c86186c50cfa2a74426c8fd10d623d447788950bf20bb4423c1bf0f4520d60a78d0c88ef1ce46148477034222240d190c3106a213223bcc2910b2102c1ea83d3108e0b7416a839b07320e5446f83b911ca227c42f84fb0d2211dc44a88db06764d3a423cc2910de139c43a840d0c2a211ca79487590ea1d8c43c486f98520c241e4836f151e139c46387631195211e8618c1a867f0cfc420834110dd0cfe1aa833f108d1ce639c880c985320ac27389018eba209a42cc859105e30a427348df881a102c16f8395187d23463a8874b12012166273888911a21d2c465473989ce21641d4873890b32164468888987aa3f1242cc4e711be2224688885909ce1d94465485987aa1a3c808885908a140461ea84c1202123ee1b28e8a91c70e9c96444d589aa378a444c10709ce0ea444488e30e712226273876508a6232a41ac889014a20d2471c40b07aa3f1426648df91be23ec3b788e291bf1d943b388dea0530f542284c1b804a004460d81f09a23344427350118d1e114242cc4e708160f5442c84cd0ec221547e2c68f08ad2a3e205868f151d3e8e2068f49872e500a43bc5f910ed3be63fa8805014a1fc2570c8e90bfe23ea431cae110c53b5e1eb8025002203742bc82bd03d13b4e9a593569d3b06740344e7980a60fe2714c69523bd0a261d382889bd710342e686109a231d844154c87859e3d22473c8f30b66239a576c40d07ae0f4ca8b486990d22bb447c4c7b8d561b548114c6f85d65012614c7491055309e346857c9837389c0f44aed8b62219a45ec5cb102122de206840b061222f41e547398e7223ec47c8761115d1ce639c88b70eba22ca39cc76b0eca2402273caed18361ce465584e71b9a34d260dc3d318351ce61e98739183742b46b147398e722bb6576824b0ffd306671c8822902f0f541e9882b08fe11e43f8920b102d1ce660c8c1b1a161ce41778c1b1a1610fc39c852b1dea360239cc7391add306e1ea83d3239a36042378c3695db20545768452982f34d498e8d6e95db42ec5768c17026a306669084e725aa34d260bd0bb15da0f5c1ea8c29184e1c1420584cb07a6) (ReplayFast.packedGroup 6 0x1184696454b87f2203a273c24f1f1913761cd8777230d11de3978abe881b12548bb440b849a531a1f2c26b22f10f5e32583d5a15a34ca1e9d0ad1a4d0f2e37e90a8871f1bac327903886eb179c13c87a8869f4b1c64f42c186ee0b02100c2010b86381219fc70b067342eca0c42f980ee129482742f18d324262177c353069e260a176c271142d082e1b88270840b0044102820b004d0afe008900117161d0215bc9f30b6e27e2136cb8d1c0a2b12132c209270100661a38018843b0f0c3c841f7a5fe3052073c1fd0c65037e1689042804b4ff469c40198d0e31bc8eb86f4802320541368011101a0bbc06f8019098a205200cc2ef01be1fd400c84e70e1e1c2c0128805068a354421f88270ca23522012c0df05de1bfc384870f07ae0f54155867b05a64cd2011c6d50d16424a00fc15f1865006640d8011101a1dbc413401181be3ddc07380df102a1a5410e87f5002210341eb8025003e00640118805205212fc94281f704ca0b7c16a83952162202413883391f9a1ffa132c0e701be205434a84e707920b2c1848c7b10561d4c41840e781ce037c40a86950022009400c802306da0f0c1b887ff04ca4a14814871729e6306c40b40e781be205434a821d0fea0f5c1ea80e706e21ffc15b81f7057e0f3c16f867b0e0a3d0215fc37106da0b4c18294d7265e53ca0fbc0df0022009400c802303ed0ade10e80230816037c1af810305960b541e787830e1e10fc43a8c4481cf0f5c1ea83cd056e0afc33d82cb01cd0afe16982df078d0ade20580230db61bfc081861e84db037c132c3d51c51087606f83d5102a1a54262845883f30c1c9c541f78f061e0439c40e785aa0f1a06fc0df0ff6039c06f81f905fa103441382990ffe0da48a0861104e1039e41783cb0e8e07dc44580df03f2039c2d2840b00461fec413882b100a4aec14c87d50ffe1f4410e83c306de0d6c3fa81031012136425492b0843b037c3fd81f710560be4417888b100a039c2d283cb0e8e4aec3ea87a1043a0adc0de882705321ffc0fc826510121b3c341863f0ca20e3c6a488310efa10fa132c3cb0e8e3a2c418826d0d9a17dc341421d81be1fec41382990ffe07e43538397100a20bc2068019065a0bb419d88091d164ccc04694ab29f60a1a0dfc1a31e25039e0fb80df01ce218c012801103de06fc62840e783ee037c206840b07ae004400c83d303f220bc1e58375043a099403482bf0b3e166c17082db29f61cbc047901f0efa535417883e50996039c26c833e84cb099406f81f90022006410e8069060e0dd41f283c7072e1a9a1f2c36f05e1099606f80110032087403683d307ee037c3a381f903ee10341eb83d3087e1df455f84dd105e209c415880510620bb453f817d0d9a3614132868286eb004400c83d320363b4a19fc85510790bc620686151dad0bb6417880506a61fd215fc86910ca23c42dc88f2843b378c21e935683ef037c0fb821d0d1a004400c806d00d2172c2bd421d83ee087421e85cb1bc5087645e9356837f037c0df41f7881a18440fb832d04e208720dfc7fb100a06fc40f421d81be009400881ef081a18442fd83e483ef20bc0fb843f01be0f2c3c281f98ff6209c14e880c83ef037c008801907a61e54029806d07ee16942e5882f0b8a07dc3fd8805103e1fbc41182ed0d0e211a0fbc86711d2224447881bf0d0a07dc10e40df905e037c15f82f101be07e441742f183b61fba15fc82f01be17dc13781f9904e17f43ff40df881a169c308861501be07e417f914083f310342d3882f07960afc30885790f12037c745854b05e2037c6a4882f081a169c3088579057e0dd40fc83cb0f120e9430a82450ab6173419f81fd07aa0064a5590590ad217fc3958f8908ee20cc32b94db18a10dd615582ad0006152c6a440df83f220bc1e582bf081a169c30885790f120e943c886150b9a0cfc17881fd003252ac82c85ff0e56037c1ba8381055a15a477c437587ae0f54155945e81bf13c412283d511f6037c11788131f11037e1ba888b032a0cb41e5874705a20c2c0bd80df106620241c487ac8b4f0cfc43b833f04dd152e442889887cb0f943ff42bf83f207f419f8305045e1694a64882f07961d1c20680110032152c30886151bd6173c415806b057e2014135832d06b61a0c36788088a9709bc43b43e59aa2398c8ee433f905e0f2c3a383d707a606f419f857903b60774413882b0ffe20141a8817d0b4a16b460c433f85e220bc1e581f9081a0f5c1e9861118e20cfc2a585a707ca3bf43c445cd8d521aac3c445a7837a0f2c3a383d707aa209c3f8880d103e208c17a868517361f043de87bf0f261f543f28c6f0d022014415869103ae1aa433d87ff0d964aba2a5c40d0c220bc40fc81fd0a960244986454b83f20bc441781fd07ae0f4c2d3854b0b3d0cfe178840d0c2231c40fc833f072e15a22d3c3cb081a00940088019004618c43bd877d0e7115a60fe840d003252ac82c91d329dd0cfe178833f0a9708a43ca433f80320bc4206861118e207e419f86a929de02340fe828315da0a1a19fc2f1081a1844638882f079607e40fe80190f121aac1d2854a85e320bc1e581f903fa00641e9843f087a14f4368833f07fa17443c486ab074a0bc4a37854ba9de52aa178c827105e07e40fe843d0b9a1b441e9833f07fa16942e785d10b4e17e40de854b03ae))) (q (q (ReplayFast.packedGroup 6 0x2afc36f884c89a709141ec829909a609140148fe30dea211c3f794c708a610ec065895f00ce2452418c245181221044188d6b1ad219546268c168317091411a83d910a2062c680883780ea359465088371ae921561248cfa90a309144208f711e4a17ac55f91890aee1b54426c71b0eea10fa423cf250bd610fc55f8f07231121061248d48906f00fc5f1883c831709141ec818b17da2fc46838f250bd62afc8c485770ade1b54374870d0cf6342c5898d031112114c464418b848a0f6441b818b09a72f3c6538f250bd62afc8c487530aee15bc374870d0912134c65584ad0a0e328a0c5c075048a3f8c37a803f17c6050c41e87ef298e0484065851b031520f679285eb087e2afc8c48739264520de1ec83f708a62e0a418cc9f181a4d6a417c53f0351208e1348f24903f134c27e4207840e441a3efc137077206a23e9c12b27c1048e09281231d211eb689f8f388cdb4d6c335935b0ea6438c33691bb094d08d685682348cb71c5ca7645fd84d2501a11ad1ff0469105e39a87de855311741924235945646342fe8235082e10ac3e982a90cb601d4393930f251a35ea154c5eb00060aa42b68573214e1844380871129e21eb468545fd945645442fe47c58e0e1f122fec23507b201841548417236a17f23f7cd07194e30849ad45fd9822303c2fe465ba39e34122fecd0126b6328211ac2350bfa46346c445fd846a51ec8c6865b1a0d0c7e098831f020108d62fe82351a12208c98787ef1afd200600691fa8f4717bc4004235a2a217dc00183d900c20aa48e787a3103e438c01f82351faa209c4178d810c8f191c6bf482f8f6a3634415c6591435209e29d880503223f8a11ac81f21c61e8c1ec8d851af6192c11a47a3882e1e8c40f90e31065207e9018ca88f474b743d18a1a840b0814a7c48179b021c9c6bc47cd8b4a342ca4987ba8d6f1adc35982c88f930c5443642a9a39e0aa23e0c3a71ced17ee24c841487a74b1c68143039e123d6a154c41706060aa462883d30bf632642fe8d430f82300467c47c197fe070c8da8d3a8bf70f643e085fb1a8617ac3e68d3b0f92438c96e8d3c8f9b31441ec87c10bf6350c2f588170f9117ee3258e8919f2438c69e85fb25ba34ea2fdc6471a8a14ec86743d385520c0c215809119f22e746a042a98606207c1548f1f19490aa618185fd0f9a196440f82a907a630046548cab0bf646e465143d3904e105c1e9482787b220bc78f8ca885530aa42158ca718021f4a40fc7cd0cb217f415483d906061f0420b8827103e36146c3882b1a0a17eca478d7a90573074154800321c2034c1e2882b236a35ca415c53b158606bc09b826a903f196420b88311056208c2f591b91066213440f4833a36a35c2411c417104520ae32c88310552000ca5d882a90630aa4001841707b220c441185eb082e10ac97185011036438c7e1808f2346474c8dd8fe31e1242440b083c5207e50cc0d74831905e34248718b1d1afd20be40b8d0b0e162f9c58e8d02905730946c69167020e04cc09b8d1f23a2354a413c42b1b121f4ca4794731af90f4e8da83d2904746d46bb481fa36a35e240dd1b51a011f4e0488d068607105c8da83030fa3252c03d43038fa63cd420b92c3085601ec12f87cd0cb21f441818717239511be37e8788846b1184285846f1b0e1c944f3823513f911be29d870b13ca4b042378497098d205e2fb8003038520562f5902a901b0284082480987f62572402c70b2946459a400c49f08291ffe1e687bf13611fee3df8a788be7127c2f984148feb09a490d41c38bd61d4c8e981c28fe301d43d0c7270121070e0e191e70f411fbe24a8e828fcb17ac85347dba3fa01823eac2830c6d1f460488daa8f9717d420a47c9a19a33e23e2c6cf0f791f068ff80608f7f0eb493847bda3a63ca420a47ad8cb21f323d1c64b1aed0f4e69d8f1f1941018603083d28f431c5c30840b1800e02c40aa41e18d9e129a008c01103c10106008804085670044159479d8022537a02ec01100b91e5600892de817f004405f42078022081a3c9c01125211dee00894b683f700440fd475380223caa061c01101851d2e00890f48e73004456547278022322202fc01100bd1bfe008910c8deb00449b346db80224322216c01108591b5e008923c8da300447e746cf80221b5a365c01123091a9e00891a68d230044793468580223c82341c0111e01105600884148b87004477940278022009a2acc72f0a8101860308fd300c210ac2fb83e581222e7467b43df892e1264924933a87af4a847284061a15a0182181d0bb25c61404a0c40ab84d2489a030c0ab1a620184691826907ae17ac944868280c3004418185eb17fa105c030928d1a5e1a0c38b92890c2209142ad85591e5606cc2e18cf686072dbc69940aba15a02aa15ad0ab1c9502ae0558d3107ae487469582b5239e34ba15ac5eb1a4a15cc8538d35079a19640e4c3af137902ae8568d3101560f5c1358ac30f9a196469a41c380223cac2ac83e48157349469182b504b2105c0a08799015600140008f170392070c1ef8d2f0ab6083c2c185d50606114c5324683a43a34aa340cf150b5e47121ebc3d70f9919f68558e228cb7192c8c545ff84ee43922fec417240117ee2f5884c8b87105c2e145f9829e451a2e1c1c508660a4c73d45a78dca0ca22cdc44d249115e6a4a94f68ad3) (ReplayFast.packedGroup 6 0x119647188470242119403c8d3888cb119426888e300ae17dc04bd077091a123c28d84b50196513c04b446591c6048403c88e3108e289204bc51b20d24eaca32809708ca1ad435991290f71289688a8d6691c7211c3ed919f0352390421b8e20908f1f6c0d488e3014e28944238a47241e3cd46c84a479e6a3662423ca250fb6467c4234a25a15a1f6c8cf81a923fa10749468d2e91c728945238a512932238a528ca47144a20446804a47944a06a46cc8f3519ed28968fe841d0fb6467c0d492ef251a392a3edc0570fb62892521d27512751f6e02b87db215a34da3edc0570352091c3ed902c91cb01ec6ac4899859e0f1a449c07b1ab91fee1e685470ff510be03d8d4684b33af476794111d8906a62178259233e011444c8893035242b44724a3d842e16f2472d19f11c925a632a85bc913310bc44c825891cb34e46b48d6f0ac2085c32a8c6a9133467c3f780259e6a0092449c259233e10bc6a4931f1a72072c6b4442f84b2467c022889312d2226499081a9085e457c32b8f351fca36b2217cd051a0610bc6854899a15a25a44498259233e341467c856111322394685496984b2224c8cf8045147a25a499081a925e2361c4158d7a83531c5c09b9321014e1f9429d83c323361e343c8857d0af61cc48f192b9035128f612c88931132467c4b4841d25e248dc6c348f98d1a1b1a449c89311f2224c12c919f12d34bc48af49478a7e114c61848f9a156238e79a8da8912709648cf88e3112631449788cf89127224c6828d0b0ac2239610b865718d5238e47188e504b2467c47c8b1d1a7923e644984371a09238e12c919f11c6224e97892ef1ae5096602b85eb11f209646ab84f300ae355c2f5889327991f266398df884b3251c47c805704b217ac279805704a301ec128825f1cc1096667e841d180a17dc0018259026e459c91b8d6284b334dc2f58d4704b246e46ad87270aea1a14689826b0b021f224a3c05712d2015c4a380571e6a31449788da691f3015c47c8a2591fa39924f2c26b0c3123f602b88fc91f3015c47c80571e6a33f49778d5893b71964545496991fa39924b1cdbd25de3a824a3ccfd25e23572480cb1d1ab523f679a8d5691df23bc6ac48f99b4e4bbc73348f5963a3aba479ce050c6d23c609f8c330fe523be7f88d1291db141c83a48eb8a6a17ac815872f29ee08247a84885910a3292474d1731a31239e0bb809f004d239638694e491c7341467c81cb19f507ee0fd822e8397085c12c81ca91bf09a499648db8d9e3d9a46cc49b0ea52356096901c869f04e43f94057869e42b411a85eb00ae1b2c03a88ca869f42b411a8d6700ae0d3c68a849b0ea63bd467f434f846a42b41a794431a510d3e8568235069e359a446c72b0f0d0d3e8568235069e42b411a8c09181a22349ad88cb945633fa446c8cb111923463b48a7c919728ac856823519fe34e460481c310c522f61e68946906b052c41a4893848a097c44948b3a6424c7a457cc73187122ae86381c2913f1d4c24c87e50ade15dca78489984d62b0a449d2891a9122464618fb8911b42b402b45f38be61ef202bd4bb046a35944468057046a327c7eb8d14911b08d402b8cff1a2a2234871900d1acd223611a92d51a51015e02b888d046a34e478f8c9e911b015c11a888d237633fa446ccff1a7234a409091151ace05bc5bd8275048e06cc8a2823c80af08d467f945500ae08d46068c0926b634a40de81210b4a032c28d8abb090e02b4239817c80af28ac02b47bb8caa1eea02bc5f7215a015a443d32b110d010e17082cf0086028c353488b8e721512443cbbf094e199c2be4885a6c2085c64c487b9c0a1f3243cc6d50eea1c6a43bc7f9104a0a7440548758eea461a436c141124e493c49647cda5b618ca02bc0570f9a341a434c8312001219e065812115751f3602b823519fe34142f588672036342c32a87cc90cf340467b8121222a340c3a591c719e9015e02b8d831aea219c78e8ca690cf308460f8fe3028610dc8128d411a3a4d6c8e68d3110cb4bfc6be485590aa3522431c4371ad121563df93b890a3540c1e38309107b07bc2aa8adc906f2afc99588310e811de65228a430b66291a269c96712c616cc4b44095889a028a02bc05709a60f6441b809527f209ac41e409587b24fe43a985eb1fc610fc04784eb012a18443868f070a8618c48dd8bbf0b3d025622985eb26562afc70288e30ef202544288d72812b0254229885193b627742d689de906f0f6441b826907b24fe437a866d109b05043cc92e6906f17ac03a8f25231215dc01b8abf0d9e20dc011871b203605043cc8a5514a616b42dc8a51040228f2269c2351ad2134c11a8d691aca3c7464f8c09181a4d6c69492ff238e359c8e68d1490830b2c16b823327fd062e3a982b317ad015e0c58235108200d49b0805690832104423cd05086e33e2420c3d90fde53cc122883d048e326241ec8471fc51fbe6b484d3886e34e20c5c18b006a134c8458d0489a700d43f784d32116360a269c24500ea0f6479285eb231210542bb86e90d9e122441b871b20361e6425984d2906f3c942f5883100ea20f2418c2db1c0a3df23f7c035046a422c6b4418b846a0f640c58d01048a20dc269c2491a95062e0c5824509a621546838d050caa46243868d0a89a7062c122823507b220c42698f711e4a17ac3a991890aee)) (q (ReplayFast.packedGroup 6 0x8ca2b3c3bd277e0e6c8a9455da77e18d21d1c3a7074618d21a5c34b1aa9039e78280e6869715741a58d788abb04bc08b8e108a2735bc8558ec289e742d407f4405a52a213a1ebc72f0a6a1e3a1d8cd7b11da35ca1c4ca8314ea1dac542434b82363482198c779066216e45484331952a16d454942f5825204b46bc42a7854e2bcc1a58b49066e2d3a164c0791b024b746bc42b580f235e2153c3a906622bca14fc7990282094620089328477144c1eb42198f061df455f9164838b1b9482a414d8dd212b2071ce7d25ba353204bc3f9130d021e745929d20a9020e2f58e5320cd016e3b383351aa9013e02787cc80670b84238937a804b025c01290ad1a7100c61d39186804b025c47e8f35012e009464f803119fe00bc0a690c504ea06cc0038033128a34a40178083010e101421382431ace0c4c0718bdf1a2900ce79a8097029a35241278025193e00c467f802f218a09d47854031829a025c79a8c071816009464f8591218a09d402583ed08ba08540d98247038a159c2ae8f870476101c2f4821500b20a7c02d8001006200cc17a838908860b22109c02d07d907d685a9102838725b44b7832f12e1053615a809780ae17ac04b814d038634dc27982508387053404b85f7000600948568c9903ea43140e182751d9a33e20fac097029a42b46288657231633e403a8727270a34f20a6c02500ae0ec40a68f35193905361d880970bee000c01280570bd6186c0538f3517a232542cc85a5218a070c2c88f7d0c62324c10c87a500260fb47ac87cd10421fdc40381f503fa162c0a687f90f8e084c1534599804a3cd41d8854b886e32921d8c097004a3cd41d88057120210662a587268763025c2fb80030bd60ec486281c30b2253dc7be82190bd61f340fe82150ff10ec61d884191e6a025c9b0928d0cfa091456185988cfb453c2ad87e50b3320ac6c343b187623cd404b802504624d843fc872721de340a1d8cf35012e01d4393825b886e35ea10cc5eb23a6105436b91e70fc906a63938401101d046620083e8812f025c08c87d11a75046696e80972156015c69b8d3d02321644a7b872f0f8619646a24119a97a314204bcf350232009404b8ca1035234040178f2f1ae6431413a91ec83532c7404b81191ae206a410c8d730b2253dc291872f1af1086604b80251942046410c919d0cae09d44a582a08353025c6b88075023249046b9859129ee1cbc7ee8816812f4b7428b8097042a04640d494bd012e009412d83b1218a09d48e48247106610147c343b19af608c420087c31582196429a8d8684b708540128b19011e012c12d895d12c210042a0859109e253da12dc025046208b4185859129ee0fb427a8d2d0a8251a204bc119004a096c65280972189096e08c81a9233a09d410b8657260906a608c802503520ec49778d050b2253dc2cc8d030e5e096a2ccc41910350ec62d282190462195c4b3425b9806342a0d4c02525de324a08ccf3500ae356496e8d5b0a2e015c08c8fdd1ac5046640a809784ea091c7c384052369009608c81a90762009446c80970b32483c6f8409784b6467c08c87ee804b025c08c8024812f04642fb805704b60ec469c919f1ad235940909115012d0ec608c867d076242b469443b184b606a446c81190762302412588ae8cfb04640d485991c4234e473591bb236637c22ccc25b233e046415acf3510c5096e08c81a900ae355c62d825b0386046402b8e6503664cf474c425b8232015c73281a91aae096c74a82b5223638c215ad1bb0f91046615a85f7000606a403a85eb0232467c628859911b21c9c1d8867d0d6601e484384f317811ace9c28e248cfb17dc00183b100ea1c9c69e91f91a45166615a81190352166436d86b30cfa446c9078df28d67467c62890e3297a1aca36dd19f18a2195c69d8d0f0db63eec69146dba1c63e1469e4599a376166433e911b0fa11ace9c28e6e8b3346ec69d88111a450ec603a88d926a600fc1d8411980ae06a415a85f7000634dc2cc8c510386399c35981191bdd1ace02b82b50bee000c0d48d370b3231440e18e6723761aca2ccc0750cae1f0c7338727270a39a21d8d1a31fc60ec487042b59e6a0ad2246c59901190ec6881849906320cac36d4119892204649cf42b58f7212348cf82b5086e0ec23dcc48d233e06a403a87b921c61c9c69794bd1a551ee6246919f056a06a43f887b91a5e4e1469647b9a6a6467c2fb8003007e01d48d18fe321c2058421b87b91ae51fc68cf8fe3028610dc3edd0251a351ee68818499092e0cac23886dba206125c2f591e30db642c430891890d3609ac1df93e68d675264030448d9e6a06a42468061056a015c68986b30fe231646ac46b38bee000c6ad8419251a35740e191b51ab11236123807b00ae06a415a90e30bee000c6ad8d13091a070c7c28d58891b10dc6ae42b58352015c46c82b5091a467c35994990fa11ace46c8811086e35ca246cf3511b220446ac4465a5ba356215ac1a911b246ec030919f086e0ad469741a991c61f6c23280a7108e467c0d4848d020e529438b87b90d661c9c3218951259e20a479a8d690d6a35ba359c0a702f21aca3dccdf1021634e2359cf35014e33fc68a8d67028a1fdc881850f129a12dc4a4448d91c61f6c23280a7108e01e49d44465908e11947358f351ac9119647188470fb6467c232911b1ad1) (q (ReplayFast.packedGroup 6 0x69c85f82f5266a0b0c30c866303ae06bc0438069056e05040cf819d111e21e419088170ed21d7c4fd42f5805208941808068835f42fc022802903ae01a415b88b90fa6223c34b884d13c2068ca5941a78bd6184c012801f008a02e40d3822505ea06bc4a4813e85eb0f342b39504835f17ac17a8c33115e24ec49881af0ed61d944a0893d004624fa17ac025039a08941078029008a1f1c0dc85eb00ee01047f5938d035a0e8c08091a9216a184434581af0d0a4af43cc888b10da24c4497832f108d06be6aa82f528d5069e012801f005201143e380b900d201b40f7801d036e380c426805f056e034c3e9888f0ace52cc34288fb0e763f0c0d788ac803f007c2f589f50f5e039c1678323017218d40a0813f034e2c64406845a8d0b1b6c342876b0eb22802406c28322a621d436a84e909da50c42008be48c6b007c3d783230f6e18d23bad0a51a911a164fc875513f918d600f85eb13ea1ebc07382ff01723d147a58635186624ec498893d125a24bc3b588a48c6b007c2f589f50f5e039c18582cf064602e407b86cf0d0a411c15f89350c6a1e6441782828dc335543f7897127a6260a22ccc2b03fe3552191c5eb003e27d43d780e705fe0c3416780b91e960c840ff8e8b20aa18d461586710cc60a0c17a84590096023419180ef12690c866a48d550cb20b264fd89f90ec226f212cc9a9136e0cd44f74251820e0b2484f40fd92e21d844c140f780ee23c203ec2f51aa9007e05c80fd003e01f4804819703460c1c2b390a280fb007c05c80fd0bd6474c01289f5037201f409f819100ee2c648bd919303d60914342910301ee42d434582b710c606bc6a48659135906b604386e1064253ec7ae407d803e02e470182b70fa652ca00fc0b901fa009400f81ad020e04fc0c9917b1eee48149b9807c835b007c05c8df5056e1f4c128401f817203f42f5801f027e45ec0d381ad0d0a14fa0d7c3490cb209620d3c5eb0746057c0ad9187033353ec7c88634803f02e407e81a5035e14fc00f825081fb0f345a540b9804a17ac8e981a7033200a402287750616087c033925507d202e4749880d033a065c1de8fd11e7e0ab47f580fd11e120360cc81a70eea0c2c033804507d23a4c05c92550bd645ec38386fd0af60f5c043890508e244142248f0507462e4401280290372268c61989328eeb06640128029034e17ac8e989af109a03443ba8fd101c24eca3bac1a7004a066442685eb23a621ac09f819f03221dd438386fd101921ae0128199135e06e48bd896f10410d0e06f8c408333069c2f581991e9a0c2c3d782d701cd06660d383430bd606640cb83bd163245ec3bb867c833300940d383430bd6474c0dc8199027e067c0c8807713ea1dd438388328eeb45943c8878d217e1cc439588012861066601281a7068606e42f587750e0e1bf445c8801010e06640d583a310d627d44b791f111e217ca435c5eb0dfa00940d38087068606e44cb8a448333066407e8821986652ca3bac5f7034e0d0c2f591d322ca3154410886b0eea100400a890507d121ae3c893d5144a21ac9bd4775833203fc52243438f32050483688912965069e2f591d3004a45ec38386fd148e00a4022806900d6089410f845306860abc3e683e111c2069c3ba8f910eee454a470c225266a011401485eb23a606e409f807712923fac8bc81f10cf6008422747758e0e17ac0d381af1f221dd48a943438bd645ec37e8025148e00a40228069044a4cd4043870700d646b43cc814106861ddc52083c686871d1c0de8939127624c449e892d125e16cc47041c38686070a528c9cd21ce2722523c45308022712522cc3304a129061cb863485631e443c381931d1604149b882b11fa120869a28820947f2734a8589b08fa71f4ca534a258f1a1e443989050929301dc2f589490b8501f603b88db004a27d42f591d3037207ac400824527a204143a5868b257e04641f08b8d00f920360dc85eb135e42d433d8087101927d62fb89db800630248558c66935b35246a692451b624bc474747d38fa604b46b9482f8f5e1edc7a58e4f02b6128441743b194f629c41978a6680fb218c03e83b0934701dc7f5896e932f25bc0ad82b101f925be2f591d30e0e1bf485a808727f525467ee8d48929303d49094833a16a484a1a0c83316a22d0c1a08b4c92031da43b78b7891fb3cf40828e8b010e18d419082828f370e8c3cd48ed91da29ec522829114b923b6476829505262902476ca3f053a2962471c501115922be745929d0b0122b66a492e11a99223e6c390ab1dc521e6a74887917761dac5b648798eca1d8c3ae8b6a90c701ec6c348479a9227a44ed4833950e29b419d8a629043000c61c8d49070a319a0c6c18d14be29a419a8a6090370a444934817935a27fc19a89be8fe30e9c15f47ef8492355221ac49f08691f464e889cf0e92274a3e4c93f153624da3e3c6af269916662cc8d488f7322b4197888e8f4b01ec6a7477988de42a43c4434386860cdc8f94343932e0d0c4d142af855e4d6a36dc9bd137e1d444e144d38746474c9e88321010d0ade26982b70b7216d44fa46d7875e2d6a27ad327257213d4a7d46b3811e424233ed4fb0bd30a0c31a45999a9a355428889c684b309646b441ffa8ea07fc19a8347132d15763c8872b2151069e0d381a50f0621e42ae458b87c624ca073c8c301ce) (ReplayFast.packedGroup 6 0xa400f826901e64d8c2b187f5008a1f1c0dc830308a6142c3b282b102d23c24173816320de027c2cd41698e7605a418e867b08ce502a18ec5eb0e060c7421a4303804a03cc00f87f5128d0ac615e87130d3d0abe4db89ed0ed627aa12cc5eb22f20e8c27a844e81e7291c02287c7004a00a400f8269037215dc62680f304b20abc6ff85490562089418183cf05aa0e6c1cc852909f50c0e01282690aee06e42f583030b150ac613485eb27fe14a4909801d03d213643b7836b05610abe12c8025148e007c1348c4d0bd6144c157822505eb3d241e742af804a007c1348c4d04b215dc28994a9148e00a42f587d305ba0b341cd83970c72011422980d700de0f84157405d80ba0bd4225942d1c7d1f4e012801f04d2291c01493ff189a15dc28994a904b2151402287c704560f3c9398307003a440c37092490ed311242238a328dc319c47a08a4a860700a41a88fea855f151406b8a3284b300940dc8a470aee00a4079801f04d231342fb87690d861b8412c83b9055e0c0c0018c0918ce30e463c86db8a3245d2181c0450f8e17ac0688529271a484c0b1801b20dd0abe1dc86da84b300940dc8577005203cc02287c70bee09643e989db043e00a402287c7055e17ac294921300362034381924908ce156418184f10cf9203613491888fa709a462685eb27fe14a4909801b003a07a4229910f24921c0c21a873506c222d4088883b107e0a5c4244259804a00a402287c7037215dc07982690ede073c2f586150e060d4412c476f84d231342f593ff0a52484c00e81e908a6185445883790222212a370c01f148e144c0128029008a1f1c15783b906411b6e01480450f8e09a49ff80d100d10c8613485eb06421852289c025003e09a4626853f004a007c1348c4d148e3f0c2f586150e06144c0e7825911ba21cc14d88a68a27007c0128269189a3f0c28986e10db51da66ff8765844a0ae41df80d306211d8e236809f02ad1b9e236921481a30344070924b1e111b8632a865917d1144e13486db0a26195c44746db96d22c8414b8ad88c6b16e40be459b8bd6474c30c87132969162e1a885f28ab30e8c39d84fe85930b242ac87650ed627fa2acc9bf0eba2702294c49d15e9144618288de8a173d8c7a281ea8a0f1dbc3b489be89e71d8c480445b89b224da133c26727de304c3b68a00889714542838e3c86434c8c33e42f58a524a842888e48851b0a3417a8a950eda29ea17ac76f11a10a365468a8b0ed629e211dcf631f4a07aa0fac7af118608cc78281fd0c7103be077895683cf28c44ab828d0532264a088c1111a2e42ac69040ef81de259c1468992835f27e44fe874913f5068e4db89eb0eb227c2077c299051e256202fcafd15de0cbc57b405d847650ac723401f803e00942bb80ef008a1f1c2f5805d1ed63d2407e93c107920c840ce80d10346017c0f3938c80bf00a42bb81af008a01b40fa80450f8e017c17a924a8643009402280290f8e01a40e781e7271a010409f8c3325cd017600f80ef00ba21320d7c57b008a2b3c034405d804a00a42bb81b908b60c8406880250052011427981cf00ce079c0fa83e900ba112c0d780a289e700940148577037203cc4104321804a011401487c70aee06e42f58069039e079c190845b81e604fa190c029034a07d41d180bf271906be0e780450f8e15dc0dc85eb216a06ba17ac1d30c1e223412c42b188a6212a12cc0450f8e00a47f580270b36440a0fac45300ee30cc42541e78bee000c6048c67290a3c3a08cc9551a9103f601483c7203e4cfa07bc7910ab21e22079c0450f8e01dc7f581f481df009400f8577037217ac8e9811905ea03bc7a489f5028204fc7b58323032617a458c835527a103be17a81190bd6474c012801f0aee06e44fa80f7027e42d43ce832101de42fc0f380f3086210d4373872b102e03f43f782510eba1dac4e04251937a26ac19a89fa81fb03f412841e7803e03bc01281e7037217ac8e989f50aee046409f90b5028203dc37f804b04b2057c47e4259804a007c07780f70dfe012c2bb82c3059a0b3c85f8321037217ac8e989f5023204fc85a879d02820d542f591d3020a06541588fc304b103be190801f01ee00940dc85eb23a627d42bb8119027e42d43ce82f5054e03bc0798b1909a60d56745867c864300940dc801f0aee17ac8e989f5023204fc07b90b50f3a050417a832118aa35344718d490802142c4e3435190161ff414d882485eb04642f591d3004a007c2bb81b90bee091440981f5027d0bbe4038803067620b208cc5eb23a6009400f857705ea27d407b845b1ed60c8c17781df0f3a1b3c0f49249002e112408c42ef804a0bd400f857708b63dac2f589f5064617a48e981b909e60d4417789a106aa25b21a8c92d12520d4449f44f39ed635242c5879918661f4c2798657032e267c052891c8bd30034941458b925224ec14c892688b700944fa82f50bd6474c00f8577037207d461994bf12510c8e3d7830501cd0c866a48d550642196471389bd12fe0a5c4b342f58bd6474c012801f0aee06e42fb824503b6074c0f2881303ea30cc07b910329660bd479e80270096162c3e642f58bd6474c2268ab5014649249bd82d105ba037c36f856b0bd107d603b81f4835f08940148041271a06b41d18100834f30ac37040b9986624d200fc01f008a009401480b90bd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x195432c8e98860742b46ac81151a250bbe124824b1a8d038601482e1059e087c92580e11f910af6226867a85633a9c6b1911b1c7507d674c8a1b1d51075674f8eb3270a3aba0d4ce990a3a3a820d3ce9f1d664bc46e141919aba3a8475494111cfd060675390ab1ac5058e73f8d49270a353208bc1ff085d03f66d78d4925de39f2079c9d11336274c4d886cd0e9e0062075cc5d18be4b7463040e39d323a8496e8ea881a327444e789cd0eba3a7c32b8eb280b7038c6a4401f804a17dc00f805b2a321644a7b86d50bd63df48e985730372034441c872f03e61754861868b240a531433d40d18bd616447be94f723a615cc86281b9230e21d4a5887770c5e157411381f308d6440202dc01f005b17ac01285730c21007e2fb801f014e0344393807500b61c5c0168003181230e40ea80eb1a9100b600f80d10e4e00b4012805b0e164a6c38b80a71ea61c04388801b00ea125402287c7037219ec233910f097e13e40798fab251e06a2079c5eb01a200b402287c7003e016c3808711004a06e433d8467092a1c9c00d910f097e156427c937b00523c24a3e806880b7007c068872700ea029c02d80f31fda10347d8881481e7007c068872700ea009402d882d0bd6045c94d880b10521d8433f82f701e621543df8da525e2396a079c4a9037a17dc19682690bfa50bc3fe8803052e07743fc405b803e0094068872700ea00b402280a71e864f0402d88eb03223fb202dc57526420f2402d40d1804a00b4014801f014e17dc06882d905aa0b5c00186f51fd631a461c8c2d03aa0604141889c81a300b40228025003e03cc068870b0e2e069c1e640d181e600b4022801f004a17ac068811715863d2413480fc822f009408b801e81a303cc01680450f8e0094014801f037203443f28ac30aee076c3e78e9d1e6d0346012802d008a1f1c00f80f30bd6058c881801b01a2069e9e085670791034601482690bfa04dc1dc84cd099603440cd806928b603149c64163805a01143e38025003e17ac0a7c49903e903ce00f80a702c60ac403a80f30e163d4c0d38e81029d069e01680450f8e007c0798711004a06e4380867b02c60ac40538f530e16104400e801b005217ac9e0929b034e184c12281a9097e113c99a846b03de4e347be83e12a1e2fcc3d241a991624cd45f98d54834f183c1a840f38562009400f80f30fca2b0c0ed887681e70ac42088163004a17ac07981a70c2e0af40eb81a91aaa202c4168347100506a6012929b116a3a2c17781a8857b009400f802d02c60ac420880f3034e0074022802903de01a48c89081099903ce079801e834f00942bb82b102c6007c05385eb0d82069c0f188af1eea35544418e1d1c16195c3dc41a7804a15dc360801d005a011400f80a7057a07740d382a71eea35520d3cf03034d0af69e0802921a50ac6012802d008a1f1c00f85eb037242c49098499008a1f1c0fac497249218420d4c9e912a1058e012801f0bd60e82057d4dd079a15d41e4402d803e06a4016405b8e4e4c84297857510321604403880b105a315402d402d803e00942f580af005a058c16582d507420f1a0b1c025003e02bc01680a7037206f42f581630e8e227c3f28ac30e16474c7a48323064215dc0f187cf0b020f1c8818309104a20a43fc82ef0c6a200a0b1c025003e02bc01681178bd60e841e6402d815e007c05385f7005a0b6416582d505ae000c5ed8c69187231140bd823318da086c0a38942805b007c01281b9005a1f94561870b0b9a15dc0ed82b0805b02bc00f80a7004a06e42f5802d02c6045c85880751d023d4c0a7c7f71016201c3df8d8f1a1a366c0a78de8822f009400f80a7005a058c05781b901e61f3c2d38547080216640ff869d227503ce05391030ea63a0440587f70f7e34347c78d9b022e0d3a016c0af003e00940dc85eb0bfa1c5c2bb80f30d521aac9a987c7185600b46258c8321fe30d2057c01f004a17ac05785fd0fca07d415e82cb05aa0f2215ec1f5004a02bc00f85eb02c61f940dc82bd0e0242c4552807505eb3d2433e42bd815e45ea0fac01f02c607d416a87af05ea1c4415e42f583ea0b3400f80af0fca1b2401287af05aa17ac2fe8183014e17dc17a86630652100418142f582c60af20fac5f72a3200940578f25003e029c2f585fd02c61f940c181b905ea075c4618f45063a104424b87cf200242c4238869f03ea100425b920d1f690c7605385810bee440c41488071016200c19e832f105a35548c3868485eb0094057801f014e17ac2fe858102c61f940c185f7057a1c4420082f50d920c0e4d289b113a20cf44e742f58cce0b4415d8471240a0fa215ec025003e06e4158416385be058a158c7cf02d321dc88140af804a15dc00f81b9015e0b7c16a80f38f9e05a2057c0af004a15dc00f81b90bee058c0b480f30f9d05a6200880f2205058e2f582e326a60a0c8f040f3a90a204a057c0250aee007c0dc85eb15d610041f3880f0f9e484a00fc0250bd6007c52380f30fea058c18180af0a220bd2057c0250fea1524014826926c601143e381b902d21cec18e82b10cf6119c05742b184d20af4389837f073e1ec20b4c0250fea15240b48225005209a49b18563008a1f1c0dc82e70c321c4c381867b093a1d8a0b4c025005209a49b180450372237c0f582bd00d2035c7d7846d103e1b9a0b1c025148e) (ReplayFast.packedGroup 6 0x217c2f583fb035203ce1918b8c818b03ac2fb8057003e0344020802501e6062c01480c50392031401485eb1e923c94a7f8205003a07ba062c0290bd615bc2bb860f06762afc14f91d30e6a00747b7836d24e607a406283ce8317015c00f80f30bee034402080eb10be00942f583fb034e273c407829f1392062c191895c831716dc74c8dbd0cb2462a079c5f700ae007c068804101d600940798029031606440e4c21f060a072413490df2a0a0e6c20b8636839317ac0f8836d1e920f220c8c18b004a015c00f85f701a2010407580f303aa00a442f8f2504d2321c0c88add107a167c3378f668317015c00f85f701a20104075833b074503ce42f85f701a20fec4e780e3139203cc404830511861ebc78289cb0b5206a2079c5b712c63a62071c3fb01c603cc1008aaa82ef06dc86940eb8316015c00f802501d61c9c03a81a725360fdc45088c10ed622fa075c18b01d617dc02b801f01a20104012831d0052072403a90e3007e0acc9ba817708ca45349c693bd180a446c621446595ba20f42aa81ed04d2236a0bbcd5d049605da20bce3906831994337871a8393007c1fb80eb004a007c2fb805701a201041a081c8840b09a42f588db04090d062f58f831ebe0b3446f80230cf90c7607585f700ae007c068831d008107260e489b083533a6475981a91fb90ace7c18f5f0d16237c159871a863b0fec4d8834f1ebe07264e789cd14a20d020c5c18b0bee015c00f80d100821c5c0ea8163063a07221ffc24b1ac5062e0c58057003e17dc06880410a7e3d7c0c083e79f860aba0f8c5eb03e215543e642b1a30e0e9c0e1c3a52029062e01280eb0bee015c00f80d100820d3c792824503160adc449418b80523d8c7c19205061e01a2075c5eb0bee015c00f80d1008200942b7857701d6183c2c540eb8bee015c00f80d100820094307818b1ebe077407583bd0f4e070a075c0eb003e062c2fb805701a201047af87170a8a017415782b081d7007c0c58201004a07742fb805701a2010430780eb07460f9c0e1c1c302c50f9e3d3839d0c6d017e177805f02c508de4e98417182503ae02b801f0bee034402080250e2e1c0c1d180eb25fa08da075c0eb086208da1d1c5eb0745073e0e79248877b1a141dccd551db2358a0c5c01f07ee062a19ece050fa908de181833c83170ef42f58025003e17dc02b80d10082183c1dc818b0aee08dc7598e7f063a1b5a11bc23704d90ef602b801f0bee034402085eb07720ef20c5c01f0bee015c06880410896062c3d78201230e3e0431b418b803e0fec2fb805701a201042f583b907ce2aac0c543e78bd6007c2fb805701a201041dc844b07ce0ffa225c5eb0ea621a455f43ff87f60ffc3d386d5230e0e9c7b782db26fa09b47548dbd1cfe2a846fe43ff87f60ffa20bc7570eb62d6a1ffcaab0d0a3aca1f3c5eb003e17dc02b80d100820ee41fd83bd8e2e2aac07143b99f060b341d1d187157d0d063b58eb283173a6475491f91c6d03ce4e689cf0b5a272a068c00318b5010600f802500ae17ac02080f301a21cbc7a48abf29f618c43f291650fea18642aa859f048a19bc33e9055208a38d4a8181ef028200a41ff8341085d03462f58611004a03440798041074600fc871818b26ea0b4c1e743a3804a03cc00f83a2818b087c1008f8b082e18e439d80c4874717ac30a8269190e21ea1d0c03f21c64dd41cfc3cd0a220f3a068c5eb01a2184214fc5eb0ade15dc2f940d1804a007c07980570aee0feca5480d081e7010400f80250bd603cc3978c550f1a1e2455f94fb0c6214b494587f50b3e19941fb857b1b722f6414f40c5818a19ea1cac13f031905de6ae8e3720f23a82079c5eb0c22007c1fb80f2818b089410f938d28fa05dc7848469013e03121b5c0611c610d4609f80e7186629b4543833514e90ca6902916881e737fc00f805701a1039e6a390ab1cf9010600f802500ae17ac1949189048a09a4073802901e61f941b58f49008219b471a88511125010600f83f700810816902880103de08140db87cc80830dac19485eb004a46240798f4904d20d5402b801f02c6474c3f280e700520d440e681d7271a010409f834086a3009413483512a06407c5ec436b803e0fdc01280e706d617ac8e9802924f10dae00f83290bd60e541fb836a872b0b3439895170f121994363436b80ae007c0129189048a09a419485eb01e6058c8e987e501ce00a41aa836b039a075c9c68041027e30cc0c6436b86d642fc0ff436b971a224a19dc2db07360e5c47940f3804a007c8c4826901ce078c0ed805702c603cc1b583f700e227444cd901f06760e544d2436b865200948c480e703b603cc00f83f706a3007c02b83511846318a1a8c3c5077a0094014801f02ee4d2a079c057003e4624012826902c6078c0de85f703fe3a2c1fb80f2868f269c22740e7804a46241348329003e015c2f583510f5e075c19180e702c60c341a3878886a34624122835106d50e667a491d3078a1aca1b5c01f07f6015c4ae89cd139216d44494351804a007c8c4826900ae078c0b183fb12ba27444cd835300f240646ae434f87f626c44ae829d13990d1e74581fe839f00a411281cf11ce4e3219ec0791ab611946ab42e5807e02345f1807500520b4417280b7017e07347e4432980ae007c194831d07ee2732194c8f51d3d0c862ff8d12863b)) (q (ReplayFast.packedGroup 6 0x58a071c057003e002c0128573008208a4007801d0fea45c42b685f701a217ac3c4846f0f1e1de43838541010e038c02880a102ba4f42071c5eb0cf902be050815680a30bbc03d8050801f002c0128573008208a400e87f522e215b42fb8057003e03442f586bb001e1714a7b87310e561dcc33d91650c660a0c1708475217e114c400844e801f002c0128573003a1fd402082290052003c071405b8142134a00ec057003e00940058573008208a401485eb00b602bc17780e71fea03ac07e86d51ece07bc00e874b0e7204fc619828c81fb3dfc02b801f05de17ac33e82dd1ff21564250807b11de355a075c057003e016c05782ef05923fd2073cfc30a7e0abc7fa40af801600942b980410452016c2ea859300ae007c8b880290bee034413480ab1b6a1c0c46f923b06f245e4860845327ba096418180e7015e0b9c8188501060601e46ac87d91a25039e7e1853f1511016e00580250ae6010411480290bd6430c90281ef036e1f342e2823e80a3356c1908cfc8083007c02884190016016c012801f07f215cc2ed82270082015c2f582ef01d60644217405b80a217ac005805b0e5e53ec40a91d30082009402b801f0ada17dc06886bf0d7603ac7c880e70dfa1dfca56867a81cf007c02b80e680b70104028800b00ae007c02d83b9022e1cd407e82c91ece0bbc7458097085d045ea7b85c70d09016e02080250016007c2b9805b281e03f602b801f018a008c1228e8b2186045a073d0bf03fe039a02dc04100ae007c1de800b0bd600942b9867d059a4ada028c0250016015c00f85730bd604bc02d87e51e4a18441228ff50d0a461c16e82db00a20094005856d0bee015c00f80d10ae617ac30887110e021aac33d8f25030207640e687e5230e0b7423a90bd003622c425f834680b7010402b801f01fa016c0c58191804a007c0c881d7012d0646012800b0442015c00f804105de17ac3e685c912e505de03b90b50829016e0bb805b00821bf42f58086831704bc0c0c025001615cc00f940e80b705dc02b801f008203f4097805b0d0a1e9c36a8f670692141c29f82ae82ef015c00f80250016010407e812f0ae6489c164805b0f123a2c0ff81d7281d058e910867a825f009400585eb025e08842e387cc825f009402b801f00160104354856d0ae617dc06883f90bae164c016868b02c61f9438087cf21d2430c33d82d1059a200423a91870f6e0a0c22784bf025e025c6aa416380ae007c01680410046058c37e80fd0bd6021c85f809682c73f0c02d853f034500b6016800a825f068c4f483af146226f4081c293131103ae1aa88af05ba06b2062c025001615cc7924041804a002c02b801f0ada15cc2fb80d10bd609a405585fd0fea45e48e9859b0082017c005801f07f20094a5085f700ae034422980af03e61cec3428180815f027c888405fa1863c6411381ea8083009400585730fea17ac2fe8057003e010402d853f07cd016e74f8ea725de370a020c00b004a02ac2b987f500b6171c020405b8bd615e2020c00b004a15cc13491790fea17ac2fe80ab03d643041bc83630206016c020854500ba116a02dc031033101060d286210355002e02b801f001617dc06880410e16016c42f878307ee017c52889c71d32145c750405f80ae007c00585f701a20104062805b804a02bc2fb8057003e0344075800b0bd6474c9ad80410e1a016c02f86fd010e0bbc0bb870b07ee224c58581d701ce05043cc812e815f015c00f85eb001617dc06880410e0e1c2c057872f0cfa545c33a845107ee2712057c057003e17dc068804100161c3402d81770e161ba40b180af07ee29420bbc05f0bee015c00f80d10082002c3838db8825f2a041d885b3150903ae2fb8057003e0344020800b00be03ac02d83fb136227345288d5d053601ea075c7af11861dcc18688ff1e0a07f431b405f81d617dc02b801f01a20104005805f0e1a1c2c3a583d701e7187c09e94b281d717dc02b801f01a20104005805b00be1c3438586e902c602bc1fb8b8c80bf016c2fb8057003e0344020800b0e1a00942f5877300be00a4318855501c742fc0f7405f803e0d3a02dc5eb003e002c23b85f700ae0344020860f004a1bf4386805b03ba038c03a8e5323a61edc0e783fb00bd038e00f805b040200942f5800b08ee17dc02b80d100821c2c56780e3043e17ac3e6405b803e0fdc02b801f0bee034402086e900161c2c01285eb08ee1c3402d80af03be183c0bb8057003e17dc06880410dd2002c38585eb08ee1c3402d80af0c1e03ac16d8e0505de2c3c55385af161903ae30790bf0f6e017a062c7770bd62afa057ce991d523574750848b0a0a04bc258400b803e17dc02b80d10082002c06280750e4e112c01280eb03aa217c2f581a707f603cc74c865903e9002e2fb8057003e034402080c50e2e03ac012818b0e4e002c00e80af0e4e17dc02b801f01a2010438b860f07ee0bbc438418b8bee015c00f80d1008203ac0c5885f0bd6184c12283f714a2224a0c5c5f700ae007c0688041018a1c040758aa50e2e0cec643833c82ef09b41678176818b03ac2fb8057003e034401280c500ea064414f83a1004a17dc02b801f01a20104062807503220a7c0c54191804a17dc02b801f01a203ac062844b0322069e2f58f4923a64d6c1cf4191803e17dc02b80d100820314225818b81d6) (ReplayFast.packedGroup 6 0xc6c04141cf99fe355c01c81c98fc233fa0e2c415036f18ac1f641ad87864fb20d3c5d315c6176a0bfc17f1f5d068e12e82631a71062e0d3818b03463b9c04892f11bad06a62b28624834f062c0d180911bae10740d38c0119d1069e11a8eab233e480477541a3831602443288fd32316340a0ccc0911a05062e0c580911b8e3b1c0cc8af919ad06660cc8dc71d9209ec31f80ea8333371c8cf8a2b1d2d0646064891c83173b1c88e8ec4801f1c94286874717724e94469800f10f1060608e81211aed058e8568d77022a347a0acc3b502af09e412582a2829f42b4696411996de34e2079d48b0e7a1b7c20a4023804603cc01190ad0016191a011c023020719241ba40f78d9230aa011c82b0016008a079d0ad1acd03ae143899281a337fc61540c596362c5202fc68b00be08ea04fc5ed0b45025e32c8655215a35a2041c131020101765ad8b950eaa2e5a02bcd6d21563b02016ca31005a542c081402d937a0a444c94025881e053a011d0ad1ad9007e1488960803b07142c080770829003e3a1873d059a198c361400b8bee17ac012801f0016015c2b680d1001e01d4008801d0f8a00b200ec01d0016009400f85f700ae0344007805d079a17ac008802323a622ac8a681f301064734079408386d60fe43ff405d8016009400f85f700ae0344007801d05de17ac00880230ada01d48e988ab21c601743a585f30d160fe4a509505060604fc1c48ff480bb0174007801121c600742f5800b0046009400f85f700ae03448e988ab07f2020ca82809703e602740ac4083803e0094005800f0022438c2b983f92942430c194405d801e0044871800b004a007c02b801d05de17ac0118573244e017c1fc94a116222c3c11383c915fa1dac7fa402385025442008c00b001e007c2fb805701a217ac8e980250ada15cc0088f4900461fd404187070dfa1e0c3c0867b00ba407c3b487528107002c012801f0bee015c068800f0ae6008c3fa85eb00223d248e988ab244e01741e38e352a060c249028541018a020a02ec5eb0046007c2fb805701a2003c1cc80108047002c2f5800f00223d24012801f0bee015c0688573034e00741e483050612055a00ec00b01d60092008c00b001e007c2fb805701a217ac8e988ab004a15cc00e805d0fea004401f8229013e008c062409f8016003c00f85f700ae03442f591d311560094008805d015e150401494f70f1e171493c4011803e17dc02b80d1003a0174383800b0bd6003c8e980250ada1bf433d85730fea394c4558011004603dc3a9844d013d03de43a82ef01ee0dac4bc8971075a046207bc023041a15b407b822703e63ef4023809307f23bf42e940f78046381c062c62f1e71004602e801f0bee015c068801d0e0e002c2f5800f23a600942b686fd0cf615cc3fa80871ca653dc8a980c50ea61134008809f82ae025e03a81f3008e170a008c2ef00ea1afc21794fd008e004404b405d8016003c00f85f700ae03442f591d31156009404f80af00ba0dac07581410f321fea04fc01d001e007c02b809f01ee0bbc7fa82b10d0903de04f801d001e002c01285eb003e17dc02b80d123a622ac13482b107f23f0c29f823707fe2c2204fc01d001e002c2f5801f0bee015c068807523a622ac345809f0d9e1c6a04fc00b003a00942b9826900bd0076012800b001e17ac00f85f700ae03448e988ab041a489c00e8e53013e19b407b86bf05ca0b9a04fc00b003a009400f809f0f220fe4a50822702c5027e005800f0bd600747298025244e0914055856d003e17dc02b80d100ea474c10686bf0d760fe421782e7008e058c3c693cb0e5619ec04f8011130d058e007801f0bee015c068800b0bd6474c455856b0a8105662c08350803b0094007800b015605642f5801f0bee015c06891d31156007401f866d00ba0dac2a287bf0f821d047a08b5c803b0094007800b0bd6489c122801f0bee015c06891d311563fd41fc801c82b300940059227048a007c02b815918563fd20acc00f001653dc2e285eb004a489c00f85f700ae03448e988ab048a3fd400ecfc30a7e2e22007c00b0bd605640078f49004a007c2b982f50e5e03ac7bd83c9060a0bf418394a1240a00720acc00f005a17ac0ac877705e90566016800f0bd60bd41cd918682af0fe4a50412fa6a646c2091d383115d045e0918e2e81fb37fc28540eb8ae6208a073c6af05e1038e01f8fd4815f1bd49ad405ba94640fa028c5171f8d010655282f4803b3f541fc400f804a002c2b985f700ae007c06885eb008208a48b8800f0fca17f430882ef0e02007439390fb010e01ec2178d631a260ebc18a8896803b015c00f80250016010400785eb0ae608a48b885f701a2007403b90bc803b17f4028400f801600942b98041045245c42b685f700ae007c06885eb003a1fd4007872f102a53ec33e92b5015e0f5c3c4846f0ef21c1c02d81410c3e1fcc3de40af902a009400585730fea45c42b685f700ae007c06885eb0d76038c21a80af00b619ea071c77f0dfa3ca4a4440af804a002c2b987f518aa03ca007c057003e009400580410ae600743fa822922e215b42fb80d101c61cac745800f0e0e19ec028948d216a02ba007c025001601042b9801d0fea038c745872b0e6208a400785d50b2645c42b685f700ae007c068916501ee3c24028948d02b20b9c22983110576))) (q (q (ReplayFast.packedGroup 6 0xa1490c82090d1e039c2ea8f6884db002c0484239a58e358211bc1072261084e20e841b1ba50156067848308ba084c02a4223a23e35ea10ec8111a6508361709388815302a41f64205920a11c425180fe840305bc58c41d9906a08da0d6c6e30359007682a86e30039073e6cb800b1b29072e6e0800b1b7d07066d0800b1b4506b63728414813b040407f831b013a06b2021c2e3008506a6014938d00d1068e11490c0833b0cd48d04155943635fa059c0b31001004613b8010826709347b84057a6f6241479e401188a62632003c0070016004401190e300ae04cc143852f0cb205540ce852304f22cf20ced0ad1a11055629786590a4609dc59e41338022015c32c907a80af055402280070022008c3e390e300161d1c02b864903464c8429784951a920a1c13c83af11022cbc3d184150bda22dc23381a900523fac34892490266067486c8ab5082601a20d4cd4904d6092457441a38022015c32480070046438c005828704f2114c59b415f8ac228f202bc0070022008c0058d6d1166001c005805682af097c1514155800e004401181550cb2438c85681ce82ab0044003802302be4c846a483af21c6002c0aa8cff1b9619240ab415f800e002c008802321c6057c32c8235050e264c13b82791b81057e00380110046438c0aa8cff215637120aac007001642b40ec8d5682a7192413d815281cb380c8618f451bfe47da003c00727420042003c201041a004432781830102001c1968fd3049a09dc2f08f331ad203946ab83f3233e4e5a072c5e104ee108c8f48ef508c6102475691d90da603940aa40078022193c3a38d49075e09843768fd30346181c6b481cb1ace057c68a80990226070401c80070c0a08e41ab415f8a5e126c099815f221206a48cf945c835314bc0d441cb8c9e181c6b48ef50383355c8cf85891ad9068e3a3871d1aca2ddc28c8bb71f421dd454b40e98cae19446ed401181d200440d181c121c6002c8569217240236320e0c01101d2068c2fb80030016438c0e581c1040a485c901928d1b09081600881a301d217dc00181cb0382002c10241c1808a1f1c29a81c0840b438c10e92030409087682f92032316195c9778ee0840b377482f86570f86374a0e5c0e9046a068c005801121c6072c6b0864b039d072e07482350346002c00890e3040a42ac0e54205883a480c11a91b520be3a920e5d05f1b75068e074801121c6068c11a90ad1abe341c0e5918a834700440748fd30ca2438c0e78b9d0866485c8cf81a2839f08d48c58cfc8397192c32b8d89233e360a0e0c3f30382081492a41ada71a4302074c1ad002242b46b780e9020e072c24a8f3683971dd43868535001635b48718cff04f635942298287095503a600890ad1ade06b40e585350e164c4468a9321001635b48718cff04f603a46a441cb802242b46b781ad039e35940058d6d21c633fc21484530396497468a41cf801635b48718cff04f6087422981cf027e44f20e7c535181a302487184a102be488c192927b09f611b439681cf1ad20fcc1118f8924aa176c2c788c6839f002c6b68cff04f619140e7421d801609b46b6420588da119c2c785951fa20f2c42c41cb82620a1c13c8a5a835b004487190ad1ad633fc6b78535039608146b681ad043a12540838d49022634540af8e9b221106b629a8775078606b40da426da1c633fc13d8d5700724a5a10ec3c30e1e1e343918e86840b072c10294e71e762e6468a42059e7606d20e5d0e319fe35ac0e58045043a35b431f827b040a09b424a91eb026e057493d8a5d24fa3e6c1f6426da1c633fc6b6827b0c7e054a102c21d1ada35ac2ef863f039601146a482611e664dbc6b482051a7108766b593b1039507667448d6c8397438c10e41ad82be06ae09881aa835312540af8c81017a13e208cd04d0cf9038e8b38d8c802342b40c5801101c650ec0ec8b1d01c706a4856818b002230246b78d671ada303408c9167020e04dc0998d491a2a02649758cff1d1a038c69c41198022359c6048d650916140c08c826d1aae11848068fef090606b468a41199ada33fc77a8d57279204620d4c1a9215a062c008943b039607669008d7e83971ed49c28d84835342b40c580111ad235bc6b68645051a0a4c0ec8d49053e06a40e58d38853f359c1fb8d57170611849608b868527359c6b2848b0a0612bc8dd81b4851b00446b68d6719fe0a3429d870b26224bac68a428d9ada33fc13d8d69050319140a9c453039d0546270815302a2117c35b426d807e0fcc9a983b684c73cd473a40e3904e038a0d6cd49018e06b212cc7db1ae508fe1c0838304d20b1211dc42705e508de65781471959068e88e8d048317068c58e818a8443052c11041a383460802113c229299508862138eb4841b0244106421f95f2327a10ec8cb1aad08367e98cfe840342b46b541cf850e2cda0e4c79107361e1a0d1c1a3031602447e981ce8353194c58c41a383464b940c541a3839208040d4919f034634e48918d6c835308041068d690c9a06a2106c2010347068c03d420183920114100820587e608fa0fac1f51f6508067e993a68393062c0488fd30392327a0ffc0cd0196331a0face8709b6423a0f8cf11290d07769b0888483b314ec09b83c302ba49ac8f541d795662ae41978abc839333fc01781c883ab086c150415d8a761c3c10e408382ba) (ReplayFast.packedGroup 6 0x3b441f34401866a0c441238f8c866f0c4430d8451066e09ec0c18029065e032c96a83d7050e262c486898d00ce49fc2008959132a4ddc2d880d722aa264416790948803060c20b83ad023e24ac4c480df1dfd0cde0c183e7080243e211ec0cb000b047c83480ad000a08f419b824288a32dbc19a421f801e186c229828704f22632030ced11941003e0078061043d0a2680995010d2a08d67aa8234843f0f9410f93c31a6a192414443d39a5a3bd469342899a6a0f9430d9231117e34b407993a2843f33dc1f283f507de325c8f2807283eb10a40fa4061801e018410f4235846a13e2030c06108a20a2422f8cfd20b60f4a22fced105131144649905b0511116e09b871727c511461f790348007000c3ba444b8006215221ac003211106d600181b48867000ca0b442f80064f7a215c00326b910760018de48837000c5ed441980062f7220bc0031a91104e0018c0887ff000c6b643fb800635aa1fcc0031c890f9e0018c9e87cb000c69443d7800634521e5c0031add0f160018cd8877b000c72143b9800635921dbc0031d7d0ec60018eba8747000c6b343a180063b2a1cfc0031c7d0e6e0018cd68733000c66d43898006391a1c3c0031c790e0e0018d9286db000c704436b800633021b1c0031c810d5e0018e9686ab000c6ab435180063a7a1a7c00319b90d260018e6c868f000c664433d8006388219dc0031cd50cd60018d38865f000c6b4432980063032191c0031b390c860018dc4863b000c6584311800633fa17ec0031b910a2664e8ef51945087e0018cff001e087c030d4e3000d003e007806105110a8e57c8ce08513340457c8ca081d70a1c4c64061801e0a8c03083f11fd10186030800f8546003c67b80eb047f2be464b40eb99ee34bc30d864504f63a2469383f1272d014688e8d2e801f0a8c075800f1a0a3b44652400f801e415c649400f8c8a09ec29c861b21da0a24653823f194601440078caa80a31c2c9888050847f191413d861b26420a1c64d888104921b2c574823f0c1a4c42144c6450852177c2af863b04c2326c0fa81370512328a075c2a301d634149838e891ab903ae151930701d60bce67e82f18c8a0b0e2c281ca81d7186c13d864501d50aee8258d368547000c1518d2883ab19140ea42a3800633fc6b48003000e43b464f4289a4663d0a11fc61b1936044c12482a2846b0a2427b421d8ac2085c2dd41cb88424da20e0d04b21ba340a030cd01047e35ca001d0ad2406018415d8003058641249018235085608740058d6080c310ac0018007043a17dc901806103821494161823503960fcc022939907d10bbe2b987f485cb4bfc6bc42c385ca0b0c901842b043a002c1258d8485cb10ac10e800b24060b0c03d8d84858742b490192ed057710ac0018007043a002c69942b3a6a6301214fcd2f086e348a109cab7059e4c32030d1fd0006084c030829f07e6020410e842b00160a1c974429fa316084c325842b043a002c9788e58843b42b410e842b0122341c8fe821d000610ac04880071b4201849788e57233e480c72e421d9fa6087211fd04b1ab108769bf842b07ca084e001842b000d07b61b08104839f0a1c9ce419996de399a0c5c4a108290556315841480a301446514119859e08fa02ac3d118ee16740f781ed059e1a7413482c28007062c02a800302aa04646634155800605540e780550006066443793a119e1073e0018d5100aa3b646534119a3fa04620ccc119173a000c02a8ce325de04620c5cb9d0233000c02a842b01d3024465c8fd31925039e374838680ab3004001842b0122039c02a86511fe63f4c67b4055800610ac048920301ce070402a91f91bad015621592030006024407381c1019e149402a80d51fe6245c32c852d1bc1015621580911bbe08d40e581c11ba2147c21580910f8601542c880e881cf000c073811908563f4c58e8198823310ac00192030122039c0c581cf0ca2084c5f68fe51a1604644ee42139fa6039a0e7cfd31a11062e073865120f5039e001842b0122039c58e8dd682ab10ac0c540e7800610ac0488d072406377c07381cf019a43aa073c42b01223cec9d08de0800710ac0058003240632a4125842b0016480c001807b1951038e8558ca880a3439464a4003800642b411a842b0016480c6b040038006480c856842b00162be468440038426039c9a9920300a242b4215800b1afe000c8fc8d32800710ac005813702aa17dc001842b0016195c32c80e31b09084e02880e7240642b421593210016012ca238d32825b0eb40c740e7a15a480c215800b1aa610ac0059203215a4d4c02885f70006456458e8d3301ce35fa028c42b001601449018213215a04b2109cdd304261faa096c42b00160a7a028d0ad0856002c9018d7700a2480c856842b00160872028c12d240642b4215800b1aee1f0c215800b0cae19646c28d8d07861c340558d43236a014410a943b020e14d492994ea825b480c856812d215a10ac0058d76825b10ac0058d53025a0142158d2d519290abe7e98cc685473254654827d1e35044e65f811319290a7e90b91b481cf37dc07384de8233103422284950a763f643978fed0aea0a7c3848118853f111479d872f18aa1e1c1e2868f209a13d2149d13509190a3620a849708ae199434c90b281cf125403a84150bda1e8c005919d08ce0e9486d873f20b2)) (q (ReplayFast.packedGroup 6 0x142e09e861f1261141612b8261193513e61d686f1024e293452b949f149d139688e8d1a890b09c409989708763150448b850f0a360ec2206d01328da119219dc52b092a418c933422188a612c2042c22108a6032c96b8fc1044202148cf8453090a087e1fa89c4810b3f04110833b09ca032c96a821f1ae62f846c1851b273612bc83484830dd6100c203800108ba361c2988084843f032c88e8d751a3a146c43384a10906362c22e821e8677103419d88651ae910366b992ff1af50cee229864d13b90b961728d8084430884206905b1f820cea206c221081a467c27a8fc1090913d629594e0890b28ac1aa440d9f820884206852b090a490c9ed8d5c890b14ac921911d27b6357a206c0cb065e0fec2af9423079610342968fed0e5e117424286b109ea1e2c13f8915284a246227ac64d0dd21c3c3038261082d088611080d509ea13e40658915128a3bd4817811d193a094c1f344f581962454a12891909ea13e67e08af9194513d64a2902f023a329c2af8902844313d41108505205e13e408e810908ba1184a0e8d128a0b4b5468c8fd31c2913e628793aa844313e48cf82210a163f4c5158d5a89f313d427c85050a173f046be45059fa613ee88e8d7a89f302048178107023a0814a228ef523b508161f8941d17522414895820489eb13e48cf84f489f313e477a8fc106a913e67e083a289eb3f04272c3fb223a0cba26dc00f15f20e62266c94519510db677a8d6084a70fbc5cf41b38bc2157c12981b30d02180a13ecd5b2456358a10fc531204d03ae907836c801f003c040821f0952114c13e861b010203aa13dc27b131e11a629887be801f020400784a91f82018213dc98f131214c41e6400f84f6003c30d808108a6032c23444b181aa47d2251c3f527851276254845308d32634145891488c70484817428ba7220a2c16e8fa88853114c8fa41c18946129492491788163114c48a400f801e42ac214400f95f2003c2318429095202c4040861b08a60704281846904f60a1c59a8103099911a621485030952020422984630162186c18f828704fa21fc59a853d01e612c43928b3a8383186c651831f262a356c0e08d7a801f060c040800e88c72be400383e688bf033499b431f80524f2418f44298306020410fd0ad043d0c7e1f88045283a495c92f846300d50c4e24484ac8163020405840e58052039217cc41f22850aee29d880482a719c40a94281881e4afa121c4a32441087621f800a838f10f4005415f80ee42b47c781091a3201d40a58cf482a719ac17c41518c8a4bca058d0ad0162117c299850500c202c413d84a90c363b441408ca48163367c003408b89b6001a017c4a5063d003e007815100c2447c696400fa15a13440a8842900c2348c0078c97005e09f42f381b328b2090c04584090922123c058400f82a2057c189800f0c360fd490f81531a69057e856831302a2348c697904b1a4e057c7978c9682bf142c69741518626003c27d90ad02a22dbc13d8d3d1da232645b38d45287e19242348acd24ad054627c815121563cd474484f482a3018415d849d0916140c77a8151262635720a8c429042e19142b081c7081208740af85e30bca1a942c3862302a2139224ecd7b093a142e32292570b06087215dc27b1a7a314432282bb24ae0fc42c193cf287e18a2283cf890c25141693691e51e4513ee6cf831289f342b411884f921de329410b86450ac22b44a138ade89f331448768c9889eb114c73384e787e2271226dc3f124c5134e65584610c922eba266c53d195512c677a8d62893b412c6ad4477a0d62762235c3f1170111a677a8d3686270c4c19e90cb07c90cee57c83e68627003c1898f3521560cea189c061066a10a413e85e709ce447c0d982431df6105c1d1831317be0f5a007c4a9215a003a233d307000d10ce20b843320e110061cb88988187098479940618186340413e861b1d12356403083b907e24aaa19bcc2f1ae1030e10f83370186119a179c50f0c8a11a2061c0c30c360bcc64980cf0802340c2358dcd19fa0fbc086880f1a1603cc92d446ba00a3412200cc930306033c295810d1a160ed429389b7122e08aca2b42f38186416c57c94911945089e6e68d6283eb30ac1538d548187030c1fa84770306030c1fa81f50ae608a432d82270c360a1c13d8b33155a0a745964227a7860f320fac0c303ea495c2c78029044e50741fa81830c3609ec9188c750ce2125c14385f5082a01dc740849c83eb030c1fa81f4842714dc93741f584263a240fa421384f6060c30d852b278639ec6b183b50a4e2d641098b30818700a430d80c305e60fc4143827910fa1002179c2f31a09030e01481830c3611aca0e925707a20a1c25880c300ee3a0413d849d90b6052c24e44b187e248c2235d05b08d511a61da86b50e4a1dc20facd5f03ea356a233c21f08ce11a44a284ab96de326224ec1451a31119e19b821f08ce11a223bd2311a06186c9e18d0b076a19243928b5b274a2e5a237c5371755119e23383f524622dbca488d3c88db177c984446b9d1252446ad446788ce11a65b78cf888cf119c30d827b16de060c69b925707e2032c96a8d0f00ee126c90994610c564e445114467a09628ba232c52b2a01118e89c8c768803507492b83f124b248c406142bb8576314219bc21f0622117c2008311066e4f24744835488bf) (q (ReplayFast.packedGroup 6 0x174989818483633f2c8e041859abe001477a8d9f1af904f67fb80048133017400280990bc209dc88e824d194a04f465093e91fce328c6558533292e49b464e413d8a7249b473d8c9c813301740c28453043e114c00284e7247e04f4299900b01ca0624211803907ba1174192847b09ca02640d84189a23a35720c2c0051fee017209ed11d1af63bd46ae40898a72463c846405d95f2001402e80071fa60f1202ec3e700a3001c002c00f000a01441ea404f8b22013c742405183120144856813d0bd60014697931704f50146856800500a243b464b40518b4a00140288d2b031217ac02e8d271dea34b40c294cf1a6a146435a8655176a2e8447b92290e7251da02ec5a5000a0a7c09e85eb23a602041f8941d2486022490f84ed299e34d417a865500b902269218501283a11741f88045005209dc0028bf91a5a241421390e5011234347c784832426009c06381c1039a07440e98bd883130a2c0c490ad027a00146978277262e1bea0c4c00503124474698428ba15a0014698911d1a5e467c5158d2684f74334693423f80ee07043ce4051801e00141ea90ad00a1062687682ae80a30014028823e829301dc24d841480a300140a48d0d027a09ec8568051000a34bc0c48727030a533c69a86b50caa23da0c4c005029204f4686808102f234b441a828b07e20622145d3c31546195469a4051829204f40028d0d00a209ee27a919f215a06260028d2d0bf2349a028d0ad000a01446984149827a062427a919f215a05220c4c005093601dc20a85dd0bd642b4698838d1a5d052600283d2827b001400583bd1fa60f92093c0c3027903ae2f584eb09e210547ca9152818717ac792837b0c2100462f5814b101a20da002c0050022041c06180790311004600880c3000a03ac13d81e1092a049c0a4427b800a030c0408179001e14942918924824f1c2c29b84cb024e4592075c00f01d60ffa130c6930a9e15f2102c5c1038d078626c92e6831b06346aa40c3800a030c0c5c4d906350616805800a830317ac31886110f1a1e1c2e0830911f1057e0f0841482972afc418918681870044005905b018504b61f793ea8187004400280c3025a04e40a5808102f217ac1e687bf043a061420a84b7136504b600585eb0e2e4a243088269038e0874086802b025a173c2e086310c660a042168f7310ed04b6086808102f24fe481d932b008204b425d814590ee1052096c1852656105424b82810b2e0f8c892857d004e1a6c05182dd04565342061c0110016416c00885eb001600140408179018604e40a2814b079a1efc096841502be53843ca918902ff25ac308415f893217ac080861109720872080c101157d052e00587e50e1614dc0934145827202040bc85eb0016474ca0e83f124ae490c88293c30b2e0f343df812d082a1e5414690b3092e009486a8c75144d04b6424815f10b9030e008800b0102030c98a85eb251209a400587170c224cac55f8831021a1d02093c4cb099e466c223845682031d0414082db1c09030e2f5928904d2002c38b8611233e50741f8925707d6490c9e185970afa199c8cb847116ca454a002c0c3000a3f04080400581860014007818100f2003c06180051aee032c040827709390016093849b00ee10542ee80cb04ee0012093c0c30022003c28981270a564f147e08d52824f3f040618513001e02046a98289026a081208bc12720ed030e00885eb00ee105406180d5093610a2061c0110bd601dc20a849b09121d2c9b680c31f8235c2061c4530022002c817811d09ce0cda042c5430439007e2958777081a13da008c0850022030c00f800f022e42e200fc01f010a040600784cc81873f0400f80110a2e02140078ca91aa6033c1d691271afe14ac0618527021a3632061c9b720da245a00fc0850022007c7e0800f1aa60eb40a2401f8022007c06187990282032c1ac40c3801e00440428517003e04047e0807703161774065812d0a4e363425180c2825b36246a982610a560bb2080c085001e04047e08d8882030044042800f0202143c6a6907d1afd04067e08011010a003c2398d52803f007c28d84a90022145c1a181210282040449b846912610406231812d1a99007e0088085001e0d0c00f8e9102821e641d68930803f145c03b8011010a003c00f8101031648c42ee83f51f82030e6c48d5301863612080c50f068612146a6401f80220d0c04080850516145c080852b04f648c44db8067003d04060088517010205fc080814b08e63532080c94d0a6e1efc45e40118202032c0588101010a0204145801086b3114c504431b82764b9a11ac4950a561194809870f0e2a08d2144c00f06da35fa080c101010a003c144852f1b110a2604281010a3e0ea47e981448203147c28b8085001e126c09a821304564d44620828901960402144c213026a126c0a4c52b051104061158135093612a41968081274a5354080872106360d6c1af8359079e0c142f494f3143a282c50f8a210cfe05244a9452fa41e387a28fc51f010a3f040c4c00f2881051600785230196347c0a281888a4b05140a58e168a4704740848d1e8a3f145c042800f0102032c28f83b50426363408e8135120e4ddc14580d712560c2c40d451f810a032c0408911051651e228ec417025b049c28d80cb025912161d684848a2f0214289c00f1f820ffa288c1332081) (ReplayFast.packedGroup 6 0x1fe03a82068007000c855807f07fe001c1f38269019a3f5c1eb911f07464bec5c990d080ff11441ff400380fe000c00392c507cd01fe20b825f000601fa045c27903a9020e02591c9233a2c645df83191f6d02062b981a280a3049c19840399baa3552019c5291e49004e2a58c98801f05043cc83cd14f5001657c8013001e00cc07190ab00a24c4c254805100260014007803880fb022c18f40338026003c01990ad1aed00ce856803280bb14e438b826915d604dc84693e3232a0f7a019c051000a004c0078ca9260e367c019405180a2004c26d40578ce2010633a85f5111100e66b08ef51afe14cc009800f1aee00e4211800523d211741928d1f02c645aa019c013051100c626e82f480371a5422a401380ba002c0028d9f00ba006c00981c70bd617142e594f71efa52c4308401380ba071c0198041000a017400d8013010200c410e81a100ba00cc00d80410bd6015c30891871efa0e942e4802c80af17042e78281028900c62f584a908a600c426e8f49057e01dc4258111119e23243ae88cc80631e9c00593150bd600c48c486110ae615c42e086331efa09ac08c82828063461c01880b8808301742f5808105ea017400585eb003601040098f25048a00cc0968685212e3c3c6b140418036017410294f6803701742f58013095200cca67804100ae184400d9187059a0b6c7928f7d0b3e0d04134822f074a1374016401b80ba004c01994cf008217ac25480570c221ba4792947706820dc48a994fb01020a0c1348f930186001410e850129660c4c2548453082a020c08888a30035015e2f5883700222afc418814b037a0afc8c481e303b60702020c05d0066002c2f593130082015c308918709ba1ebc09840578082001402e800b262600cca6780130952114c2f591d300ae462437486d5230e00c426e869305ba0b541668f7d0f5e03642cb82610cf6077c0d281072726054a02bc04100ba002c9898033299e004c2548081207603d402b807d027e01dc15f8131874a00b203ec08100ba004c25480330082001400593132076533c07a805704d201f207ac60f0bd62a947a4932b057e53fc0de82690381015ea67805704d6183c2f581bd037215dc0f181d303ca07040c681c680af183c3d3826907024cac34d82c5059a1d02020c05d0bd6020417a80330026017400585eb008253ec8a99313299e020414187af056e1a148558d868083015c02e85eb001618c4a7d9153000a4c4c00984a923a60204307826103be210411f8041027e0bd407a404180ae017401985eb000a02043818169008204c20b4c05d0bd6002c8e980570c620984307931303be210438192490dd253ec8a98033299e004c25484530102041c1bc828305ba0b343d780d902a707a479684491466140425a41318bd6002c98994fb22a603d67c8828301730b7416681b080af01742f586310b2e00cca678013095202048c4805704d601742f586110c62165c0408013095200cca6780570afa1a6ca7d9153000a4ad417a8f93070201f6098888702d1015e2f58611231253ec8a991d3037a15dc0f181db04d2070495a82f50506105461582d5216a01f41ca8d5480372d8c5d387591741004e02e800b0bd607440198013025a4c548668af919a9004e019801303a20174a67801b04620a8c66580570d6a195457340579ce63cbc673401b8066004c02e800b0bd64c4c41b8f2504d6017400585eb002600cc98988370c223c941b8801b230e0e9416d82cd045e00b200dc05d0bd6004c0058033262620dc792861106e2533c0e8801a8067001411d805c8027074402e800b0bd6001411d8013025a15cc79282451456239200dd0970d0a3a9a009c05d038e0744040800500ba08ec009821f299e0a8c00d8f7f08a617ac1fe803300ae3c943e683e3017204fc03b841501ea170c15b40b9817201dc20a86cf00820adc03b8f4d0b8603ec0d240578bd602047b785770ce61b3c0a986d5027e30cc17a8f790569006e02e81d108a60204002823b0026533c10f87030bd609a4792814b03be474c389856f108219ec11f81e7038e015c1f0801b0822113a0f3c5eb0c623df4991405780ba09a479285eb0102105402b8281089a0f8c34186ff008209dc1be8107056a079c7ce868484ef1e9c94f9152843f06f42f591890c2209a42b985770ade07940f181d303b637fc0e081c7031a0ff20e0c077027e048c6198857109e21144298843080a1d74647418d882a087c25286e50dbe04fc61982f518560632009c05d001617ac98a93130026052c7928269068251dca8b918680270174002800b0bd64c4c98a80e5231218441348abf10620afc0098077278204fc61981c107923de211dd01b0015087e8e9841500ae1f341f180270da20af20e8c00500ba3fdc00541c19dba3bd475341b181b206920c4d3830b4e10520c2c007073504f65d192a31741017657c90ad00b90266333900e80bb026402e8ca70e52326202ed0ad000a017409e81851abe06c409e800500ba06146af8d411b0641ac10b8ef51afa402c6c592a712d104f6002805d030a04f4299900b1f9606220d9c6eb206d062683580dd031253cc137842300720f7458f8479162e4b3c591413d80ba04f41fa94f31e1904f602e8005030a04f40e0823b1ab634f40d98d7a838334ec6ac81b328290616983919f08d502668568099194e))))) (q (q (q (ReplayFast.packedGroup 6 0x5a62f5918903b6184203ec0e508a501160b481e30c8a186c0c780e503f201140ef821b00fa07541438279223e2abc59b8b33039e4acc2988b3f167a11fc802407d81ca07e402281df02d2117c0f140458c3600ec0c78029029607a41f8941d008a0c7c03e8fbe829705a40f1864507b216140a54169831e05a498a81de82d3063c2f380e503f2014c88f81cf02d214cc93681e908424d24204845d09220c940f7414b839607a2072c20f03d203940ef8035031e416c7cc81ce81cb083c0f481a5039e11840c7814b03c600ec0868ff703aa039410386b50caa0ed45d88b75045611d2107c1a5039e083c0ea818f043e077c23382070a2a4e64a0e421f8296078c066820f03aa1ad40d281cf0a1a121a107c10d031d069682d818e83334b3c95191128297063c0a581df019a05a429c926d260607a20b4c1df031e081c98b81539b9a07a20a5d315031d018615481ee80b300140e7403b807607a403081df006a01640d24061831e01840a9803b03d206940b481e3029615842f5901b1b3e0754a6788370d6a19545e14169831e3f2c7fb81cf000a07e2030c1e502a6069401d81e9031e01840028151039e078c29994e11e3e077a0a9c1a502a61ca40e84153834a00ec0a98b6f03c9054e10381e902a607e4002851b039e1d2c9bc81ee82a717ac103814925aa07ba01dc18f262e00ea0a5c1d10e52069201dc03b034900f688e81d0807710dc0f1400583320014000c461083e140c2458f9907b60be42708481090612b4000803b007a0e4c366867f05f64b3422187ab0a9a197a04ed2ff040d01be21c818e80ab3f0410f80e90296000c107841703060ffc065809100aa054c1aa806f02620bc45b78a77065e0cd417783ca80df104c0748329007e126c09a82f116de0cbc19a82290ae600a4134806f11be3ebc04e415380aa087c07480910296000c01f8153041e105c92a920d088a05a424d93c523de024c132936a80ab087c07480910296104c194800300ea00fc0a9820f082e08ec19a823d02d20fcc09682690052126c09a93c5029217bc02a83ed088a516c8f7809c80ab0f4402a8431004d08f610f80e90122083c20b823b066a052c001871701560fda11dc14b16de0ffa0a5c14b043d08be23e8980843f3f041f3420f841e421c1f3421788024eea107c0e9012209247f0800b07fe179c13c823c841301d4365415381d209b40a94005800a2fba103c00519ed08160028cb88407001465d41f9800a34020f7c00519e907b60028cfa83d3001467e41e7800a32ca0f2c0051a11078e0028d0483bf001464941d5800a342a0e9c00517e107460028d06839f001468141c1800a32d20d8c0051bb106a60028cb6834b001467c41a3800a32f20d0c005063906660028bea831f0014188418d800a2fb20a9d0ad01d202441ff800707ca000c13c85e702a605a696a83d682a74c2c11e8416829709b40744003800a000a0a2c24d07f504fe372929e8263038c08490ad07ad04be4ea811d93be11f448a40e9800a0c440748005000e0c8c188811d210e105a08ec005000e0c44191811d241e0e0a08ec005000e0c4400281350646032c08e890726ee4e4406b8c41059a0c2c498892705220a0c49540fb875a04e449840e98642000c0058f6105f9038600280e9016700140058002812b235c0798bb2808704bc04a863f01c203ec01f80b3005217dc30d8fff17c644d41428075007e2f8c7ff82e3059e1a9ca7a806901ae46ec02186710cea11343e540fb800a02cc014863f01f6373c002827906420a84178820f24be36ea07dc00506420fd413c861b255502ce8918fd31a750256097813101c204fc04a80b316de39c2059c145012a0edc76f8131005210ec1f882c31d450256002861b0006051401f81310c363ffca7a8be3226a0a141049257012a02cc4be8a2f0b0a0662059c61b00ea04c4059841501f610fca8489dc81f7186c0598fff007e2f8c1428209059e53d44fb89670c2227cc16085ab2902267a059cfff007e2f8c142820929ea182c4fb896713e616ac8af8d72812b3ffc10182d705c600fc5f18fe300ea00a40d4802712fe09a404a84150c1607bc0598793237603b43cc94b2812b03ec04a41458262186c0e7413f827e4c5409741318c8a1924098813f800a186c0014131a62a35cc771901b284104be8568ca081c3038409782970262186c12583b91ffe4c546b9894b005210ec1f88d590b421614a7a89648263001409840e1800a04bc070813184963402070c24b0c3653d401f824507722f8c6088fff1fc6303c098895b129600a407081f900d104c630d93151ffe35cc10b8d3b0052497c6ac85a10b0a27da097c24b1941046608c8414825b19d4332856f2891046645b811509ed00e62fb818309521c741e687bf1dca00e2060c671093e045406084f6822b127c36e841481ff045425940c380ee20ca056d3af13fa0ea446991af0591000e001832121560c42040c0cf0761006612a824f0669000e0018019070e3f041dc40198006024485580e3018604641ff92d507ae032c090851b0bee04b40b784a101020cbc21b90772736219c056848f0032063a040d2d507ae2dbc19a8269010236d40f680fe825b3ff41d14119a5a20f9a07ac3650c4e04ea071d0ad07c9030e28e83e5082e10ac84e40b984ea04ba001c003215a0ee2001c0030121) (ReplayFast.packedGroup 6 0x26f2018c6490caa33b2007c04f02ce02a4009852b038a33bc679864500621efc007404f809e42b4655404f8026071402780a9076a029c1018ced00ea195405640a7809e02a41da8013038a19240538075015b03cc4de8df5079a0dc40d740a7831a02b2027c013038a029c0278202814f01d421e843f1fee03cc9b283fd163246f40cd8083082a470c167860d01ed013e08181c0806309a40274013a15a004c0b380a90e96054c2f591d300622f3c20a87271942146c08780a70a62487c397881518a6060409f860f0e1a049c5378c9a814f004c0b380a90e96054c01887271942043c0e28ca50bd6533c65583b50caa1ad45ba8a95079a0dcc93a8614802717ac0e28013014e00c40028ca5082a10f480d843f1fee468c9b294cf19560afc04686550d6a2f240cd8ba100362f2a053d01b299e029c03a843d087e3fdc8d183fd26ca140415f8b19237a066c3428ce722ea3312053c1a90f76068a009c0a91f82029c0bc8753015217ac8e981c5179e328c28780130a6e4f0c56187e511b2227c1fe93652076054c0ee8147153e0c6490491e315aa28343e7847d0d1a2b6a009c4891942004c08b8c9a802731341348012821714dc19f40a782f20714a67875300ea02a42f581c7043a0ff49b285430f36029c2468795093212ec3a08153118608aca598c2b021632aa0bcc5eb038a06a410e81d10a86068c0a4865502f107460ef810d2156079a0e2d3170389073e0818ca8839701d420a409f8bd6027a0e2c1cb039e10fc0e88c9d17a62f3c0e288ab20b604346548ac903e2134c65141c5887e14040548ca1038a402c0e98cab19524e6c37486ef193602ac25541d381521d2c15841d183963f0405441cf839602a47e081de8397059c7fb90ad193a07165e88bcd1942000465141c38e9632320b6c01d02da0e7480a4179838205e40ec894e8373114c2a18b5c83430fc462340e981d206820b3c167036342b40024041892a010408c40c1892a04641f78041818201040d841b5892a3f648098445099106c67fc833b05ba1cfa0b3cd9f239206c400181b509be059c0d8914d1e8e02720dac1b11bee000a0b3c1b5239245347fd927b2662059ca4e81b1050906d68b4853502ce13f439981b124ca4cc20d8cd9f04d906966538cab0c9e45220c7d0ad036905161258144831b068c0e08725040505de25b8ba50389054608f81291a6902be0d880af1b023f048b68e55244a3862057c0af19d6454475740af836201d464181771dda06340a8818f1cea069477780af043a01342a141a587424c54774818d05e23aba0c7c3a1262a10dc7744151831a3abc1d081b102ee3bb498a8ee90876071c01481511ddd06361d081b107e210ec6c0802904c505de1d0911d262a3ba20a8c1511ce905d62078171a37a056c00a9015020a0e74a184169869e0154003838882bf01d4207862d022a13fa0a9d0ad1929042685681091929044e0898cbf1935052e97e82848247012c742411b85c2011c3d640ff91122d4a072ca17142a11e450e40c3826a0072054d0ad192d027639f81750385021e78f834880fb014c06a40778b5e16e45b9406f8bd60862030c3a5057d01362f58753011e0a043ca804c80b30a4c79c4051a306070c3a2404f96de3342026cb8f0c21011602580a8807b1eb4023817b1bcd00ee0218ce4806301d4002c03103d200140a581e4806300f4018845d031e0fbc01d81df009e073c022921f03a900ee9e4803a808b03940fc8519242100c60c783ef000a079407281f90062074401d818d03a60fa400a804d008a075431e86eb009e073c28c8589095a09142488601096a07bc2ad8107299a381c0b881f2808b01140e7804f81ca07e4002911f03c901160c783ef243d00160c78045009e14c40e7800501ca02740fc404f81ca07e40228501006207440ea86eb000a4e6c103404580620744027804503be53840c74045800a081c0a9803103a20114027d11d03c501160c783ef00dd00160c7803103a203940fc803d008a0754375800503d20fbc22080e503f2063c280853329a6073a002c18f01ca07e4002853300b1001601881d101ca07e402281d50dd6063c01e806f07ea077c0028519039e12b4201849100c246da022c18f007a2d9c0ef853d01ca07e493681e9258e073c79d8fd703dd00f60f1803d006301140f285eb031e03940fc8031009e07a4061874b00b100c602281e50bd600ec0f1807d01fe3c9413481ed006207bc091831500a2105440e88610b6a226a028c03b008a079407f8f2504d20394018818f00fa048c2f5861103c6104402886670e0e05a40af8d9f0799014602281e50bd6063c30886d900763c9413481ed01ca07e40f7811b0e3601dc3bf853d00a101de21f818e806300ec02281e501fe3c9413485eb0c22074c0c6807d03c603940fc80770e96105436781cf0062021c0b490b5037200140f44169807601140f28f2504d207b42f586110e0e1a5c34581d50caa0ebc0eb8b750b6e2dc207fc04503ca17ac01d818d03a615bc2bb8177018700ec02281e501ca07e40f780c3231209a41c281ec818703940fc81ef09221ba407f407d8076063c02281e502d21ba407281f900fa069406181e9000a402c0e740c3807601140f281690dd201f407281f9034a1c340f687070bd606340e981b901860e140f741a583c6075432a86b50279)) (q (ReplayFast.packedGroup 6 0x46c0d8415f836201240fe8f3882b3143c2818d2a82ab0b3c16d83ce82a700ec0d887f100c24052092c1b10be204920a3c5691a4d04fe0d8803b241a22ec8ce8b190632055208cc03b0a56125408c412d847235fa094d3871a75049e0d886b90aa604965df81ca82470b44885411f80761d1436e85fa822f21e427981170ece1d7c5ba411789e62ddc3b68bc682272c640d8410f9db20f92085c7971ac504269638eb8820b06c4023816b0119040e9b281b081ef07dc60840e9828224d206acf9b0f21030e3cf86f88183059c044813a817b2474488829d121102e60b38089031502a610d8d2e814f2dbc6914099836212840e5816f28a213fc0af8531225a4d62044c009002f32340d840098362059c05391cd0152005c1108008802f08040d84009807606c405c816f0942030405e8105289a022405380a9239a1d2c7ed8fdf02ce03542298141065a0d741b2836108162bc421680c307fa45349a191191ff2002400b82e924d202640748a1f141e288450c8e2a81d325ec0ff40c381aa00140668a10818300ec0d880b9094205bc21684fe817306c40b79014815300ec0d884a11fbe05bc29592670d965144818842d0be23cc406181b4814f06c43a5809081130d9c857405d82ce45b468640578e2e02aa020c04f0362015c104803902ce115c8899013008204e202bc03b00ad01060d8803b046a082429581670d9e1c3c1bc837b06e617d445b80410aa2154c2ab8ab50342012c45d80270182066401581eb0f5e1cfc1338e5f223a396a027c04f0112017204ad1511a4d022682d803b0f4206c203ac1392025017685681b100ea01740484075801601767fb8d2c809f013c8568d70809f059c8568d2a807701d40d8402f87e20012007cc2b1eea0afa002c02f000a003c7e98204805f42b4027803b005e328c04a80891956029c650853723d60172053c0a7015200ec25840a7805e328c0448cab012a013c29e83c3014e403464a40a782b606aa044c00f194e178412680891fce3282044c095001e329c126803b014e041c04480a902120ed498080d50196284c1058377144d022601d804f001e329c32780890129029e0278095005e328c01d80a70a7204dc2868a88814f02540178ca301520ed405390831929029e054800f194e093401d9301026a03540658a050416281a04ac00f194e09340178ca304e2326c04a8cab0dda0ebc05380b9268202a41e68515023e144458284c315fd02e664d802f1946325408993c6814f326c0078ca71956193c126802f194632842458e4d202d02560538095192a003c1388ca7049a00bc651804f0a6e4d04054850f00762c52053cc9b001e09c4653824d005e328c65080a70152050428484f8814f406c0274095993600bc5d68ca280bb02a401d80d50196143c516403ba15a114c1f3803b1952003c653863f005e328c0538c9d2582118402e80a90a1e11bc65587250129029e01d8ca9005e328c212800f194e177c5e780052242325405388bb241a160c222847108da0b4417080b8814f0f9c0028453001e329c0178ca3007632a42ef9121192a4d0405483ef194a3ccc1798505042632aa02ec3e71fee114a01dd0ad001e329c01d8ca100ba4474652405d805e328c1f38bcd17a200140008123193900ee1f3810d001e329c01d8ca50abe069201dc3e7005e328c1298ff7193a4eb4054402f807600bc65081670152416c02a40398cc650a2017c1670152146c01d80f7000a00bc0538cab00720ed437580e902063db402e4103807600bc0b380a9000a040c77283670c4e0172081c02f0dd60dbc1b9824d130503a649b89b706e627ba053c1670152402c02a405d8076059c05480550a6232ac0178327192900ee017825702ce4a040544031859e0c142ec402f82ce02a40078fc1194d004e0d6832a801f00bc054800f00aa004c01d90ad006203dc002845301aa032c5048c8d027500c6007802f01520154009803b0062446c6544031801e00bc0548055002600ec88f800f005e02a402a80130076446c651400f805e02a402a8013215a0714652805d195600c4053800f01fa035435a80cb147503865818ae9015b0e5c7d693ba814f00bc05480a7193233440ac8cce80bb00bc0548055014e042c64c802f0152015429b810b179e1c2ca5180ad004a0172056c70b005e02a402a85372946009426581071936084c899815280bb00bc05480550e1614dc26581070026071484e8ca9194a1914810402f80ba002c1cc85e7005e0f9c20b825502ce061407080e926820dac09484350926090202ec01300ba3fdc01d405da03600bc0b384a900ba334c7fe8d4d19d61bbc81e405d9956328c46a8c9a805f02b40b3839b014e33340e0805d19be328c095901b015e14643ec84af198612240ad802f02e102b6056810f0e2e116c081826926a9040e05680132036029c6688103199d043e0568013021e42b40e7410f815a406c679911f007502b605380e10832106c1a38717026e09a409680ad1e6e47ac3e78699267502b60b3802302d1029e0278b6f002642b4654404fa15a0f9a007c00f087d00c60188cef0c8a33ca007c04f02ce02a400981c50a5600ec0078ca51956195435a83b501ee02b405340f782ce048405440a796ea49d454a400f8026013c295803b02ce02a40e28125001e0ed401880a6815b37d44de40a79486) (q (ReplayFast.packedGroup 6 0x35f49a38d1903be056c9c78015009205e40a58d4c80bb10847fb92c71ae2179c20484890922061468c85ef02e9013e04a931720ae34ba020c05d008204540b38d2f1e3a349a020c05d02ce013c69980891a1a007c0208065014d010602e8167009e34cc0448d0d1a6201049a393171a4d013e0b3805d011234345fe84d1009e124405480ab1a6206cc8058d348157014c104821d0bd614040a680fe815301742688089009e059c6868491201602a46978d350d6a146432a81b30b7a12b4698855b00f31ba48bd405da15601e400b805c80f31344027403380660772032c2ef00ae02ac69a8d2b0dd2146424884ac8083059c26880411a55014e21f80531fee19cc33482d705aa0b2c16c82ad055614ac29b87410d8a0f3c032803f034607fc014849b28ce51c411084c304e607d2032c0531fee14dc16a852b0ce61d0416583cf0cd21b140328685189101960298ff70a6e0b5429586730e820b2c16c80db079e19a43629105019e1a146e68c65039e0fbc11280bc80a701940298107149219a4165843f00f2059c29e819f220a1b14097407985960b6406d8915019e01e45fc406580a62924165803f011a030488289d500ca3ebc06a823d1389035633482cb0d8e0472032c03f011a068c0298a49032a064c220806513ba03944af405394920b2c16c82ab126a035402980a481ab19dc01f81a3005219a416b824f02ce19cc33c81df094e08842bf910501aa292418189d513b22714230823d0aca31fa127c2cb05b20aac52480d7049e02964ce80a51229093e5248934849b35cc9288d1a844b057c11842139fee0242069c02901a507ee073807a81a7034c07e41cd80aa060c03e907e828b3b5472441338172150a07ec22500d1039e125813329e6091407e824d158e30846ba81450816059c6be848b0a06073410082b9077e12bc256810701cd07366be911f1b11051612680fd1aea471c68e808910c903f60a280fd1fee102a07ec14529e6091412681cd1afa07ec6c58213045203646c180fd254e07c46af865508c22ec2109c24d03f6362c0c18145019e37346af807d123a195498b8d8283f707346be81450266084c8418d1c839b416c0a240bb861e036a05ac2d1017602d405f8069039a07ea107c15f041506ee082808f05cd03ee1e39055054d03a601581ba81cb0a744d940df807e0234229815b0f3203a206ac02f039d01d62958167041e1c2c10b80d4803f02240b3801f00ea0f9420b841d01f501d603a80b902ce037c12a84950a5613dc12f950c81bf02e4295824f01be095c072825f840a125429584f70dba077438588b684af059c12a40e58952134409982710082033c07240758172059c03a82558272119203ac0b900ea1314206407582ce01d2127c0b9049e037e0b380de803f02e40b3801f01bf416c129401f82ce037c120801f082e10740668139120d007e0b380b90272059c1e6852d092a007ca80425380aa0f92127c16700f9090618380da845300a4114823d00d908fe01f8170846701b4a77800482ef012c295808d035248b40bb83ef039d0366017813e80a7014c06c402b80a600aa118c053046508b6029822c80d7014c118400580d60012036c06d000901a6034800480e301c400240d381a60012112c2250009019e0338004845308a4002406580ca0012031c063000908f61fa8004805300a4002403f807e0012026c04d043905be0c1816e83eb0dfc0fa400f8e8e003a11dc60f047d083e80d820e83134bd42ec40418082024207ac0f5028100c61848030813b0274079416b8d5205aa0b6c16d031105960b287de843f182410f40eb82ce03aa00dc4bd003501ae01f806a80db00fc0364069807e01a20e2d315038906de02583ec83570c141e740398072458c22b4115887e4c5c0d48113009613bc0db8113177a06aa04ec115013908e627484f1035a05e20d2c725034908d620791e7087e079c308422183ba082a059c0b30121021e12583e4800f001c0028167010d087e2a88316843307a4832420f8a6e45743858c4e807700ec3f841b1959206c201ec03d0361016602c81b080a301440d84045808a06c2009c03b002505b60b681b0813b02740d8406180760182105c7ad036105d60ba81b081ff00ec07f4177807605da104c03b0f4501360d8803b0099070e0e181b0822b00ec08a41f183e206c2041c083036101fe03f81b081eb03d40d8418980760622103c2b30361081601d86ca8407514c0d841fb807607ea079c03b01e508062b581b083ff12340d841f9915606c20fbc89f036107ce01d85f283df315c0d841ed80761e720f4d5070361079e01d879483cb00ec44440bf807602fa0f1c03b0ef5077e8de81b083bb1d4c0d841d9a8a206c205bc0b70361075e45d81b083ab42dc0d841d397c606c20e8c03b0e4d06ee0dd81b0839f48340d8417382e606c2048c0910361072e84281b0838342440d841b59b6e06c20d7ceb7036106b601d842c835700ec90941a9a33a06c20d2d2470361068e01d86d0834300ec3674199a34606c2047c08f036106367b681b0831700ec3414093812606c2024c0490361011e02381b0830b00ec20a41818076170a01fc03f0361009e01d802682f340540d8408d811a06c20b8cf390361056e0ad81b082c305840d8416582ca06c2025c04b036105be1e687bf0a1505ae187938a8237) (ReplayFast.packedGroup 6 0x7c20b8019014e0f3201eced90745006600f800b00321c2c380803d00623c647cb870b003e002c3808019007a00c478c830d005900f620b92a3012a0ebc04b826716d22dd439e85270d6a059c1b1401f803210fa00ec5cb2925006638584b90986007c00e8d5501523fdc0c281ed079a183400c93f31e3245bc199401d803e12e40ee84c30e221c2c0228ff7030a07b41e6860d00321aa478c82cf059a007426a803c808b008c00fc4c30e16059c2958205079a112c20b860d0492007c2178a4c80331c4438580311e4a03cc00c80ab0986131413380450fde031c7cb80d303d622e406240c7803200c40248170815700c400c80490e163c9430987110156031c0b88f9701a9031e0798045018e151a06ad31901a707f41184049809200fc8d28e0705fe08c2055cff7082e034c199933505fe3e5c703817080331c2c79280f30e2200c40558ff7082e0b1c00c833301a73d4c85781cb002a075200ccff7082e006426184c5008a01ac9b08aa881571c2c79280f3006202ac0698267008a4d8406a84c50fde2aa206ac70b1aaa0354a25833281ab1c2c6aa90af02a223b2069c0310e163c9430987110a8e130c063c43d02da046c08181ff04160b8c26a40ab80d600fc107404584ce10fc0b44031808a10f401840518d9a4a62018c00b01561c2c06380310a76072408f87868063031c055870b082e002c022803102fe1852018c5ef0bda05cc02881a70f1215cc86a860b006207a407d40c781561c2c00581670a5a540400b81388157105c00580450156059c10283cd089617b4124817312e2182c0d340ab882e008c054ced907950116054800b082e011405580a782ce029a055c44b079a26f421983ff0c920f2a022c0a9082e002c02280ab0a76034c03e80cd1236247406a842f018e241a06ac3ff07ca18741d681cd0efa248a069c05504a6021c83840c7815202ac296853b097606142f7870b001601443c48217035205c473c803e81571c2c054800b03921e1c08f81670386414a054c10d00a6020c1f78ff7008a10fc29581f101521c4426184b9097e079c0f6860d0baa057c110801521e6460416f803c8153014c04181c50a563fdc1e681b1185602bc6aa84a902da094405580a928361efc53940ab879a30ac6aa825101521efc03c40a99376270c30e8108810707748ea81f8808b1ab4041804500a60fbc0fc80a8808b020c00580ab07c20112055c00b015336cc2d1804902e1029e01180959de20f2a041c5c10d5a160c33b85ed0b1e163410290a701061c7c04a8169246a0d4204ac5ed040a1ab433b8023010708d40c240799a6a14dc69540358c9a19140208035007e10f4046802f215a2fec5fb8d311a4e34cc10e80eb000234b201dc0e700763d8c36086c9061a0c24967868d25460b34091930104e2007415381eb1aa235542b28b2716021d3c592406583d20f3a02ec05303a64c9c046405b83d206aa020cff7000b059c002901b02a6016c01f81c5011a077c06c814300820174032825900f202bc36d8e1280f3140c27191751bf901960218ee080bb001402d8167007e077c0e2901b02a60364020808d028601740218edb1c1e3e7c6bb405d800a016c0b3803f03be071480d815301b201040468143047e09d402e851900ca01b40b1830321ba409468c406d9ffa23a2032c51922ea04ac7fe84af1bf6385c20184070caa4be202ec0af00ba138c6b1405d8a06138c8ba8e0080b7060c01a4005800a060c0b381fb1aea006c6be803f0a06077c3ec8d1c808317ac0929476800b3f4c0c1800500b6010401f808d02c2077c0e980d302ce014c02e815f03822fd48068c1480bb3f4c0c1805b008200fc0ef808d045200a40348197223a093202dc0050306016c0208005007e02340ef814300ca138c915805c80cb3ff4002405d8606044401793ce80b7059c02d825d00ca017401f808d028640947878d1880bb09740c1805c80cb060c0ef803f00bb01ec00d405b82ce3f4c69e400583060014020cfd3003500168568005047a48fa002c03f011a077c11f8053008200a4002806d018e53bc60890eb1879010601f81df047e09d42fb80e7270e37cc6398d3a806b42b400dc041009e00d400d805b1af6179c13c901b1b0e19243d4405b8036191430d805b2036042c77b83751ab5016e7fb8035027e406c02581df03a606a4089801b0c36049c04181b7030a48b47cb90590bba1b2402d822304362b4c9568bc480b735c46b98d790c8a069200dc03500b6017403281131fee35cc88e8d752036077410e94cf1af2054c0cd86550d6a30ac374801b0279019602e805b006a019403c88a9038d01e66b9911d1ae9019601a88a92069017602d8ff71aed016e01a805b0096044c0ef814300ba409468f405d8096077c0e981130952017480d85eb03ba0874a6784890a02066c25684af0dd218448c4800f110e09a41a5405d82861f6c88e8fd71a39016e01a805b258e04b445481c700ca4f3c057405b9ac222a40e38d5f279e09f201ac053006a081c03c80950916140c25686e9014e4c5c6b08199011e080402e82d11abe09f429e805a814f00d403c911f012b4c5c7fb8d5880f300d498b8d5a806b00d47fb92c71ae20174032901b015d01961c78d7c80bb406c0ee843d043a12241408501095a170403c403587b204b402e8213084200d426b805d1ae2)))) (q (q (ReplayFast.packedGroup 6 0x1a4009802904dd004621f823f0a5614dc03080d9007e023400380e70022052455f863103fe048c2aa822b0d9202fc342802901864b2a008c43f01b214ac0f88537007e0234003801304de004401480b503fd004e00380e7121625dc01d822e8023103c2ee843f047e14ac29b8061007e074c029800701ce09c4137813500164fdc03281bb0d0a32447998c8a801f00fc06e818b005201a2005c02901f9001e005810d001610fc005843d001e002c29580af002642b40038717002a00fc0e2823f01b2074c0088d870b42358c0f88d8d20b22b5a00ac52b1fee34d4067822700960fbc0d481770226074c9808123286a019406980bc802742b4005800f1fee34d400a8023044e004c1f78df5002d004e0058ff7000e003c00a8023215a34d4009801f044d008e0e280a7047d005e0678024802b002c0298083299d004e00580070e2e07448898f9b0231003e005843f0046005400b800b1fee42b402780cf0e8e14ac0078013004b1fa405e811b0175008e00a874700163fdc00cc30900c900560058ff7000e42b400b804f0a4e033c3a38717002a08ac1208019147228d43ae8a3680331d1c29581531246247c3a48920802b1d1c00580070e2e045c615852b001e06c2008c01122f5004e05580310046073c003871700321d1c00592311fee110400780f318561aa4861801700a6015c0098ab10d8a0094980866705b60834051802b00fd004e0e786a90016110402980070e2e0b3435e8f97007a024c00a93f500260e0426084bb089e436c0c2403d859a002c9188ff7000e1c5c0bd93250292182c0634025804a1b12018c023039e001c38b80190e8e002c9188441001e03cc615801705a20b8436486c500ae009611681888047002c22092310032003c01184751e22011c89a80928047002c00b80070e2e00643a392310882003c0798c2b003f075c00f80570b1e03a200fd4931a7e1b22007c7470016014c00387170106533c0074019801648c43a38ff700a6001c1158019003e07740418011092e11c40e7401f8016110400c8a6b0e8e48c4003871701e61f4200cc00b1fee1d1c91880070e2e184430c917b081e522c93a93510fa1005e3a3800b1fee001c38b81c5047e416c21e802f01520134056400b8016005c00f802500323f041c440198016005c00f80250496006494083f88033001c0058017003e00941258649003200c402a40198016005c00f80250496192413c8019003e005c00580070e2e09a401180e115d208241d49157165500c613c800b16de264c4bf8f97226a09a406d8191067900961e583ff07ca094c32482790192264c48e8f97226a036a00fc01702ce42b401183ca802f002c0038717002e007c0b3815d026e47ac44a8afb0a760aec93f84990f1a05943a2401f81c6005c003805500160734067807d003e2474134829b1215007e02a81cd019e01f405e891d052a24347cb81fd0459006600c833c802f001c1e1801701c5006679a83e4802f001c1e1832d00aa0eec3a3800b0e2e17dc25480cf00fa248448e865d0fc61f743eb8fa700324f14098890706de242c1478299002d00663c2877d123e248c88b8391002f242482c890c800f17dc2548019000e060c00f841700aa0eb400b80250e8e00f4067807d1242247402287850efa00c448f89230cfe1b3437987e30fba1f5c7d3866107222424486830501a501160c1805500fa033c20b89170a1e421c1d1403d800e007c20b83ad039900960038183003e105c1d683cd0399005e0058017026204e432183cd1261007e00381830032007c29581d1041248c42328095006204e40818099040607bc03a9156803f10fc0128007003e1efc0c183cd007a00642fb84a90d92003c057843d0206054c0b881d3008a00bc0f8804d0b42014482c895a80a326f403b89b508c23aca022c225137e26f44e189c112b619fc0289116804b001c0c1803d05a20b3c21e810303fe126c110401f80a6006429b801f0f0e072408f918903ee09aa00fc019007a01e429b94a300a607dc0128185008a17bc00f407993ca09ac3468b54808b528c0128c7d098d00f60e280310b4a001c0c180190bee10f408681530432172c2e285d10f7e430c4f2895b137a270c4cc89b9137606f410886890c3a0f02003c019008a001c03c803d1fee416c0868153079a0344057403d808a105c06281670079031620b800b00f2001c022801907ca021c1cf83f906c60814322860b165209e40ce815680f3011400c8619048a01e40228ff720b6053a02cc10300b1001e0038ff7038a025e856804e812b14ac88984651f36076409c40078032001c30c8245008a01e620b807907ca0e7c80181c31a1901e60b390710745001e01880450b9615cc2df81d7087a02540b3800706ad011604b80c5008a14dc029808309a200c48d780791fee0f3400c80d51f2e2ac45b040d5812e0314022853700623fdc1e6802d887a174401640c7859e0c3404f85d6818b01e404b8ff7008a14dc1e684d1003202a2055c6c91e8a3e5c51f400f801e30ac1d383a503621cdc0d785eb03ba04048bd40a9887a054c0818c2b02e2533c053cf970d9101e602280970a6e3fdc2548d551db201e204bc04509a2105c01180950a7602a204ac10f082d011600c843f082e002c0228019067101161ff83e5262249341eb401f859a0c2484d40198e16) (ReplayFast.packedGroup 6 0x14e13a803e80a3006c046403f800a08fa00dc03f000b42b400d92d10009007e21f801e809f017400f4009801208ca003c007247d013600380de809708a400f404981b2007a023c23d003d011600380f68087001c0ac4041800e04a201ed00b003d00ee0e2801e806f001c0214035a036007a019c009036900c600384528007000c4d9402f80062d7a016c0031369009e0038d76804b001c6ba4019800e35c200ac00316ad004e0038d58800b004c00c8005003e001c1ec80411ca2402c00a401b8036007a00ccdcd0027001c00f8041002638cc067807d0161004e0099317003d004e00f8041009e401c003821b1ae50026029801e8007001c009801900aa060c00180cf00fa00940608009031e241a012c0070026060c00c805500fa0202010c2691899006600380130032114c96c4019800e114c01c803f011a08fc0298013004203dc00c92e7030e277448a829d29de257a00cc007007e023400c801303a608fc0c183a9027603c40ee822120b24e4406580bc804301ec00384530536277200cc019000e114c073826f12e9006600384530026060c01c822900320414014823f01ce00740108045030e24544ee80d7053a0c2c4af4021800e005c229803f011a004c0c183a9028203c40768975011e00a401f808d047e014c1bd818100d205ac0d68788803b00fc0e9820b20b24e440344019800e00a401f808d027613640ff80b501ce24a200bc007002642b405c8007000a0b92009c0070042001c0098387010e3c3c1f24013812e004a00ac0070289004e8568013000e001469a8d2b047a00bc6978035201607c40a389e6802710f41f24011800e34aa002c0390e8e007c00280e7002209148c48041002607a40aa805b050a03ba009c0070e8e007c0128011008200ea008c0170e8e00441678f830046055400f80250d09004600b800501ce004c12280110032087c2b78037002a474c2ce86a9040e19046124015803e001407381a10e8e09140088017003210f410f802300a6492411d801503ca016200ccf250092082a00bc747003e00140738025048a004401193170ae6017c30980190d0900560038053043a00cc2a1401384960012008c007004600144a580132236001c002894b0046004c00f8011007e02340a180e7038a005406c8d37238e138c68780891a79005612380048027092c1238d228023008c002801f0026001c00f80050e8e039c012824500a600440e1816f0e26005c00f800501ce06843a38025004610f408a88a9002a182400c86851e323e5c016401982aa016c00c809f0ba9005600f843d0e8e0094002824500a6184c0f2801d0a0e005434240178bd607cc318854f1e490046003800501ce1d1c0118085000e00144a58521076a008c1228747002e07a40aa805b00220a140908a98802f001c3a381b8800b001c00f80050062009c01e8747008e005c0a94047807a1d1c0a98007031a0782022c00725cd00f600387470266001c22989e313661d6c4eb403b8a8600ec4e189c10e9a26da01dc03b14061d9c4f8403b8e9e1d6c4f74031804e1d1c93a81e9079a0194a7f837106120c1c0188039000e114c3a38543014a1f2201cc007017100c600380b9000e019418383090456150c3708aa48057001c26c4027804e261401589710eb225fa015c027130a008c3a38065061226043a8897e804f007c3a3802582a6027411c843e8047001c010c005003f001c0594017800e059c07a401585a60b7c1e740138496013a008c3730799001e0038011046e005a003c01500260044027800703f5005e009801100fa007c00b8015000e00940d08021121e0ddc34b810d0e3100864838015002600841968345122204341e64021804a008400b80070046009c6aa8d510c9e2472013c0270b4a008c1b88911122600ac48f85d1017900ae0088013000e24743b58e5f276a05f2013c02300264a8c48f802706e224440158e5b0ed62472015c0110436242403581db123216cc48e40279aaa1ad471640258042241c00b801512421194012890f06a60434009801102a6248c0158911004e0f32015c6a3054a0044175838b23321ecc5a38072804b005423289210042241c00b80130952008c012832d069a0f34488402582a6430c491891f0e921b3433f8d550dee0da43f389111eca0bdc8cc4021802e09140088015002612a40118021065a009448b852b02a6248c0138911076a0eac1d9803112421b3401590c3123e19fc3f686f70fc61f5c04586a08057009448b8031122a12dc01581848063009448b84bf122900ae0118015004a245c2958153124624840088013002e0084013891107560ed419680070952243c34387ed0c3600e2013c32d00b60194184836906e2242448f890f1242086c10a93f0804b026c00a4023821a0052010c3cd0f7e244200bc017003f033400840179216001c0734015800e0242008c0110027001c02080908023001c0488011047a10f2008c011007e074c046823f00a610f482d843f021a00bc031806703e250d40308e03037e0524342862b2722082c2f88013004204347018685087e02dca0080d7060200540b68bd508b1005624d8053026a005412188c4802b001c7a78add1cb63f046c3401383c6009ca00830101f203b405094b302a235543828380802300fc0e9808d047e001c21f852b0a6e03640f8801120b2)) (q (ReplayFast.packedGroup 3 0xa005c0050002002c034800d0052003c23b400b80a20014000815f0066002c18280dd20d600ba003c023000e00ac0364013808a2ff2008c01700a2001400d8031002a2dfc3c2827f170a01c4514815f060a11f40278b7c800f00040298005004a010402580068003005c002803b003e00f402481f10042000401b8019002600740134001802e001401e802100024b540168d19006a34f40148010806b005c002803b004200f4016825a8023005c01f8005006a0044026402da5fe0002010cfc1000100760ee846100de00b2000d0ad00010046010801c8003001400b803b009200f401a8d2d17ee2fec00880011a4d) (q (ReplayFast.packedGroup 1 0xc0028051007e00046be8c15000e002402384fa800f000400280031afa00a43948d3c8007008c021800500a2004400380470062008c009800b04fe) (ReplayFast.packedGroup 0 0x403d80028003000407340038072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31948 : (runProg 6 (evenMask 217) (s31948,get4 s31948 0) p31948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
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
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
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
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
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
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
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
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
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
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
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
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h24 h34 h36 h38 h44 h70 h72 h74 h85 h88 h98 h102 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u44 (R u34 (R u10 Z2132 10) 34) 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u162 := (R (R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38) u42 42)
  have u194 := (R u162 Z3632 162)
  have u195 := (R u162 Z3633 162)
  have u197 := (R u162 Z3635 162)
  have u199 := (R u162 Z3637 162)
  have u201 := (R u162 Z3639 162)
  have u202 := (R u201 Z3756 201)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u198 := (R u197 Z3854 197)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u192 := (R Z3888 u196 196)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u134 := (R Z3375 u198 198)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3417 u200 200)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3495 u202 202)
  have u149 := (R Z3517 u193 193)
  have u152 := (R Z3546 u196 196)
  have u158 := (R Z3601 u198 198)
  have u163 := (R Z3642 u193 193)
  have u165 := (R Z3661 u193 193)
  have u168 := (R Z3690 u196 196)
  have u169 := (R Z3697 u193 193)
  have u172 := (R Z3726 u196 196)
  have u174 := (R Z3745 u198 198)
  have u175 := (R Z3750 u193 193)
  have good : Claims4 f s31948 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3996 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z971 91),(R (R Z4902 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z6058 u70 70),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R (R Z2774 u38 38) u182 182),Z7369,(R (R Z2774 u38 38) u182 182),(R (R Z2774 u38 38) u182 182)⟩⟩,⟨⟨Z300,(R Z4406 u120 120),Z300,Z300⟩,⟨Z1194,(R Z5151 u36 36),Z1194,Z1194⟩,⟨(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),Z6682,(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172)⟩,⟨(R u57 Z2948 57),Z7702,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z668,Z4724,Z668,Z668⟩,⟨(R u91 Z1423 91),Z5458,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2435,(R Z6895 u70 70),Z2435,Z2435⟩,Z3192⟩,⟨⟨Z776,(R (R Z4810 u8 8) u72 72),Z776,Z776⟩,⟨Z1549,(R (R Z5755 u36 36) u42 42),Z1549,Z1549⟩,⟨(R Z2593 u98 98),(R Z7030 u70 70),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3303⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4030 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1019,Z4965,Z1019,Z1019⟩,⟨(R u37 Z1970 37),(R Z6092 u70 70),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2815,Z7403,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z450 65),(R Z4514 u36 36),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u152 152),(R Z5248 u36 36),(R (R u24 (R Z1224 u8 8) 24) u152 152),(R (R u24 (R Z1224 u8 8) 24) u152 152)⟩,⟨(R u101 Z2317 101),(R Z6725 u70 70),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7783,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u10 Z684 10),(R (R Z4749 u8 8) u72 72),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1489,(R Z5490 u120 120),Z1489,Z1489⟩,⟨Z2451,(R Z6931 u70 70),Z2451,Z2451⟩,Z3210⟩,⟨⟨Z819,(R (R Z4836 u8 8) u72 72),Z819,Z819⟩,⟨(R u91 Z1592 91),(R (R Z5811 u42 42) u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2645,Z7079,Z2645,Z2645⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4132,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u149 149),Z5077,(R (R u21 (R Z1067 u5 5) 21) u149 149),(R (R u21 (R Z1067 u5 5) 21) u149 149)⟩,⟨(R (R (R Z2062 u72 72) u103 103) u120 120),Z6294,(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z2062 u72 72) u103 103) u120 120)⟩,⟨Z2864,Z7464,Z2864,Z2864⟩⟩,⟨⟨(R u91 Z557 91),(R Z4578 u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1355,(R Z5375 u36 36),Z1355,Z1355⟩,⟨Z2368,Z6771,Z2368,Z2368⟩,⟨(R Z3099 u108 108),Z7806,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),(R (R Z4767 u8 8) u72 72),(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨Z1510,Z5587,Z1510,Z1510⟩,⟨(R Z2483 u108 108),(R Z6956 u70 70),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3260⟩,⟨⟨Z901,(R (R Z4857 u8 8) u72 72),Z901,Z901⟩,⟨Z1645,Z5854,Z1645,Z1645⟩,⟨Z2676,Z7143,Z2676,Z2676⟩,Z3783⟩⟩,⟨⟨⟨Z181,Z4266,Z181,Z181⟩,⟨(R u24 Z1110 24),Z5116,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u44 Z2175 44),Z6584,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2930 121),Z7513,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z621,Z4662,Z621,Z621⟩,⟨(R u91 Z1390 91),Z5405,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2403 u175 175),Z6870,(R Z2403 u175 175),(R Z2403 u175 175)⟩,⟨(R u121 Z3144 121),Z7838,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z755,(R (R Z4792 u8 8) u72 72),Z755,Z755⟩,⟨Z1532,(R (R Z5721 u42 42) u120 120),Z1532,Z1532⟩,⟨(R u34 Z2557 34),(R Z7007 u70 70),(R u34 Z2557 34),(R u34 Z2557 34)⟩,Z3277⟩,⟨⟨Z926,(R (R (R Z4874 u8 8) u42 42) u72 72),Z926,Z926⟩,⟨Z1799,Z6010,Z1799,Z1799⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7171,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4004 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z980 91),(R Z4912 u42 42),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u165 165),(R Z6070 u70 70),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u165 165),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u165 165)⟩,⟨Z2784,Z7375,Z2784,Z2784⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u135 135),(R Z4436 u42 42),(R (R (R Z324 u5 5) u8 8) u135 135),(R (R (R Z324 u5 5) u8 8) u135 135)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z5158 u42 42),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2276,Z6698,Z2276,Z2276⟩,⟨(R u57 Z2955 57),Z7710,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u10 Z672 10),(R (R Z4735 u8 8) u72 72),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1427 91),(R Z5466 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2439,(R Z6899 u70 70),Z2439,Z2439⟩,Z3196⟩,⟨⟨(R (R Z798 u8 8) u144 144),(R (R Z4815 u8 8) u72 72),(R (R Z798 u8 8) u144 144),(R (R Z798 u8 8) u144 144)⟩,⟨(R u27 Z1554 27),(R (R Z5770 u36 36) u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2616,(R Z7034 u70 70),Z2616,Z2616⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4038 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1031,(R (R Z5012 u36 36) u42 42),Z1031,Z1031⟩,⟨(R u37 Z1974 37),(R Z6100 u70 70),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2831 u183 183),Z7438,(R Z2831 u183 183),(R Z2831 u183 183)⟩⟩,⟨⟨(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),Z4532,(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5318 u42 42),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2329,(R Z6729 u70 70),Z2329,Z2329⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7787,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u10 Z688 10),(R (R Z4753 u8 8) u72 72),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R Z1498 u85 85),(R Z5504 u120 120),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2455,(R Z6938 u70 70),Z2455,Z2455⟩,Z3234⟩,⟨⟨Z826,(R (R Z4842 u8 8) u72 72),Z826,Z826⟩,⟨Z1606,(R Z5816 u42 42),Z1606,Z1606⟩,⟨Z2649,Z7089,Z2649,Z2649⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4146,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R u21 Z1097 21) 24),Z5089,(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,⟨(R u121 Z2102 121),Z6346,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u24 Z2868 24),Z7474,(R u24 Z2868 24),(R u24 Z2868 24)⟩⟩,⟨⟨(R u10 Z576 10),(R (R Z4606 u42 42) u120 120),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u27 Z1377 27),(R Z5379 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2377 u102 102),Z6798,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R Z3103 u108 108),Z7810,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z732,(R (R (R Z4775 u8 8) u42 42) u72 72),Z732,Z732⟩,⟨Z1514,Z5606,Z1514,Z1514⟩,⟨(R Z2487 u108 108),(R Z6984 u70 70),(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3265⟩,⟨⟨(R (R Z908 u2 2) u146 146),(R (R (R Z4862 u8 8) u36 36) u72 72),(R (R Z908 u2 2) u146 146),(R (R Z908 u2 2) u146 146)⟩,⟨(R Z1654 u88 88),(R Z5870 u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2683,Z7149,Z2683,Z2683⟩,Z3828⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4304,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1139,Z5125,Z1139,Z1139⟩,⟨Z2209,Z6610,Z2209,Z2209⟩,⟨(R u121 Z2934 121),Z7534,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z640 u5 5) u141 141),(R Z4680 u120 120),(R (R Z640 u5 5) u141 141),(R (R Z640 u5 5) u141 141)⟩,⟨Z1394,(R Z5427 u120 120),Z1394,Z1394⟩,⟨Z2411,Z6875,Z2411,Z2411⟩,⟨Z3158,Z7845,Z3158,Z3158⟩⟩,⟨⟨Z760,(R (R Z4796 u8 8) u72 72),Z760,Z760⟩,⟨Z1537,(R Z5734 u120 120),Z1537,Z1537⟩,⟨Z2563,(R Z7012 u70 70),Z2563,Z2563⟩,Z3281⟩,⟨⟨Z930,(R (R Z4882 u8 8) u72 72),Z930,Z930⟩,⟨(R Z1813 u103 103),Z6026,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7302,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4012 u8 8) u36 36) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z995 24),(R Z4956 u36 36),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u101 Z1902 101),(R Z6080 u70 70),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7387,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4456 u120 120),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u24 Z1206 24),(R Z5179 u120 120),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u37 Z2285 37),Z6708,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2976 121),Z7721,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u10 Z676 10),(R (R Z4740 u8 8) u72 72),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1446,(R Z5470 u36 36),Z1446,Z1446⟩,⟨Z2443,(R Z6921 u70 70),Z2443,Z2443⟩,Z3201⟩,⟨⟨Z804,(R (R Z4821 u8 8) u72 72),Z804,Z804⟩,⟨(R u27 Z1571 27),(R (R Z5779 u36 36) u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2626,Z7054,Z2626,Z2626⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4048 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1038 u88 88),(R (R Z5025 u42 42) u120 120),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),Z6162,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168)⟩,⟨(R (R Z2853 u103 103) u120 120),Z7453,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨(R u27 Z524 27),Z4542,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5342 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2353 u38 38) u174 174),Z6740,(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,⟨Z3052,Z7791,Z3052,Z3052⟩⟩,⟨⟨Z700,(R (R Z4757 u8 8) u72 72),Z700,Z700⟩,⟨Z1502,(R Z5544 u36 36),Z1502,Z1502⟩,⟨Z2469,(R Z6943 u70 70),Z2469,Z2469⟩,Z3246⟩,⟨⟨Z830,(R (R (R Z4849 u8 8) u36 36) u72 72),Z830,Z830⟩,⟨Z1622,(R Z5832 u120 120),Z1622,Z1622⟩,⟨Z2656,Z7122,Z2656,Z2656⟩,Z3596⟩⟩,⟨⟨⟨Z139,(R Z4176 u120 120),Z139,Z139⟩,⟨(R u21 Z1101 21),Z5097,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6386,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u24 Z2875 24),Z7478,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z596,(R Z4616 u42 42),Z596,Z596⟩,⟨(R u91 Z1381 91),(R (R Z5386 u42 42) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2382,Z6805,Z2382,Z2382⟩,⟨(R u57 Z3118 57),Z7815,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z742,(R (R Z4781 u8 8) u72 72),Z742,Z742⟩,⟨Z1518,(R Z5670 u36 36),Z1518,Z1518⟩,⟨(R u121 Z2519 121),(R Z6989 u70 70),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3269⟩,⟨⟨Z914,(R (R (R Z4866 u8 8) u36 36) u72 72),Z914,Z914⟩,⟨(R Z1658 u88 88),(R Z5955 u70 70),(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2693,Z7160,Z2693,Z2693⟩,Z3841⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z4330 u36 36),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u88 88),(R Z5134 u120 120),(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨(R Z2219 u108 108),Z6618,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2940 121),Z7554,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z648,(R Z4696 u120 120),Z648,Z648⟩,⟨(R u27 Z1398 27),(R Z5434 u42 42),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2418,Z6882,Z2418,Z2418⟩,⟨Z3178,Z7850,Z3178,Z3178⟩⟩,⟨⟨Z766,(R (R Z4802 u8 8) u72 72),Z766,Z766⟩,⟨Z1541,(R Z5739 u120 120),Z1541,Z1541⟩,⟨Z2578,(R Z7022 u70 70),Z2578,Z2578⟩,(R Z3289 u192 192)⟩,⟨⟨Z934,(R (R Z4888 u8 8) u72 72),Z934,Z934⟩,⟨Z1851,(R Z6032 u70 70),Z1851,Z1851⟩,⟨(R u101 Z2738 101),Z7312,(R u101 Z2738 101),(R u101 Z2738 101)⟩,(R (R Z3976 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4022 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1005,Z4960,Z1005,Z1005⟩,⟨(R u37 Z1960 37),(R Z6086 u70 70),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R (R Z2805 u102 102) u120 120),Z7391,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4472,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u24 Z1214 24),Z5190,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u101 Z2310 101),(R Z6717 u70 70),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2980 121),Z7772,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z680,(R (R Z4745 u8 8) u72 72),Z680,Z680⟩,⟨Z1470,(R (R Z5477 u42 42) u120 120),Z1470,Z1470⟩,⟨(R u44 Z2447 44),(R Z6927 u70 70),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3206⟩,⟨⟨Z810,(R (R Z4827 u8 8) u72 72),Z810,Z810⟩,⟨(R u91 Z1585 91),(R Z5789 u42 42),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2639,Z7068,Z2639,Z2639⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4108 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1060 21),Z5040,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R (R (R Z2058 u102 102) u103 103) u120 120),Z6262,(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120)⟩,⟨(R Z2858 u103 103),Z7458,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u91 Z548 91),Z4550,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1344,(R Z5359 u120 120),Z1344,Z1344⟩,⟨Z2358,Z6745,Z2358,Z2358⟩,⟨Z3074,Z7796,Z3074,Z3074⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),(R (R Z4762 u8 8) u72 72),(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨Z1506,(R Z5557 u42 42),Z1506,Z1506⟩,⟨Z2476,(R Z6951 u70 70),Z2476,Z2476⟩,Z3253⟩,⟨⟨(R u65 Z866 65),(R (R Z4853 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1635,(R Z5849 u120 120),Z1635,Z1635⟩,⟨Z2665,Z7127,Z2665,Z2665⟩,Z3718⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u36 36) u132 132),Z4184,(R (R (R Z165 u2 2) u36 36) u132 132),(R (R (R Z165 u2 2) u36 36) u132 132)⟩,⟨(R u24 Z1106 24),Z5104,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R (R Z2168 u74 74) u98 98),Z6526,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u24 Z2879 24),Z7484,(R u24 Z2879 24),(R u24 Z2879 24)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z4636 u120 120),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1385 91),(R Z5399 u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2392,Z6860,Z2392,Z2392⟩,⟨(R u121 Z3137 121),Z7834,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z751,(R (R Z4785 u8 8) u72 72),Z751,Z751⟩,⟨Z1527,(R Z5710 u36 36),Z1527,Z1527⟩,⟨Z2537,(R Z7003 u70 70),Z2537,Z2537⟩,Z3273⟩,⟨⟨Z921,(R (R (R Z4870 u8 8) u42 42) u72 72),Z921,Z921⟩,⟨Z1765,Z5994,Z1765,Z1765⟩,⟨(R Z2698 u120 120),Z7166,(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3861⟩⟩,⟨⟨⟨(R (R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38) u134 134),(R Z4356 u120 120),(R (R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38) u134 134),(R (R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38) u134 134)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z5141,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u44 Z2229 44),Z6626,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2944 121),Z7565,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z656,(R Z4712 u120 120),Z656,Z656⟩,⟨(R u27 Z1403 27),(R Z5450 u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2430 u103 103),(R Z6887 u70 70),(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3182⟩,⟨⟨Z772,(R (R Z4806 u8 8) u72 72),Z772,Z772⟩,⟨Z1545,Z5750,Z1545,Z1545⟩,⟨(R Z2588 u98 98),(R Z7026 u70 70),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3296⟩,⟨⟨(R u27 Z954 27),(R (R (R Z4898 u8 8) u72 72) u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z6042 u70 70),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2764,Z7362,Z2764,Z2764⟩,(R (R Z3986 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3998 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z973 91),(R (R Z4903 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1879 37),(R Z6066 u70 70),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2776 u38 38) u182 182),Z7371,(R (R Z2776 u38 38) u182 182),(R (R Z2776 u38 38) u182 182)⟩⟩,⟨⟨(R (R (R Z321 u5 5) u8 8) u135 135),Z4422,(R (R (R Z321 u5 5) u8 8) u135 135),(R (R (R Z321 u5 5) u8 8) u135 135)⟩,⟨(R (R Z1195 u85 85) u88 88),(R (R Z5153 u36 36) u120 120),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),Z6688,(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172)⟩,⟨(R u57 Z2950 57),Z7706,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z669,Z4726,Z669,Z669⟩,⟨(R u91 Z1424 91),(R Z5460 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2436 44),(R Z6896 u70 70),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3193⟩,⟨⟨Z777,(R (R Z4811 u8 8) u72 72),Z777,Z777⟩,⟨Z1550,(R (R (R Z5757 u36 36) u42 42) u120 120),Z1550,Z1550⟩,⟨Z2594,(R Z7031 u70 70),Z2594,Z2594⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4032 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1025,(R Z4969 u36 36),Z1025,Z1025⟩,⟨(R u37 Z1971 37),(R Z6094 u70 70),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2817,Z7405,Z2817,Z2817⟩⟩,⟨⟨(R Z455 u74 74),(R Z4518 u42 42),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u152 152),(R (R Z5273 u36 36) u120 120),(R (R u24 (R Z1225 u8 8) 24) u152 152),(R (R u24 (R Z1225 u8 8) 24) u152 152)⟩,⟨(R u101 Z2320 101),(R Z6726 u70 70),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7784,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z685,(R (R Z4750 u8 8) u72 72),Z685,Z685⟩,⟨(R Z1494 u85 85),Z5496,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u44 Z2452 44),(R Z6932 u70 70),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3211⟩,⟨⟨Z822,(R (R Z4838 u8 8) u72 72),Z822,Z822⟩,⟨(R u91 Z1596 91),(R (R Z5812 u42 42) u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2646,Z7080,Z2646,Z2646⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4138,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u149 149),Z5082,(R (R u21 (R Z1068 u5 5) 21) u149 149),(R (R u21 (R Z1068 u5 5) 21) u149 149)⟩,⟨(R (R (R Z2086 u33 33) u42 42) u169 169),Z6316,(R (R (R Z2086 u33 33) u42 42) u169 169),(R (R (R Z2086 u33 33) u42 42) u169 169)⟩,⟨Z2865,Z7465,Z2865,Z2865⟩⟩,⟨⟨(R u91 Z558 91),(R Z4588 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1356 u74 74),(R Z5376 u36 36),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2371,Z6774,Z2371,Z2371⟩,⟨Z3100,Z7807,Z3100,Z3100⟩⟩,⟨⟨Z724,(R (R Z4768 u8 8) u72 72),Z724,Z724⟩,⟨Z1511,(R Z5588 u36 36),Z1511,Z1511⟩,⟨(R Z2484 u108 108),(R Z6957 u70 70),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3262⟩,⟨⟨(R (R Z904 u2 2) u146 146),(R (R Z4858 u8 8) u72 72),(R (R Z904 u2 2) u146 146),(R (R Z904 u2 2) u146 146)⟩,⟨Z1648,(R Z5857 u120 120),Z1648,Z1648⟩,⟨Z2677,Z7144,Z2677,Z2677⟩,Z3786⟩⟩,⟨⟨⟨Z182,Z4292,Z182,Z182⟩,⟨(R u24 Z1111 24),(R Z5117 u36 36),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u44 Z2179 44),Z6588,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2931 121),Z7519,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z630,Z4668,Z630,Z630⟩,⟨(R u91 Z1391 91),(R Z5408 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2404 u175 175),Z6871,(R Z2404 u175 175),(R Z2404 u175 175)⟩,⟨(R u121 Z3149 121),Z7839,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z757,(R (R Z4793 u8 8) u72 72),Z757,Z757⟩,⟨Z1533,(R Z5722 u42 42),Z1533,Z1533⟩,⟨(R u34 Z2558 34),(R Z7008 u70 70),(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3278⟩,⟨⟨Z927,(R (R (R Z4875 u8 8) u42 42) u72 72),Z927,Z927⟩,⟨Z1801,Z6014,Z1801,Z1801⟩,⟨(R u37 Z2712 37),Z7296,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4006 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z982 91),Z4922,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1898 101),(R Z6071 u70 70),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2786,Z7376,Z2786,Z2786⟩⟩,⟨⟨(R (R Z326 u5 5) u135 135),Z4448,(R (R Z326 u5 5) u135 135),(R (R Z326 u5 5) u135 135)⟩,⟨(R Z1199 u88 88),(R Z5174 u120 120),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u37 Z2278 37),Z6700,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2973 121),Z7711,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z673,(R (R Z4736 u8 8) u72 72),Z673,Z673⟩,⟨(R u91 Z1428 91),(R Z5467 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2440 44),(R Z6900 u70 70),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3198⟩,⟨⟨(R (R Z799 u8 8) u144 144),(R (R (R Z4816 u8 8) u36 36) u72 72),(R (R Z799 u8 8) u144 144),(R (R Z799 u8 8) u144 144)⟩,⟨(R u27 Z1560 27),(R Z5772 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2619,(R Z7035 u70 70),Z2619,Z2619⟩,Z3313⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u74 74) u98 98),(R (R Z4040 u8 8) u72 72),(R (R (R Z87 u70 70) u74 74) u98 98),(R (R (R Z87 u70 70) u74 74) u98 98)⟩,⟨Z1035,(R Z5021 u42 42),Z1035,Z1035⟩,⟨Z2011,Z6110,Z2011,Z2011⟩,⟨Z2845,Z7439,Z2845,Z2845⟩⟩,⟨⟨(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),Z4536,(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5323 u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2345,(R Z6730 u70 70),Z2345,Z2345⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7788,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u10 Z689 10),(R (R Z4754 u8 8) u72 72),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R Z1499 u85 85),(R Z5505 u120 120),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2463,(R Z6940 u70 70),Z2463,Z2463⟩,Z3239⟩,⟨⟨(R Z827 u72 72),(R (R (R Z4845 u8 8) u72 72) u120 120),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u24 Z1614 24),(R Z5819 u120 120),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2651,Z7092,Z2651,Z2651⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4154 u42 42),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 (R u21 Z1098 21) 24),Z5090,(R u24 (R u21 Z1098 21) 24),(R u24 (R u21 Z1098 21) 24)⟩,⟨(R u121 Z2106 121),Z6348,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u24 Z2869 24),Z7475,(R u24 Z2869 24),(R u24 Z2869 24)⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R (R Z4608 u42 42) u120 120),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u91 Z1378 91),(R Z5380 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2379 u102 102),Z6800,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3105,Z7811,Z3105,Z3105⟩⟩,⟨⟨Z733,(R (R Z4776 u8 8) u72 72),Z733,Z733⟩,⟨Z1515,(R (R Z5608 u36 36) u42 42),Z1515,Z1515⟩,⟨(R u57 Z2490 57),(R Z6986 u70 70),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3266⟩,⟨⟨(R (R Z909 u2 2) u146 146),(R (R (R Z4863 u8 8) u36 36) u72 72),(R (R Z909 u2 2) u146 146),(R (R Z909 u2 2) u146 146)⟩,⟨Z1655,(R Z5871 u120 120),Z1655,Z1655⟩,⟨Z2687,Z7150,Z2687,Z2687⟩,Z3829⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4312,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R (R Z1142 u70 70) u85 85) u88 88),Z5127,(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,⟨Z2211,Z6612,Z2211,Z2211⟩,⟨(R u121 Z2935 121),Z7540,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z643 u5 5) u141 141),Z4684,(R (R Z643 u5 5) u141 141),(R (R Z643 u5 5) u141 141)⟩,⟨(R u27 Z1395 27),Z5431,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2412,Z6877,Z2412,Z2412⟩,⟨Z3172,Z7846,Z3172,Z3172⟩⟩,⟨⟨Z761,(R (R Z4799 u8 8) u72 72),Z761,Z761⟩,⟨Z1538,Z5735,Z1538,Z1538⟩,⟨Z2568,(R Z7013 u70 70),Z2568,Z2568⟩,Z3282⟩,⟨⟨Z931,(R (R (R Z4885 u8 8) u72 72) u120 120),Z931,Z931⟩,⟨(R Z1814 u103 103),(R Z6029 u70 70),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u101 Z2729 101),Z7304,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4014 u8 8) u42 42) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1000 24),(R Z4957 u42 42),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u101 Z1903 101),(R Z6082 u70 70),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R Z2802 u102 102) u120 120),Z7388,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R Z352 u103 103),Z4460,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u24 Z1208 24),Z5180,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u37 Z2291 37),(R Z6713 u70 70),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2977 121),Z7724,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u10 Z677 10),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1447,(R Z5473 u42 42),Z1447,Z1447⟩,⟨Z2444,(R Z6923 u70 70),Z2444,Z2444⟩,Z3202⟩,⟨⟨Z806,(R (R (R Z4822 u8 8) u72 72) u120 120),Z806,Z806⟩,⟨(R u27 Z1572 27),(R Z5780 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2627,Z7060,Z2627,Z2627⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4080,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1040 u88 88),(R Z5026 u42 42),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),Z6166,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168)⟩,⟨(R (R Z2855 u103 103) u120 120),Z7455,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u91 Z541 91),Z4544,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1307,(R Z5348 u120 120),Z1307,Z1307⟩,⟨(R (R (R Z2354 u38 38) u42 42) u174 174),Z6742,(R (R (R Z2354 u38 38) u42 42) u174 174),(R (R (R Z2354 u38 38) u42 42) u174 174)⟩,⟨(R u44 Z3066 44),Z7793,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z701,(R (R (R Z4758 u8 8) u36 36) u72 72),Z701,Z701⟩,⟨Z1503,(R (R Z5547 u36 36) u120 120),Z1503,Z1503⟩,⟨Z2470,(R Z6944 u70 70),Z2470,Z2470⟩,Z3247⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R (R Z4850 u8 8) u42 42) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u24 Z1623 24),(R Z5834 u120 120),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2658,Z7123,Z2658,Z2658⟩,Z3614⟩⟩,⟨⟨⟨Z141,Z4178,Z141,Z141⟩,⟨(R u21 Z1102 21),(R Z5098 u120 120),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z6394,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨Z2876,Z7480,Z2876,Z2876⟩⟩,⟨⟨Z608,(R Z4618 u42 42),Z608,Z608⟩,⟨(R u91 Z1382 91),(R Z5387 u42 42),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2388,Z6833,Z2388,Z2388⟩,⟨(R u57 Z3124 57),Z7816,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z744,(R (R Z4782 u8 8) u72 72),Z744,Z744⟩,⟨Z1519,(R Z5673 u42 42),Z1519,Z1519⟩,⟨(R u121 Z2525 121),(R Z6990 u70 70),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3270⟩,⟨⟨Z916,(R (R (R Z4867 u8 8) u36 36) u72 72),Z916,Z916⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5956 u70 70),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2694 u120 120),Z7161,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3858⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4342,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R Z1147 u70 70) u88 88),Z5136,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R Z2220 u108 108),Z6620,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2941 121),Z7556,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z650,Z4700,Z650,Z650⟩,⟨(R u27 Z1399 27),Z5441,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2421,Z6883,Z2421,Z2421⟩,Z3179⟩,⟨⟨Z768,(R (R (R Z4803 u8 8) u36 36) u72 72),Z768,Z768⟩,⟨Z1542,Z5744,Z1542,Z1542⟩,⟨Z2580,(R Z7023 u70 70),Z2580,Z2580⟩,Z3291⟩,⟨⟨Z935,(R (R (R Z4890 u8 8) u72 72) u120 120),Z935,Z935⟩,⟨Z1854,(R Z6038 u70 70),Z1854,Z1854⟩,⟨(R u101 Z2740 101),Z7314,(R u101 Z2740 101),(R u101 Z2740 101)⟩,(R (R Z3978 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4024 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1008 24),(R Z4962 u120 120),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u37 Z1961 37),(R Z6087 u70 70),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2806,Z7392,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z417 1),(R Z4498 u120 120),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u24 Z1216 24),Z5191,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u101 Z2311 101),(R Z6720 u70 70),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2981 121),Z7773,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z681,(R (R Z4746 u8 8) u72 72),Z681,Z681⟩,⟨Z1476,(R Z5478 u42 42),Z1476,Z1476⟩,⟨(R u44 Z2448 44),(R Z6928 u70 70),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3207⟩,⟨⟨Z813,(R (R (R Z4828 u8 8) u36 36) u72 72),Z813,Z813⟩,⟨(R u91 Z1586 91),(R Z5790 u42 42),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2641,Z7071,Z2641,Z2641⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4126,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u149 149),(R Z5051 u120 120),(R (R u21 (R Z1063 u5 5) 21) u149 149),(R (R u21 (R Z1063 u5 5) 21) u149 149)⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z6270,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨Z2860,Z7460,Z2860,Z2860⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4554 u36 36) u42 42),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1348,(R Z5363 u36 36),Z1348,Z1348⟩,⟨Z2359,Z6746,Z2359,Z2359⟩,⟨Z3089,Z7803,Z3089,Z3089⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),(R (R (R Z4764 u8 8) u72 72) u120 120),(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨Z1507,(R Z5558 u42 42),Z1507,Z1507⟩,⟨Z2477,(R Z6953 u70 70),Z2477,Z2477⟩,Z3257⟩,⟨⟨(R Z878 u85 85),(R (R Z4854 u8 8) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1636,Z5850,Z1636,Z1636⟩,⟨(R (R Z2670 u36 36) u180 180),Z7139,(R (R Z2670 u36 36) u180 180),(R (R Z2670 u36 36) u180 180)⟩,Z3763⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),Z4198,(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u24 Z1107 24),(R Z5106 u42 42),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z6570,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨Z2880,Z7485,Z2880,Z2880⟩⟩,⟨⟨(R Z616 u108 108),Z4648,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1387 91),Z5400,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2398,Z6861,Z2398,Z2398⟩,⟨(R u121 Z3138 121),Z7835,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z752,(R (R Z4788 u8 8) u72 72),Z752,Z752⟩,⟨Z1528,(R (R Z5713 u36 36) u120 120),Z1528,Z1528⟩,⟨Z2541,(R Z7004 u70 70),Z2541,Z2541⟩,Z3274⟩,⟨⟨Z922,(R (R (R Z4871 u8 8) u42 42) u72 72),Z922,Z922⟩,⟨(R (R (R Z1786 u33 33) u36 36) u163 163),Z5998,(R (R (R Z1786 u33 33) u36 36) u163 163),(R (R (R Z1786 u33 33) u36 36) u163 163)⟩,⟨(R Z2699 u120 120),Z7167,(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3862⟩⟩,⟨⟨⟨(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38) u134 134),Z4364,(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38) u134 134),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38) u134 134)⟩,⟨(R u24 Z1158 24),(R Z5144 u120 120),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u44 Z2230 44),Z6658,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2945 121),Z7697,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z657,(R Z4716 u120 120),Z657,Z657⟩,⟨(R u27 Z1404 27),Z5452,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2432 u103 103),(R Z6890 u70 70),(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3184⟩,⟨⟨Z773,(R (R Z4807 u8 8) u72 72),Z773,Z773⟩,⟨Z1546,Z5751,Z1546,Z1546⟩,⟨(R Z2590 u98 98),(R Z7027 u70 70),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3297⟩,⟨⟨(R u91 Z964 91),(R (R (R Z4899 u8 8) u72 72) u120 120),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1867 u98 98),(R Z6043 u70 70),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2766,Z7365,Z2766,Z2766⟩,(R (R Z3988 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4000 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z977 91),Z4906,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1880 37),(R Z6068 u70 70),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2777 u38 38) u182 182),Z7372,(R (R Z2777 u38 38) u182 182),(R (R Z2777 u38 38) u182 182)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u135 135),Z4424,(R (R (R Z322 u5 5) u8 8) u135 135),(R (R (R Z322 u5 5) u8 8) u135 135)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z5154 u36 36),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),Z6690,(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172)⟩,⟨(R u57 Z2951 57),Z7707,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z670,Z4730,Z670,Z670⟩,⟨(R u91 Z1425 91),Z5462,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2437,(R Z6897 u70 70),Z2437,Z2437⟩,Z3194⟩,⟨⟨Z780,(R (R Z4812 u8 8) u72 72),Z780,Z780⟩,⟨Z1551,(R (R Z5758 u36 36) u42 42),Z1551,Z1551⟩,⟨Z2600,(R Z7032 u70 70),Z2600,Z2600⟩,Z3309⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4034 u8 8) u72 72) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1029,Z4988,Z1029,Z1029⟩,⟨(R u37 Z1972 37),(R Z6096 u70 70),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2829 u183 183),Z7406,(R Z2829 u183 183),(R Z2829 u183 183)⟩⟩,⟨⟨(R u10 Z471 10),Z4524,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5282 u42 42),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2322 101),(R Z6727 u70 70),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7785,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z686,(R (R Z4751 u8 8) u72 72),Z686,Z686⟩,⟨(R Z1495 u85 85),Z5497,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u44 Z2453 44),(R Z6935 u70 70),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3219⟩,⟨⟨(R Z824 u72 72),(R (R (R Z4839 u8 8) u36 36) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1597 91),(R (R Z5813 u42 42) u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2647,Z7081,Z2647,Z2647⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4142,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1095,(R Z5084 u120 120),Z1095,Z1095⟩,⟨(R u121 Z2093 121),Z6318,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u24 Z2866 24),Z7466,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z560,(R Z4592 u42 42),Z560,Z560⟩,⟨(R Z1357 u74 74),(R Z5377 u36 36),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2374,Z6778,Z2374,Z2374⟩,⟨(R Z3101 u108 108),Z7808,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z726,(R (R Z4769 u8 8) u72 72),Z726,Z726⟩,⟨Z1512,Z5596,Z1512,Z1512⟩,⟨Z2485,(R Z6958 u70 70),Z2485,Z2485⟩,Z3263⟩,⟨⟨(R (R Z906 u2 2) u146 146),(R (R (R (R Z4859 u8 8) u36 36) u42 42) u72 72),(R (R Z906 u2 2) u146 146),(R (R Z906 u2 2) u146 146)⟩,⟨Z1651,(R Z5863 u120 120),Z1651,Z1651⟩,⟨Z2681,Z7146,Z2681,Z2681⟩,Z3787⟩⟩,⟨⟨⟨Z183,Z4296,Z183,Z183⟩,⟨Z1114,(R Z5118 u42 42),Z1114,Z1114⟩,⟨Z2196,Z6598,Z2196,Z2196⟩,⟨(R u121 Z2932 121),Z7531,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z634,Z4672,Z634,Z634⟩,⟨(R u91 Z1392 91),Z5409,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2406 u175 175),Z6872,(R Z2406 u175 175),(R Z2406 u175 175)⟩,⟨(R u121 Z3150 121),Z7842,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z758,(R (R Z4794 u8 8) u72 72),Z758,Z758⟩,⟨Z1534,(R Z5723 u42 42),Z1534,Z1534⟩,⟨(R u34 Z2560 34),(R Z7010 u70 70),(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3279⟩,⟨⟨Z928,(R (R Z4876 u8 8) u72 72),Z928,Z928⟩,⟨Z1811,Z6016,Z1811,Z1811⟩,⟨(R u37 Z2714 37),Z7299,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4008 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z985,Z4945,Z985,Z985⟩,⟨(R u101 Z1899 101),(R Z6072 u70 70),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2788,Z7383,Z2788,Z2788⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4452,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u24 Z1202 24),Z5175,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u37 Z2281 37),Z6702,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2974 121),Z7718,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z674,(R (R Z4737 u8 8) u72 72),Z674,Z674⟩,⟨(R u91 Z1429 91),(R Z5468 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 Z2441 44),(R Z6917 u70 70),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3199⟩,⟨⟨(R Z800 u144 144),(R (R (R Z4817 u8 8) u42 42) u72 72),(R Z800 u144 144),(R Z800 u144 144)⟩,⟨(R u27 Z1565 27),(R (R Z5775 u36 36) u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2621,(R Z7036 u70 70),Z2621,Z2621⟩,(R Z3314 u120 120)⟩⟩,⟨⟨⟨Z88,(R (R Z4042 u8 8) u72 72),Z88,Z88⟩,⟨(R Z1036 u88 88),(R Z5022 u42 42),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2019,Z6138,Z2019,Z2019⟩,⟨Z2847,Z7440,Z2847,Z2847⟩⟩,⟨⟨(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R Z4538 u120 120),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5330 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R (R Z2350 u38 38) u42 42) u174 174),Z6732,(R (R (R Z2350 u38 38) u42 42) u174 174),(R (R (R Z2350 u38 38) u42 42) u174 174)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7789,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u10 Z690 10),(R (R Z4755 u8 8) u72 72),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1500,(R Z5532 u36 36),Z1500,Z1500⟩,⟨Z2464,(R Z6941 u70 70),Z2464,Z2464⟩,Z3240⟩,⟨⟨(R Z828 u72 72),(R (R Z4846 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u24 Z1620 24),(R Z5828 u120 120),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨Z2652,Z7094,Z2652,Z2652⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4156 u42 42),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 (R u21 Z1099 21) 24),Z5091,(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,⟨(R u121 Z2109 121),Z6366,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u24 Z2872 24),Z7476,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R Z4610 u42 42),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u91 Z1379 91),(R Z5382 u42 42),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2380 u102 102),Z6801,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u57 Z3106 57),Z7813,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z735,(R (R Z4777 u8 8) u72 72),Z735,Z735⟩,⟨Z1516,(R Z5615 u36 36),Z1516,Z1516⟩,⟨(R u57 Z2499 57),(R Z6987 u70 70),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3267⟩,⟨⟨Z910,(R (R (R (R Z4864 u8 8) u36 36) u72 72) u120 120),Z910,Z910⟩,⟨(R Z1656 u88 88),(R Z5953 u70 70),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2688,Z7158,Z2688,Z2688⟩,Z3830⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4322,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R Z1143 u85 85) u88 88),(R Z5128 u36 36),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨Z2214,Z6614,Z2214,Z2214⟩,⟨(R u121 Z2937 121),Z7541,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z645,Z4688,Z645,Z645⟩,⟨(R u27 Z1396 27),Z5432,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2414,Z6879,Z2414,Z2414⟩,⟨Z3173,Z7847,Z3173,Z3173⟩⟩,⟨⟨Z764,(R (R Z4800 u8 8) u72 72),Z764,Z764⟩,⟨Z1539,Z5736,Z1539,Z1539⟩,⟨Z2571,(R Z7014 u70 70),Z2571,Z2571⟩,Z3283⟩,⟨⟨Z932,(R (R Z4886 u8 8) u72 72),Z932,Z932⟩,⟨(R Z1817 u103 103),(R Z6030 u70 70),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u101 Z2732 101),Z7309,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4016 u8 8) u42 42) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1001 24),Z4958,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R Z6084 u70 70),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R (R Z2803 u102 102) u120 120),Z7389,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z406,Z4468,Z406,Z406⟩,⟨(R u24 Z1210 24),(R Z5187 u120 120),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u101 Z2304 101),(R Z6715 u70 70),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2978 121),Z7770,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u10 Z678 10),(R (R (R Z4742 u8 8) u42 42) u72 72),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u21 Z1455 21),(R Z5474 u42 42),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2445,(R Z6924 u70 70),Z2445,Z2445⟩,Z3203⟩,⟨⟨Z807,(R (R Z4823 u8 8) u72 72),Z807,Z807⟩,⟨(R u91 Z1580 91),(R (R Z5783 u36 36) u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2630,Z7065,Z2630,Z2630⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4088 u42 42),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1041 u88 88),(R Z5038 u120 120),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u168 168),Z6168,(R (R (R Z2036 u8 8) u36 36) u168 168),(R (R (R Z2036 u8 8) u36 36) u168 168)⟩,⟨(R (R Z2856 u103 103) u120 120),Z7456,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨(R u91 Z544 91),Z4546,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u10 Z1324 10),(R Z5353 u36 36),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R (R (R Z2355 u38 38) u42 42) u174 174),Z6743,(R (R (R Z2355 u38 38) u42 42) u174 174),(R (R (R Z2355 u38 38) u42 42) u174 174)⟩,⟨(R u44 Z3069 44),Z7794,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z707,(R (R (R Z4759 u8 8) u42 42) u72 72),Z707,Z707⟩,⟨Z1504,(R Z5552 u42 42),Z1504,Z1504⟩,⟨Z2471,(R Z6945 u70 70),Z2471,Z2471⟩,Z3251⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z4851 u8 8) u72 72),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u24 Z1626 24),(R Z5847 u120 120),(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨Z2660,Z7125,Z2660,Z2660⟩,Z3619⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),Z4180,(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u21 Z1103 21),Z5099,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R (R Z2166 u74 74) u108 108),Z6398,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u24 Z2877 24),Z7482,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4632,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1383 91),Z5390,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2389,Z6850,Z2389,Z2389⟩,⟨(R u121 Z3132 121),Z7817,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z747,(R (R Z4783 u8 8) u72 72),Z747,Z747⟩,⟨Z1520,(R Z5677 u42 42),Z1520,Z1520⟩,⟨(R u121 Z2529 121),(R Z6991 u70 70),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3271⟩,⟨⟨Z918,(R (R (R Z4868 u8 8) u42 42) u72 72),Z918,Z918⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5966,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2695 u120 120),Z7162,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3859⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4344,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1148,(R Z5138 u36 36),Z1148,Z1148⟩,⟨(R Z2221 u108 108),Z6622,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2942 121),Z7560,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z651,Z4708,Z651,Z651⟩,⟨(R u27 Z1400 27),Z5443,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2427,(R Z6885 u70 70),Z2427,Z2427⟩,Z3180⟩,⟨⟨Z770,(R (R (R Z4804 u8 8) u42 42) u72 72),Z770,Z770⟩,⟨Z1543,(R Z5747 u120 120),Z1543,Z1543⟩,⟨Z2582,(R Z7024 u70 70),Z2582,Z2582⟩,Z3293⟩,⟨⟨Z936,(R (R Z4891 u8 8) u72 72),Z936,Z936⟩,⟨Z1863,(R Z6040 u70 70),Z1863,Z1863⟩,⟨(R Z2748 u85 85),Z7345,(R Z2748 u85 85),(R Z2748 u85 85)⟩,(R (R Z3980 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4026 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1013,Z4963,Z1013,Z1013⟩,⟨(R u37 Z1962 37),(R Z6088 u70 70),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2811,Z7394,Z2811,Z2811⟩⟩,⟨⟨(R u65 Z443 65),Z4506,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u24 Z1219 24),(R Z5199 u42 42),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u101 Z2313 101),(R Z6722 u70 70),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2982 121),Z7774,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u10 Z682 10),(R (R (R Z4747 u8 8) u72 72) u120 120),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1477,(R Z5479 u42 42),Z1477,Z1477⟩,⟨Z2449,(R Z6929 u70 70),Z2449,Z2449⟩,Z3208⟩,⟨⟨Z815,(R (R (R Z4829 u8 8) u42 42) u72 72),Z815,Z815⟩,⟨(R u91 Z1590 91),(R Z5793 u42 42),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2642,Z7074,Z2642,Z2642⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4128,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u149 149),Z5073,(R (R u21 (R Z1065 u5 5) 21) u149 149),(R (R u21 (R Z1065 u5 5) 21) u149 149)⟩,⟨(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),Z6272,(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120)⟩,⟨Z2861,Z7462,Z2861,Z2861⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4556 u36 36) u42 42),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1351,(R Z5369 u120 120),Z1351,Z1351⟩,⟨Z2361,Z6747,Z2361,Z2361⟩,⟨Z3093,Z7804,Z3093,Z3093⟩⟩,⟨⟨(R Z721 u70 70),(R (R Z4765 u8 8) u72 72),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1508,(R Z5568 u120 120),Z1508,Z1508⟩,⟨Z2481,(R Z6954 u70 70),Z2481,Z2481⟩,Z3258⟩,⟨⟨Z883,(R (R (R Z4855 u8 8) u72 72) u120 120),Z883,Z883⟩,⟨Z1642,Z5851,Z1642,Z1642⟩,⟨(R (R Z2673 u36 36) u180 180),Z7141,(R (R Z2673 u36 36) u180 180),(R (R Z2673 u36 36) u180 180)⟩,Z3776⟩⟩,⟨⟨⟨Z175,Z4210,Z175,Z175⟩,⟨(R u24 Z1108 24),(R Z5111 u120 120),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2170,Z6572,Z2170,Z2170⟩,⟨(R u57 Z2915 57),Z7486,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z4658 u120 120),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u91 Z1388 91),Z5403,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2401,Z6862,Z2401,Z2401⟩,⟨(R u121 Z3142 121),Z7836,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z753,(R (R (R Z4789 u8 8) u36 36) u72 72),Z753,Z753⟩,⟨Z1529,(R Z5718 u42 42),Z1529,Z1529⟩,⟨(R u34 Z2551 34),(R Z7005 u70 70),(R u34 Z2551 34),(R u34 Z2551 34)⟩,Z3275⟩,⟨⟨Z924,(R (R (R (R Z4872 u8 8) u42 42) u72 72) u120 120),Z924,Z924⟩,⟨(R (R (R Z1787 u33 33) u36 36) u163 163),Z6000,(R (R (R Z1787 u33 33) u36 36) u163 163),(R (R (R Z1787 u33 33) u36 36) u163 163)⟩,⟨Z2700,Z7168,Z2700,Z2700⟩,Z3873⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134),(R Z4382 u36 36),(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134),(R (R (R (R Z271 u5 5) u8 8) u38 38) u134 134)⟩,⟨(R u21 Z1164 21),Z5145,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u44 Z2233 44),Z6670,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z2946,Z7699,Z2946,Z2946⟩⟩,⟨⟨Z665,(R Z4720 u120 120),Z665,Z665⟩,⟨(R u91 Z1421 91),(R Z5454 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2433 u103 103),(R Z6892 u70 70),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3186⟩,⟨⟨Z774,(R (R Z4808 u8 8) u72 72),Z774,Z774⟩,⟨Z1547,(R (R Z5753 u36 36) u42 42),Z1547,Z1547⟩,⟨(R Z2591 u98 98),(R Z7028 u70 70),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3300⟩,⟨⟨(R u91 Z967 91),(R (R (R Z4900 u8 8) u72 72) u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z6044 u70 70),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2768,Z7366,Z2768,Z2768⟩,(R (R Z3990 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33) u129 129),(R (R Z4002 u8 8) u72 72),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33) u129 129),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33) u129 129)⟩,⟨(R u91 Z979 91),Z4910,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1885 37),(R Z6069 u70 70),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2779 u38 38) u182 182),Z7374,(R (R Z2779 u38 38) u182 182),(R (R Z2779 u38 38) u182 182)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u135 135),Z4428,(R (R (R Z323 u5 5) u8 8) u135 135),(R (R (R Z323 u5 5) u8 8) u135 135)⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z5155 u36 36),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),Z6696,(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172)⟩,⟨(R u57 Z2953 57),Z7709,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z671,(R (R Z4733 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1426 91),(R (R Z5464 u36 36) u42 42),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2438,(R Z6898 u70 70),Z2438,Z2438⟩,Z3195⟩,⟨⟨Z789,(R (R Z4813 u8 8) u72 72),Z789,Z789⟩,⟨Z1552,(R (R Z5764 u36 36) u120 120),Z1552,Z1552⟩,⟨Z2601,(R Z7033 u70 70),Z2601,Z2601⟩,(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4036 u8 8) u72 72) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1030,(R Z5003 u42 42),Z1030,Z1030⟩,⟨(R u37 Z1973 37),(R Z6098 u70 70),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2830 u183 183),Z7436,(R Z2830 u183 183),(R Z2830 u183 183)⟩⟩,⟨⟨(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),Z4526,(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5317 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2325,(R Z6728 u70 70),Z2325,Z2325⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7786,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z687,(R (R Z4752 u8 8) u72 72),Z687,Z687⟩,⟨Z1496,Z5498,Z1496,Z1496⟩,⟨(R u44 Z2454 44),(R Z6937 u70 70),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3233⟩,⟨⟨(R Z825 u72 72),(R (R (R Z4840 u8 8) u42 42) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1598 91),(R Z5815 u42 42),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2648,Z7086,Z2648,Z2648⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4144,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 (R u21 Z1096 21) 24),Z5085,(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,⟨(R u121 Z2096 121),Z6338,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2867,Z7467,Z2867,Z2867⟩⟩,⟨⟨Z565,(R Z4596 u42 42),Z565,Z565⟩,⟨(R Z1358 u74 74),(R (R Z5378 u36 36) u120 120),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2376 u102 102),Z6790,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R Z3102 u108 108),Z7809,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z728,(R (R Z4773 u8 8) u72 72),Z728,Z728⟩,⟨Z1513,(R Z5599 u42 42),Z1513,Z1513⟩,⟨(R Z2486 u108 108),(R Z6983 u70 70),(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3264⟩,⟨⟨(R (R Z907 u2 2) u146 146),(R (R (R Z4861 u8 8) u36 36) u72 72),(R (R Z907 u2 2) u146 146),(R (R Z907 u2 2) u146 146)⟩,⟨(R Z1653 u88 88),(R Z5869 u120 120),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2682,Z7147,Z2682,Z2682⟩,Z3792⟩⟩,⟨⟨⟨Z187,(R Z4300 u120 120),Z187,Z187⟩,⟨Z1115,(R Z5123 u120 120),Z1115,Z1115⟩,⟨Z2207,Z6606,Z2207,Z2207⟩,⟨(R u121 Z2933 121),Z7533,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z639 u5 5) u141 141),Z4676,(R (R Z639 u5 5) u141 141),(R (R Z639 u5 5) u141 141)⟩,⟨(R u91 Z1393 91),(R Z5412 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2407 u175 175),Z6873,(R Z2407 u175 175),(R Z2407 u175 175)⟩,⟨Z3155,Z7843,Z3155,Z3155⟩⟩,⟨⟨Z759,(R (R (R Z4795 u8 8) u72 72) u120 120),Z759,Z759⟩,⟨Z1536,(R Z5724 u42 42),Z1536,Z1536⟩,⟨(R u34 Z2561 34),(R Z7011 u70 70),(R u34 Z2561 34),(R u34 Z2561 34)⟩,Z3280⟩,⟨⟨Z929,(R (R (R Z4879 u8 8) u72 72) u120 120),Z929,Z929⟩,⟨(R Z1812 u103 103),Z6022,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7301,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4010 u8 8) u36 36) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z989,Z4955,Z989,Z989⟩,⟨(R u101 Z1901 101),(R Z6078 u70 70),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2797,Z7386,Z2797,Z2797⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4454 u120 120),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u24 Z1205 24),Z5176,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u37 Z2284 37),Z6706,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2975 121),Z7719,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z675,(R (R Z4738 u8 8) u72 72),Z675,Z675⟩,⟨(R u91 Z1430 91),(R (R Z5469 u36 36) u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2442 44),(R Z6918 u70 70),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3200⟩,⟨⟨(R (R Z803 u8 8) u144 144),(R (R Z4819 u8 8) u72 72),(R (R Z803 u8 8) u144 144),(R (R Z803 u8 8) u144 144)⟩,⟨(R u27 Z1566 27),(R Z5776 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2623,Z7053,Z2623,Z2623⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4044 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1037 u88 88),(R Z5023 u42 42),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u168 168),Z6158,(R (R (R Z2032 u36 36) u38 38) u168 168),(R (R (R Z2032 u36 36) u38 38) u168 168)⟩,⟨Z2850,Z7442,Z2850,Z2850⟩⟩,⟨⟨(R u27 Z518 27),(R Z4540 u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5336 u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R (R Z2351 u38 38) u42 42) u174 174),Z6733,(R (R (R Z2351 u38 38) u42 42) u174 174),(R (R (R Z2351 u38 38) u42 42) u174 174)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7790,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z691,(R (R Z4756 u8 8) u72 72),Z691,Z691⟩,⟨Z1501,(R Z5538 u120 120),Z1501,Z1501⟩,⟨Z2465,(R Z6942 u70 70),Z2465,Z2465⟩,Z3245⟩,⟨⟨(R Z829 u72 72),(R (R Z4847 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u24 Z1621 24),Z5829,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2654,Z7119,Z2654,Z2654⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4174 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1100 21),Z5095,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2112,Z6378,Z2112,Z2112⟩,⟨(R u24 Z2874 24),Z7477,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4614 u42 42),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1380 91),(R Z5383 u42 42),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2381 u102 102),Z6804,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u57 Z3112 57),Z7814,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z739,(R (R (R Z4780 u8 8) u72 72) u120 120),Z739,Z739⟩,⟨Z1517,Z5661,Z1517,Z1517⟩,⟨(R u121 Z2516 121),(R Z6988 u70 70),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3268⟩,⟨⟨Z913,(R (R (R Z4865 u8 8) u36 36) u72 72),Z913,Z913⟩,⟨(R Z1657 u88 88),(R Z5954 u70 70),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2689,Z7159,Z2689,Z2689⟩,Z3835⟩⟩,⟨⟨⟨Z191,Z4324,Z191,Z191⟩,⟨(R (R (R Z1144 u70 70) u85 85) u88 88),Z5131,(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,⟨(R Z2217 u108 108),Z6616,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2939 121),Z7552,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z647,Z4692,Z647,Z647⟩,⟨(R u27 Z1397 27),(R Z5433 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2415,Z6880,Z2415,Z2415⟩,⟨Z3174,Z7848,Z3174,Z3174⟩⟩,⟨⟨Z765,(R (R Z4801 u8 8) u72 72),Z765,Z765⟩,⟨Z1540,Z5737,Z1540,Z1540⟩,⟨Z2574,(R Z7015 u70 70),Z2574,Z2574⟩,Z3284⟩,⟨⟨Z933,(R (R Z4887 u8 8) u72 72),Z933,Z933⟩,⟨Z1850,(R Z6031 u70 70),Z1850,Z1850⟩,⟨(R u101 Z2734 101),Z7311,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4020 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1002 24),Z4959,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u37 Z1959 37),(R Z6085 u70 70),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2804 u102 102),Z7390,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4470,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u24 Z1212 24),(R Z5188 u120 120),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u101 Z2307 101),(R Z6716 u70 70),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2979 121),Z7771,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z679,(R (R Z4744 u8 8) u72 72),Z679,Z679⟩,⟨(R u21 Z1461 21),(R Z5475 u42 42),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u44 Z2446 44),(R Z6926 u70 70),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3204⟩,⟨⟨Z809,(R (R Z4826 u8 8) u72 72),Z809,Z809⟩,⟨(R u91 Z1584 91),(R (R Z5785 u36 36) u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2632,Z7066,Z2632,Z2632⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4104,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 Z1051 21),Z5039,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),Z6238,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168)⟩,⟨(R (R Z2857 u103 103) u120 120),Z7457,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R u91 Z546 91),Z4548,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1329,(R Z5354 u42 42),Z1329,Z1329⟩,⟨Z2356,Z6744,Z2356,Z2356⟩,⟨(R u44 Z3072 44),Z7795,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z713,(R (R Z4761 u8 8) u72 72),Z713,Z713⟩,⟨Z1505,(R (R Z5555 u42 42) u120 120),Z1505,Z1505⟩,⟨Z2475,(R Z6950 u70 70),Z2475,Z2475⟩,Z3252⟩,⟨⟨(R u65 Z859 65),(R (R Z4852 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1629,(R Z5848 u120 120),Z1629,Z1629⟩,⟨Z2662,Z7126,Z2662,Z2662⟩,Z3620⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),Z4182,(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u21 Z1105 21),Z5100,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z6518,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u24 Z2878 24),Z7483,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4634 u120 120),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1384 91),Z5392,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2391,Z6858,Z2391,Z2391⟩,⟨(R u121 Z3136 121),Z7833,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z749,(R (R Z4784 u8 8) u72 72),Z749,Z749⟩,⟨(R Z1524 u158 158),(R (R Z5708 u36 36) u42 42),(R Z1524 u158 158),(R Z1524 u158 158)⟩,⟨(R u121 Z2532 121),(R Z7001 u70 70),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3272⟩,⟨⟨Z920,(R (R (R Z4869 u8 8) u42 42) u72 72),Z920,Z920⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5986,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2696 u120 120),Z7164,(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3860⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4348,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u24 (R u21 Z1151 21) 24),(R Z5139 u42 42),(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨Z2222,Z6624,Z2222,Z2222⟩,⟨(R u121 Z2943 121),Z7563,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z654,(R Z4710 u120 120),Z654,Z654⟩,⟨(R u27 Z1401 27),(R Z5444 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2429 u103 103),(R Z6886 u70 70),(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3181⟩,⟨⟨Z771,(R (R Z4805 u8 8) u72 72),Z771,Z771⟩,⟨Z1544,(R Z5748 u120 120),Z1544,Z1544⟩,⟨Z2585,(R Z7025 u70 70),Z2585,Z2585⟩,Z3294⟩,⟨⟨(R u27 Z945 27),(R (R (R Z4894 u8 8) u72 72) u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z6041 u70 70),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2753,Z7347,Z2753,Z2753⟩,(R (R Z3982 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4028 u8 8) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1018,Z4964,Z1018,Z1018⟩,⟨(R u37 Z1969 37),(R Z6090 u70 70),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2813,Z7395,Z2813,Z2813⟩⟩,⟨⟨(R u65 Z447 65),Z4512,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R u24 (R Z1222 u8 8) 24) u152 152),Z5201,(R (R u24 (R Z1222 u8 8) 24) u152 152),(R (R u24 (R Z1222 u8 8) 24) u152 152)⟩,⟨(R u101 Z2316 101),(R Z6723 u70 70),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z2998,Z7775,Z2998,Z2998⟩⟩,⟨⟨(R u10 Z683 10),(R (R Z4748 u8 8) u72 72),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1483,Z5488,Z1483,Z1483⟩,⟨Z2450,(R Z6930 u70 70),Z2450,Z2450⟩,Z3209⟩,⟨⟨Z816,(R (R (R Z4834 u8 8) u72 72) u120 120),Z816,Z816⟩,⟨(R u91 Z1591 91),(R Z5799 u42 42),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2644,Z7076,Z2644,Z2644⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4130,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u149 149),Z5074,(R (R u21 (R Z1066 u5 5) 21) u149 149),(R (R u21 (R Z1066 u5 5) 21) u149 149)⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),Z6276,(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R u24 Z2863 24),Z7463,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4574 u36 36) u120 120),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1354 u74 74),(R (R Z5373 u36 36) u42 42),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2367,Z6768,Z2367,Z2367⟩,⟨Z3096,Z7805,Z3096,Z3096⟩⟩,⟨⟨(R (R Z722 u70 70) u74 74),(R (R Z4766 u8 8) u72 72),(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨Z1509,(R Z5581 u120 120),Z1509,Z1509⟩,⟨(R Z2482 u108 108),(R Z6955 u70 70),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3259⟩,⟨⟨Z898,(R (R Z4856 u8 8) u72 72),Z898,Z898⟩,⟨Z1644,(R Z5853 u120 120),Z1644,Z1644⟩,⟨Z2675,Z7142,Z2675,Z2675⟩,Z3780⟩⟩,⟨⟨⟨Z176,Z4252,Z176,Z176⟩,⟨(R u24 Z1109 24),Z5115,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u44 Z2171 44),Z6580,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u57 Z2929 57),Z7487,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z618,(R Z4660 u120 120),Z618,Z618⟩,⟨(R u91 Z1389 91),(R Z5404 u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2402,Z6869,Z2402,Z2402⟩,⟨(R u121 Z3143 121),Z7837,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z754,(R (R (R Z4790 u8 8) u42 42) u72 72),Z754,Z754⟩,⟨Z1530,(R Z5719 u42 42),Z1530,Z1530⟩,⟨(R u34 Z2553 34),(R Z7006 u70 70),(R u34 Z2553 34),(R u34 Z2553 34)⟩,Z3276⟩,⟨⟨Z925,(R (R (R Z4873 u8 8) u42 42) u72 72),Z925,Z925⟩,⟨(R (R (R Z1788 u33 33) u36 36) u163 163),Z6006,(R (R (R Z1788 u33 33) u36 36) u163 163),(R (R (R Z1788 u33 33) u36 36) u163 163)⟩,⟨(R u37 Z2703 37),Z7170,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3874⟩⟩,⟨⟨⟨(R (R (R (R Z272 u2 2) u5 5) u38 38) u134 134),(R Z4386 u42 42),(R (R (R (R Z272 u2 2) u5 5) u38 38) u134 134),(R (R (R (R Z272 u2 2) u5 5) u38 38) u134 134)⟩,⟨Z1193,Z5146,Z1193,Z1193⟩,⟨(R u44 Z2242 44),Z6678,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2947 57),Z7701,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z666,Z4722,Z666,Z666⟩,⟨(R u91 Z1422 91),Z5457,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2434 u103 103),(R Z6893 u70 70),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3187⟩,⟨⟨Z775,(R (R (R Z4809 u8 8) u72 72) u120 120),Z775,Z775⟩,⟨Z1548,(R (R Z5754 u36 36) u42 42),Z1548,Z1548⟩,⟨(R Z2592 u98 98),(R Z7029 u70 70),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3302⟩,⟨⟨(R u91 Z970 91),(R (R Z4901 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1869 u108 108),(R Z6046 u70 70),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2771,Z7367,Z2771,Z2771⟩,(R (R Z3992 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31948 ok31948)
